import Mathlib

abbrev CooperRowlandGroup := FreeGroup (Fin 2)
abbrev CooperRowlandLetter := Fin 2 × Bool
abbrev CooperRowlandWord := List CooperRowlandLetter

-- The two generators are 0 and 1. The sign true denotes a positive letter.
def cooperRowlandEval (w : CooperRowlandWord) : CooperRowlandGroup :=
  (w.map fun l => if l.2 then FreeGroup.of l.1 else (FreeGroup.of l.1)⁻¹).prod

def cooperRowlandOrbit (x : CooperRowlandGroup) : Set CooperRowlandGroup :=
  {y | ∃ φ : CooperRowlandGroup ≃* CooperRowlandGroup, φ x = y}

-- A word list realizes the orbit minimum if no representative is shorter.
def cooperRowlandMinimal (w : CooperRowlandWord) : Prop :=
  ∀ v : CooperRowlandWord,
    cooperRowlandEval v ∈ cooperRowlandOrbit (cooperRowlandEval w) →
      w.length ≤ v.length

def cooperRowlandWeight (w : CooperRowlandWord) : ℕ :=
  min (w.filter (fun l => l.1 == 0)).length (w.filter (fun l => l.1 == 1)).length

def cooperRowlandInverseLetter (l : CooperRowlandLetter) : CooperRowlandLetter :=
  (l.1, Bool.not l.2)

def cooperRowlandCyclicPairs (w : CooperRowlandWord) :
    List (CooperRowlandLetter × CooperRowlandLetter) :=
  w.zip (w.drop 1 ++ w.take 1)

def cooperRowlandCyclicallyReduced (w : CooperRowlandWord) : Prop :=
  ∀ p ∈ cooperRowlandCyclicPairs w, p.2 ≠ cooperRowlandInverseLetter p.1

-- Count an ordered pair together with its inverse pair.
def cooperRowlandPairCount (w : CooperRowlandWord) (x y : CooperRowlandLetter) : ℕ :=
  if w.length < 2 then 0
  else ((cooperRowlandCyclicPairs w).filter fun p =>
    p == (x, y) || p == (cooperRowlandInverseLetter y, cooperRowlandInverseLetter x)).length

def cooperRowlandRootWord (w : CooperRowlandWord) : Prop :=
  let mixed : ℤ :=
    (cooperRowlandPairCount w (0, true) (1, true) : ℤ) -
      (cooperRowlandPairCount w (0, true) (1, false) : ℤ)
  cooperRowlandCyclicallyReduced w ∧
    mixed.natAbs = cooperRowlandPairCount w (0, true) (0, true) ∧
    mixed.natAbs = cooperRowlandPairCount w (1, true) (1, true)

-- A vertex is the J-orbit of a minimum. Conjugation need not preserve length,
-- so these sets are compared only for representatives that are minima.
def cooperRowlandVertex (w : CooperRowlandWord) : Set CooperRowlandGroup :=
  {x | ∃ (perm : Equiv.Perm (Fin 2)) (flip : Fin 2 → Bool) (g : CooperRowlandGroup),
    x = g * cooperRowlandEval (w.map fun l =>
      (perm l.1, if flip l.1 then Bool.not l.2 else l.2)) * g⁻¹}

def cooperRowlandMinima (W : Set CooperRowlandGroup) (n : ℕ) : Set CooperRowlandWord :=
  {w | cooperRowlandEval w ∈ W ∧ w.length = n ∧ cooperRowlandMinimal w}

-- The label chooses the changed generator and the sign of the other generator.
-- For y ↦ y x, the corresponding inverse letter maps to x⁻¹ y⁻¹.
def cooperRowlandPrincipalImage (label : CooperRowlandLetter) (w : CooperRowlandWord) :
    CooperRowlandGroup :=
  let multiplier : CooperRowlandLetter := (if label.1 = 0 then 1 else 0, label.2)
  let image (l : CooperRowlandLetter) : CooperRowlandWord :=
    if l.1 ≠ label.1 then [l]
    else if l.2 then [l, multiplier]
    else [cooperRowlandInverseLetter multiplier, l]
  cooperRowlandEval (w.flatMap image)

-- The representatives enumerate the vertices bijectively. Count directed
-- edges by their principal labels, including any loops and multiple edges.
def cooperRowlandIsP1 (W : Set CooperRowlandGroup) (n size : ℕ) : Prop :=
  ∃ reps : Fin size → ↥(cooperRowlandMinima W n),
    Function.Injective (fun i => cooperRowlandVertex (reps i).val) ∧
    (∀ w ∈ cooperRowlandMinima W n,
      ∃ i, cooperRowlandEval w ∈ cooperRowlandVertex (reps i).val) ∧
    ∀ i j : Fin size,
      Nat.card {label : CooperRowlandLetter //
        cooperRowlandPrincipalImage label (reps i).val ∈ cooperRowlandVertex (reps j).val} =
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

def cooperRowlandP1WeightFourClasses (n size : ℕ) : Set (Set CooperRowlandGroup) :=
  {W | ∃ w ∈ cooperRowlandMinima W n,
    W = cooperRowlandOrbit (cooperRowlandEval w) ∧
    cooperRowlandWeight w = 4 ∧
    (∀ v : CooperRowlandWord, cooperRowlandEval v ∈ W → ¬ cooperRowlandRootWord v) ∧
    cooperRowlandIsP1 W n size}

def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 4 ≤ k → max (2 * k - 2) 9 ≤ n →
    Nonempty (↥(cooperRowlandP1WeightFourClasses n (n - k)) ≃
      Fin (if k % 2 = 0 then 6 * k - 24 else 6 * k - 25))

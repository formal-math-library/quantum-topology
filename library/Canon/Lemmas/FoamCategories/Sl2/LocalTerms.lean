/-
Composites and signs that occur in the local relations of sl2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamCalculus
import Canon.Lemmas.FoamCategories.Sl2.FoamDegrees

/-!
# Terms of the local relations

A sideways move goes between the two orders of opposite rungs at one node and has degree zero.

* `FoamCat.Sl2.digonSign`: the sign of a digon.
* `FoamCat.Sl2.passingCorrection`: the correction in passing three rungs past each other.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)}

/-- Two steps can pass each other: they are equal or at different nodes. -/
def CanPass (a b : Step m) : Prop := a = b ∨ a.2 ≠ b.2

/-- The sign of a digon at a step `a` over the labels `ℓ`: `(-1)^(ℓ_{i+1})` if `a` is `(1, i)`
and the opposite if `a` is `(-1, i)`. -/
def digonSign (a : Step m) (ℓ : Labels m) : ℤ :=
  (a.1 : ℤ) * (-1) ^ (ℓ a.right : ℕ)

/-- The correction in passing three rungs past each other: the direction of `a` or its opposite,
as `b` is on its right or left, if the outer rungs are equal and the middle one is their
neighbour with the same direction; otherwise `0`. -/
def passingCorrection (a b c : Step m) : ℤ :=
  if a = c ∧ a.1 = b.1 then
    if (b.2 : ℕ) = a.2 + 1 then (a.1 : ℤ) else if (a.2 : ℕ) = b.2 + 1 then -(a.1 : ℤ) else 0
  else 0

section Signs

variable {a b c : Step m} {ℓ : Labels m}

/-- The sign of a digon between labels that differ by `1`. -/
theorem digonSign_of_succ (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    digonSign a ℓ = (-1) ^ (ℓ a.source : ℕ) := by
  rcases Int.units_eq_one_or a.1 with e | e
  · simp [digonSign, e, Step.source]
  · have hr : a.right = a.target := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
    simp [digonSign, e, hr, h, pow_succ]

/-- The sign of a digon between the labels `0` and `2`. -/
theorem digonSign_eq_sign (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    digonSign a ℓ = (a.1 : ℤ) := by
  rcases Int.units_eq_one_or a.1 with h | h
  · have hr : a.right = a.source := by simp [Step.source, h]
    simp [digonSign, hr, hs]
  · have hr : a.right = a.target := by simp [Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide]
    simp [digonSign, hr, ht]

/-- Only equal rungs with a neighbour of the same direction between them need a correction. -/
theorem passingCorrection_eq_zero (h : a = c → ¬Adjacent a b) : passingCorrection a b c = 0 := by
  unfold passingCorrection
  split_ifs with h₁ h₂ h₃
  · exact absurd ⟨h₁.2, .inr h₂⟩ (h h₁.1)
  · exact absurd ⟨h₁.2, .inl h₃⟩ (h h₁.1)
  all_goals rfl

end Signs

/-- Passing two rungs goes between the two orders. -/
theorem pass_mem_cells {u v s t : List (Rung m)} (a b : Step m)
    (hs : u ++ [.single a, .single b] ++ v = s) (ht : u ++ [.single b, .single a] ++ v = t) :
    pass x u a b v ∈ foamCells x s t := by
  subst hs ht
  unfold pass
  split_ifs with h
  · subst h
    exact mergeSplit_mem_cells u a v
  · exact foamCell_mem_of_eq rfl rfl

/-- The ends of a sideways move. -/
theorem sideways_mem_cells (a : Step m) :
    sideways x a ∈ foamCells x [.single a, .single a.reverse] [.single a.reverse, .single a] := by
  have h1 : foamCell x [] (.create a.reverse) [.single a, .single a.reverse] ∈
      foamCells x [.single a, .single a.reverse]
        [.single a.reverse, .single a, .single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl (by simp [Piece.cod])
  have h2 : mergeSplit x [.single a.reverse] a [.single a.reverse] ∈
      foamCells x [.single a.reverse, .single a, .single a, .single a.reverse]
        [.single a.reverse, .single a, .single a, .single a.reverse] :=
    mergeSplit_mem_cells [.single a.reverse] a [.single a.reverse]
  have h3 : foamCell x [.single a.reverse, .single a] (.annihilate a) [] ∈
      foamCells x [.single a.reverse, .single a, .single a, .single a.reverse]
        [.single a.reverse, .single a] :=
    foamCell_mem_of_eq (p := .annihilate a) rfl rfl
  rw [sideways]
  exact mul_mem_cells (mul_mem_cells h1 h2) h3

/-- The sideways moves have degree zero. -/
theorem sideways_mem (a : Step m) : sideways x a ∈ degreePart 0 := by
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart create_mem mergeSplit_mem) annihilate_mem) ?_
  obtain ⟨-, -, h3, h4⟩ := a.gapChange_self
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3, h4,
    Step.gapAt_reverse]
  simp [Step.reverse]
  ring

end FoamCat.Sl2

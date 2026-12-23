/-
The clockwise rotation of the disc with three special points.
-/
import Canon.Lemmas.FockGoncharov.TriangleDiscSystem
import Mathlib.Topology.Compactness.Compact

/-!
# The rotation of the disc with three special points

The cyclic permutation of the barycentric coordinates moves each of the three special points to
the next one clockwise.

## Main definitions and statements

* `FockGoncharov.TriangleDisc.rotate`, `FockGoncharov.TriangleDisc.rotate_mark`.
-/

noncomputable section

namespace FockGoncharov.TriangleDisc

/-- The homeomorphism of the closed triangle onto the disc. -/
def discHomeomorph : stdSimplex ℝ (Fin 3) ≃ₜ Space :=
  haveI : CompactSpace (stdSimplex ℝ (Fin 3)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 3))
  continuous_toDisc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toDisc ⟨toDisc_injective, toDisc_surjective⟩)

/-- The shift of the barycentric coordinates. -/
def shiftSimplex : stdSimplex ℝ (Fin 3) ≃ₜ stdSimplex ℝ (Fin 3) where
  toFun x := ⟨fun i => x.1 (i + 1), fun _ => x.2.1 _,
    (Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) x.1).trans x.2.2⟩
  invFun x := ⟨fun i : Fin 3 => x.1 (i - 1), fun _ => x.2.1 _,
    (Equiv.sum_comp (Equiv.subRight (1 : Fin 3)) x.1).trans x.2.2⟩
  left_inv x := Subtype.ext (funext fun i => by simp)
  right_inv x := Subtype.ext (funext fun i => by simp)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (i + 1 : Fin 3)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (i - 1 : Fin 3)).comp continuous_subtype_val

/-- The clockwise rotation by one. -/
def rotate : Space ≃ₜ Space :=
  discHomeomorph.symm.trans (shiftSimplex.trans discHomeomorph)

/-- The special point `i` goes to the special point `i - 1`, the next one clockwise. -/
theorem rotate_mark (i : Fin 3) : rotate (mark i) = mark (i - 1) := by
  show discHomeomorph (shiftSimplex (discHomeomorph.symm (discHomeomorph _))) = _
  rw [Homeomorph.symm_apply_apply]
  refine congrArg toDisc (Subtype.ext (funext fun j => ?_))
  show (Pi.single i 1 : Fin 3 → ℝ) (j + 1) = (Pi.single (i - 1) 1 : Fin 3 → ℝ) j
  simp only [Pi.single_apply, eq_sub_iff_add_eq]

theorem rotate_symm_mark (i : Fin 3) : rotate.symm (mark i) = mark (i + 1) :=
  rotate.symm_apply_eq.2 (by rw [rotate_mark, add_sub_cancel_right])

/-- The rotation preserves the special points. -/
theorem rotate_mem_marks (x : Space) : rotate x ∈ marks ↔ x ∈ marks := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
    rw [← rotate.symm_apply_apply x, ← show mark i = rotate x from hi, rotate_symm_mark]
    exact mark_mem _
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 h
    show rotate (mark i) ∈ marks
    rw [rotate_mark]
    exact mark_mem _

end FockGoncharov.TriangleDisc

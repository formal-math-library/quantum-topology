import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.HyperbolicType
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Uniqueness

/-!
# The truncated tetrahedron of a 6-tuple

## Main results

* `UpperHalfSpace.exists_tetrahedron_of_tuple_iff`: the 6-tuples of hyperbolic type are those with
  a truncated tetrahedron, which is unique up to isometry.
-/

open Real

namespace UpperHalfSpace

/-- **The truncated tetrahedron of a 6-tuple** `θ` exists if and only if `θ` is of hyperbolic type,
and all such tetrahedra are isometric. -/
theorem exists_tetrahedron_of_tuple_iff {θ : Fin 6 → ℝ} :
    (∃ T, IsHyperidealAngleTuple θ T ∧ ∀ T', IsHyperidealAngleTuple θ T' → T.IsIsometric T') ↔
      IsHyperbolicAngleTuple θ := by
  rw [isHyperbolicAngleTuple_iff_exists]
  refine ⟨fun ⟨T, hT, _⟩ => ⟨fun i => ?_, T, hT⟩, fun ⟨_, T, hT⟩ => ⟨T, hT, fun T' hT' =>
    TruncatedTetrahedron.isIsometric_of_angles_eq (Eq.trans hT (Eq.symm hT'))⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := TruncatedTetrahedron.isHyperidealAngles_iff.1
    ((show T.angles = _ from hT) ▸ T.isHyperidealAngles_angles)
  have h : |2 * π * (θ i - 1 / 2)| < π := by
    have h₀ := fun j => abs_nonneg (2 * π * (θ j - 1 / 2))
    simp only [abs_abs] at h₁ h₂ h₃ h₄
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
      linarith [h₀ 0, h₀ 1, h₀ 2, h₀ 3, h₀ 4, h₀ 5]
  nlinarith [(abs_lt.1 h).1, pi_pos]

end UpperHalfSpace

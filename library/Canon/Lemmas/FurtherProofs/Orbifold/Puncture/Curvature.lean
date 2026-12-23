/-
The curvature of connections on punctured four-orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConformalMap
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic

/-!
# The curvature on punctured four-orbifolds

The metrics on a four-orbifold and on the orbifold without some points are conformal.  So the
curvature of a connection without these points is that of the connection, in the other frames.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.smul_matrix_mem`: rotations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.norm_formMap`: the norms of one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.curvature_pull`: the curvature.
-/

open scoped Quaternion
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- The matrices between the frames are multiples of rotations. -/
theorem smul_matrix_mem (y : M') :
    (p.factor y)⁻¹ • p.matrix y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  p.isBundleMap.smul_mem_specialOrthogonalGroup p.isPositive (p.source_eq ▸ Set.mem_univ y)
    (p.factor_pos y) (p.matrix_mul_transpose y)

/-- **The norms of one-forms** in `M` and in `M'`. -/
theorem norm_formMap (y : M') (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : FormSpace) :
    ‖formMap (p.matrix y) (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a‖ = p.factor y * ‖a‖ := by
  have hc := (p.factor_pos y).le
  have h1 := PropertyP.sum_norm_sum_smul_sq
    (Matrix.mem_specialOrthogonalGroup_iff.1 (p.smul_matrix_mem y)).1 a
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [formMap_apply_eq, LinearIsometryEquiv.norm_map, Matrix.smul_apply, smul_assoc,
    ← Finset.smul_sum, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hc]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (p.factor_pos y).ne', one_pow, one_mul]

/-- **The curvature without the points.** -/
theorem curvature_pull {A : M → FormSpace} (hA : F.IsConnection A) (i m : Fin 4) (y : M') :
    F'.curvature (p.pull A) i m y =
      (p.turn y).symm (∑ k, ∑ l, (p.matrix y i k * p.matrix y m l) • F.curvature A k l (j y)) :=
  p.isBundleMap.curvature_eq_of_conformal p.source_eq p.factor_pos p.matrix_mul_transpose
    p.isPositive (hA.1.isSmoothAt _) i m

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

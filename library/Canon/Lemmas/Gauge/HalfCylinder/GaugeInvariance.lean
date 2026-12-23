/-
Gauge invariance of anti-self-duality and of the energy of connections on a half cylinder.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Lemmas.Gauge.HalfCylinder.ElectricCovariance
import Canon.Lemmas.Gauge.MatrixBundle.CurvatureChange
import Canon.Lemmas.Gauge.SpectralFlowConjugation

/-!
# Gauge invariance on a half cylinder

If a gauge transformation `u` of the pull-back of a bundle to the half cylinder carries `A` to
`A'`, then in every trivialisation and at every time the curvature of the slice of `A'` is
`u⁻¹ F u`, where `F` is that of `A`; so is the electric part.  Hence anti-self-duality passes
from `A` to `A'`, and for a group of unitary matrices the energy is the same.

## Main results

* `Gauge.MatrixBundle.HalfCylinderConnection.GaugeTransformation.Carries.curvature_spatial_eq`:
  the curvature on a slice is conjugated.
* `Gauge.MatrixBundle.HalfCylinderConnection.GaugeTransformation.Carries.isAntiSelfDual`:
  anti-self-duality is preserved.
* `Gauge.MatrixBundle.HalfCylinderConnection.GaugeTransformation.Carries.energy_eq`: for unitary
  matrices the energy is unchanged.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.MatrixBundle

namespace HalfCylinderConnection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The values of a gauge transformation at one time are smooth on each member of the cover. -/
theorem GaugeTransformation.contMDiffOn_slice (u : GaugeTransformation P) (i : P.ι) {t : ℝ}
    (ht : 0 ≤ t) : ContMDiffOn (𝓡 3) 𝓘(ℝ, 𝔸) ∞ (u.toFun i t) (P.baseSet i) :=
  (u.smoothOn i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun _ hy => ⟨ht, hy⟩

variable {A A' : HalfCylinderConnection P} {u : GaugeTransformation P}

/-- A gauge transformation conjugates the curvature on each slice. -/
theorem GaugeTransformation.Carries.curvature_spatial_eq (hu : u.Carries A A') {i : P.ι} {t : ℝ}
    (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) (w : Fin 2 → TangentSpace (𝓡 3) x) :
    (A'.spatial t).curvature i x w =
      Ring.inverse (u.toFun i t x) * (A.spatial t).curvature i x w * u.toFun i t x := by
  have hw : w = ![w 0, w 1] := funext fun k => by fin_cases k <;> rfl
  have h := Connection.mul_curvature_of_eqOn (A.spatial t) (A'.spatial t) i i (P.isOpen_baseSet i)
    subset_rfl subset_rfl (u.contMDiffOn_slice i ht) (fun y hy v => by
      have hU := u.isUnit i t ht y hy
      rw [(hu i t ht y hy).1 v, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        Ring.mul_inverse_cancel _ hU, one_mul, one_mul]) hx (w 0) (w 1)
  rw [← hw] at h
  rw [mul_assoc, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ (u.isUnit i t ht x hx), one_mul]

/-- A gauge transformation conjugates the Hodge star of the curvature on each slice. -/
theorem GaugeTransformation.Carries.hodgeStar_curvature_spatial_eq (hu : u.Carries A A')
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) {i : P.ι} {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ P.baseSet i) (w : Fin 1 → TangentSpace (𝓡 3) x) :
    Manifold.hodgeStar g o 1 ((A'.spatial t).curvature i) x w =
      Ring.inverse (u.toFun i t x) *
        Manifold.hodgeStar g o 1 ((A.spatial t).curvature i) x w * u.toFun i t x := by
  set L : 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse (u.toFun i t x))).comp
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (u.toFun i t x))
  have hlocal : ∀ η η' : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] 𝔸, η x = η' x →
      Manifold.hodgeStar g o 1 η x = Manifold.hodgeStar g o 1 η' x := fun η η' h => by
    simp [Manifold.hodgeStar, h]
  rw [hlocal _ (fun y => L.compContinuousAlternatingMap ((A.spatial t).curvature i y))
    (ContinuousAlternatingMap.ext fun v => by
      rw [hu.curvature_spatial_eq ht hx v, mul_assoc]
      rfl),
    congrFun (Manifold.hodgeStar_compContinuousAlternatingMap g o 1 (fun _ => L)
      ((A.spatial t).curvature i)) x, mul_assoc]
  rfl

/-- Anti-self-duality is preserved by gauge transformations. -/
theorem GaugeTransformation.Carries.isAntiSelfDual [CompleteSpace 𝔸] (hu : u.Carries A A')
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M} (hA : A.IsAntiSelfDual g o) : A'.IsAntiSelfDual g o := by
  intro i t ht x hx v
  rw [hu.electricField_eq i ht hx v, hA i t ht x hx v,
    hu.hodgeStar_curvature_spatial_eq g o ht hx, mul_neg, neg_mul]

end HalfCylinderConnection

section Energy

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The sum of the squares of the entries is unchanged by unitary conjugation. -/
theorem sum_norm_sq_star_mul_mul {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n 𝕜}
    (hU : U ∈ unitary (Matrix n n 𝕜)) (X : Matrix n n 𝕜) :
    ∑ p, ∑ q, ‖(star U * X * U) p q‖ ^ 2 = ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  have key : ∀ Y : Matrix n n 𝕜,
      ∑ p, ∑ q, ‖Y p q‖ ^ 2 = RCLike.re (Matrix.trace (star Y * Y)) := fun Y => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, map_sum,
      RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    exact Finset.sum_comm
  rw [key, key]
  congr 1
  rw [star_mul, star_mul, star_star]
  calc Matrix.trace (star U * (star X * U) * (star U * X * U))
      = Matrix.trace (star U * (star X * ((U * star U) * X)) * U) := by simp only [mul_assoc]
    _ = Matrix.trace (U * star U * (star X * ((U * star U) * X))) := by
        rw [Matrix.trace_mul_comm, ← mul_assoc]
    _ = _ := by rw [(Unitary.mem_iff.1 hU).2, one_mul, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)} {P : MatrixBundle.{w} (𝓡 3) M G}
  {A A' : HalfCylinderConnection P} {u : HalfCylinderConnection.GaugeTransformation P}

/-- For a group of unitary matrices the squared norm of the curvature is gauge invariant. -/
theorem HalfCylinderConnection.GaugeTransformation.Carries.curvatureNormSq_eq (hu : u.Carries A A')
    (hG : ∀ a ∈ G, a ∈ unitary (Matrix (Fin N) (Fin N) 𝕜))
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    {i : P.ι} {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) :
    A'.curvatureNormSq g i t x = A.curvatureNormSq g i t x := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) 𝕜) := FiniteDimensional.complete 𝕜 _
  have hU : u.toFun i t x ∈ unitary (Matrix (Fin N) (Fin N) 𝕜) := hG _ (u.mem i t ht x hx)
  have hinv : Ring.inverse (u.toFun i t x) = star (u.toFun i t x) :=
    Ring.inverse_unit ⟨u.toFun i t x, star (u.toFun i t x), (Unitary.mem_iff.1 hU).2,
      (Unitary.mem_iff.1 hU).1⟩
  simp only [HalfCylinderConnection.curvatureNormSq, hu.electricField_eq i ht hx,
    hu.curvature_spatial_eq ht hx, hinv, sum_norm_sq_star_mul_mul hU]

/-- For a group of unitary matrices the energy is gauge invariant. -/
theorem HalfCylinderConnection.GaugeTransformation.Carries.energy_eq [MeasurableSpace M]
    [BorelSpace M] [hG : Fact (G ≤ Matrix.unitaryGroup (Fin N) 𝕜)] (hu : u.Carries A A')
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) : A'.energy g = A.energy g := by
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ici fun t ht =>
    MeasureTheory.lintegral_congr fun x => iSup_congr fun i => iSup_congr fun hx => ?_
  rw [hu.curvatureNormSq_eq (fun _ ha => hG.out ha) g ht hx]

end Energy

end Gauge.MatrixBundle

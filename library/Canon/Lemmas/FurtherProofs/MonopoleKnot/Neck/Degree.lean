/-
The degree of a parallel unit field on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.TopClass
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.SeibergWitten.TuraevClass

/-!
# The degree of a parallel field

For a circle-valued map whose angular form is dual to a parallel unit field `N`, the flux along `N`
of the curvature of a spin-c structure is a multiple of the value of its first Chern class on the
fibre.  The flux for the structure of `N` itself is the integral of the scalar curvature, and in top
degree only this structure has critical points.

## Main definitions

* `FurtherProofs.MonopoleKnot.fieldOf e N`: the vector field with components `N`.

## Main results

* `FurtherProofs.MonopoleKnot.IsParallelUnit.chernFlux_fieldOf`: the flux of the structure of `N`.
* `FurtherProofs.MonopoleKnot.chernFlux_eq`: the flux is `4π` times the degree.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.degree_eq_zero`: maps constant along the field.
* `FurtherProofs.MonopoleKnot.IsParallelUnit.homologous_fieldOf`: critical points in top degree.
-/

open scoped Manifold ContDiff Real
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : Y → ℍ[ℝ]}

variable (e) in
/-- The vector field whose components are the imaginary parts of `N`. -/
def fieldOf (N : Y → ℍ[ℝ]) (x : Y) : TangentSpace (𝓡 3) x := ∑ k, imCoord k (N x) • e k x

/-- The parallel field is the direction of its vector field. -/
theorem IsParallelUnit.imQ_direction (hN : IsParallelUnit he N) (x : Y) :
    imQ (direction he (fieldOf e N) x) = N x := by
  have h : ∀ k, he.coeff k x (fieldOf e N x) = imCoord k (N x) := fun k =>
    he.coeff_sum_smul (mem_univ x) _ k
  simp only [direction, h, sum_imCoord_sq (hN.mul_self x), Real.sqrt_one, inv_one, one_smul]
  have h0 := (re_eq_zero_and_norm_eq_one (hN.mul_self x)).1
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imCoord_apply, h0]

/-- The vector field of a parallel field is smooth. -/
theorem IsParallelUnit.contMDiff_fieldOf (hN : IsParallelUnit he N) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, fieldOf e N x⟩ : TangentBundle (𝓡 3) Y)) :=
  ContMDiff.sum_section fun k _ => ((imCoord k).contMDiff.comp hN.contMDiff).smul_section
    (contMDiff_totalSpace_of_isLocalFrameOn he k)

/-- It has no zeros. -/
theorem IsParallelUnit.fieldOf_ne_zero (hN : IsParallelUnit he N) (x : Y) : fieldOf e N x ≠ 0 :=
  fun h => by
    have h1 := (hN.imQ_direction x).symm
    have h2 : direction he (fieldOf e N) x = 0 := funext fun k => by simp [direction, h]
    have h3 := (re_eq_zero_and_norm_eq_one (hN.mul_self x)).2
    rw [h1, h2, show imQ (0 : Fin 3 → ℝ) = 0 from rfl, norm_zero] at h3
    exact zero_ne_one h3

/-- It is a field without zeros. -/
theorem IsParallelUnit.isRelativeVectorField_fieldOf (hN : IsParallelUnit he N) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (fieldOf e N) :=
  ⟨hN.contMDiff_fieldOf.continuous, hN.fieldOf_ne_zero, fun x hx => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩

/-- The opposite field is parallel too. -/
theorem IsParallelUnit.neg (hN : IsParallelUnit he N) : IsParallelUnit he (-N) where
  contMDiff := hN.contMDiff.neg
  mul_self x := by rw [Pi.neg_apply, neg_mul_neg, hN.mul_self]
  frameDeriv_eq i x := by
    have h := frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℍ[ℝ])
      (hN.contMDiff.mdifferentiableAt (x := x) (by simp))
    refine h.trans ?_
    simp only [neg_apply, ContinuousLinearMap.id_apply, hN.frameDeriv_eq, Pi.neg_apply, neg_mul,
      mul_neg]
    module

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The flux along the opposite field. -/
theorem chernFlux_neg (u : (x : Y) → TangentSpace (𝓡 3) x) :
    chernFlux he u (-N) = -chernFlux he u N := by
  simp only [chernFlux, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, integral_neg]

variable [CompactSpace Y] [T2Space Y]

/-- The flux of the parallel field itself is the integral of the scalar curvature. -/
theorem IsParallelUnit.chernFlux_fieldOf (hN : IsParallelUnit he N) :
    chernFlux he (fieldOf e N) N + 2 * ∫ y, quarterScalar he y ∂frameVolume e = 0 := by
  have hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he (fieldOf e N)) :=
    contMDiff_direction he _ hN.contMDiff_fieldOf hN.fieldOf_ne_zero
  rw [← hN.integral_starCurvature hdir hN.contMDiff_vacuumForm, ← integral_const_mul]
  simp only [hN.starCurvature_vacuumForm hdir hN.imQ_direction]
  have h : ∀ x, ∑ k, -2 * quarterScalar he x * imCoord k (N x) * imCoord k (N x) =
      -(2 * quarterScalar he x) := fun x => by
    have h1 := sum_imCoord_sq (hN.mul_self x)
    calc _ = -2 * quarterScalar he x * ∑ k, imCoord k (N x) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [h1]; ring
  simp only [h, integral_neg, neg_add_cancel]

/-- The flux is `4π` times the degree for the circle-valued map whose angular form is `-N`. -/
theorem chernFlux_eq {o : Manifold.Orientation (𝓡 3) Y}
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {η : Y → ℂ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η)
    (hNη : ∀ x k, angularForm (𝓡 3) η x (fun _ => e k x) = -imCoord k (N x))
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu : ∀ x, u x ≠ 0) :
    chernFlux he u N = 4 * π * IsTuraevClass.degree o he η u := by
  rw [IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o he ho hη he u hus hu]
  simp only [hNη, neg_mul, Finset.sum_neg_distrib, integral_neg, chernFlux]
  field_simp

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **The degree of a parallel field** is zero for a map to the circle that is constant along it. -/
theorem IsParallelUnit.degree_eq_zero (hN : IsParallelUnit he N) {o : Manifold.Orientation (𝓡 3) Y}
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : Y → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x (fieldOf e N x) = 0) :
    IsTuraevClass.degree o he θ (fieldOf e N) = 0 := by
  borelize Y
  have hdir := contMDiff_direction he (fieldOf e N) hN.contMDiff_fieldOf hN.fieldOf_ne_zero
  have h1 : ∀ x, ∑ k, angularForm (𝓡 3) θ x (fun _ => e k x) * imCoord k (N x) = 0 := fun x => by
    let L : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ := (2 * π)⁻¹ • (Complex.imLm ∘ₗ
      LinearMap.mulLeft ℝ (starRingEnd ℂ (θ x)) ∘ₗ (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x).toLinearMap)
    have h2 : L (fieldOf e N x) = 0 :=
      (congrArg (fun z : ℂ => (2 * π)⁻¹ * (starRingEnd ℂ (θ x) * z).im) (h0 x)).trans
        (show (2 * π)⁻¹ * (starRingEnd ℂ (θ x) * (0 : ℂ)).im = 0 by simp)
    rw [fieldOf, map_sum] at h2
    refine (Finset.sum_congr rfl fun k _ => ?_).trans h2
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [IsTuraevClass.degree, integral_wedgeOne_angularForm_halfChernForm o he ho hθ he _
    hN.contMDiff_fieldOf hN.fieldOf_ne_zero]
  have h2 : ∀ x, ∑ k : Fin 3, angularForm (𝓡 3) θ x (fun _ => e k x) *
      areaComponent e (direction he (fieldOf e N)) (k + 1) (k + 2) x =
      ∑ k : Fin 3, angularForm (𝓡 3) θ x (fun _ => e k x) *
        frameCurl he (fun i y => vacuumForm he N y i) k x := fun x => by
    have h3 := fun k => hN.starCurvature_vacuumForm hdir hN.imQ_direction x k
    simp only [starCurvature_eq_frameCurl_sub] at h3
    have h4 := h1 x
    simp only [Fin.sum_univ_three] at h4 ⊢
    linear_combination (2 * quarterScalar he x) * h4 -
      angularForm (𝓡 3) θ x (fun _ => e 0 x) * h3 0 -
      angularForm (𝓡 3) θ x (fun _ => e 1 x) * h3 1 -
      angularForm (𝓡 3) θ x (fun _ => e 2 x) * h3 2
  simp only [h2]
  rw [(integral_sum_mul_frameCurl he
    (fun l => contMDiff_angularForm_frame he hθ l) (contMDiff_pi_space.1 hN.contMDiff_vacuumForm)
    (frameCurl_angularForm he hθ hθ1)).2, mul_zero]

/-- In top degree a critical point turns the field into the parallel one. -/
theorem IsParallelUnit.homologous_fieldOf (hN : IsParallelUnit he N)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu : ∀ x, u x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hflux : 0 ≤ chernFlux he u N + 2 * ∫ y, quarterScalar he y ∂frameVolume e) {p : BlownUp Y}
    (hp : IsCriticalPoint he u (productPerturbation he N c) p) :
    SmoothEulerStructure.Homologous (𝓡 3) u (fieldOf e N) := by
  have hx : IsSmoothField p.blowDown :=
    ⟨hp.1.1.1, (p.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hp.1.1.2⟩
  obtain ⟨h1, -⟩ := hN.eq_of_gradient_eq_zero hu (contMDiff_direction he u hus hu) hc.le hx
    (gradient_blowDown_eq_zero hp) hflux
  have hs : √c ^ 2 = c := Real.sq_sqrt hc.le
  have h2 : ∀ x, normSq ((√c)⁻¹ • p.blowDown.2 x) = 1 := fun x => by
    rw [normSq_smul, Quaternion.normSq_eq_norm_mul_self, ← sq, (h1 x).1, inv_pow, hs,
      inv_mul_cancel₀ hc.ne']
  have h3 : Continuous fun x => (√c)⁻¹ • p.blowDown.2 x := hx.2.continuous.const_smul (√c)⁻¹
  refine homologous_of_conjugation he hN.contMDiff_fieldOf hN.fieldOf_ne_zero hus hu h3 h2
    fun x => ?_
  rw [hN.imQ_direction, mul_assoc, mul_smul_comm, ← (h1 x).2.1, ← smul_mul_assoc, ← mul_assoc,
    Quaternion.star_mul_self, h2, Quaternion.coe_one, one_mul]

end FurtherProofs.MonopoleKnot

end

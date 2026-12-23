/-
The integral over the 3-sphere of unit quaternions is invariant under right multiplication by a
unit quaternion, and the integral of a derivative along the left-invariant frame vanishes.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The divergence theorem on the 3-sphere of unit quaternions

The left-invariant vector fields `e_a` of the 3-sphere of unit quaternions generate the right
multiplications `x ↦ x (cos s + sin s u_a)`, which are isometries of `ℝ⁴` and preserve the measure
of the sphere.  So the integral of a function over the sphere does not change when the function
is moved along `e_a`, and the integral of its derivative along `e_a` is zero.

## Main results

* `SingularInstanton.sphereIntegral_mul_right`: the integral over the sphere is invariant under
  right multiplication by a unit quaternion.
* `SingularInstanton.hasDerivAt_comp_frameCurve_of_smoothOn`: the derivative of a smooth function
  along a curve of the frame, at every time.
* `SingularInstanton.sphereIntegral_frameDeriv`: the integral over the sphere of the derivative
  of a smooth function along `e_a` is zero.
-/

open scoped Quaternion ContDiff Topology Pointwise
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

/-! ### Isometries and the measure of the sphere -/

section Isometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The homeomorphism of the unit sphere that a linear isometry induces. -/
def sphereHomeomorph (L : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  L.toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm]
    exact (congrArg (· = (1 : ℝ)) (L.norm_map x)).to_iff.symm

/-- The homeomorphism of the unit sphere that a linear isometry induces has the values of the
isometry. -/
theorem coe_sphereHomeomorph (L : E ≃ₗᵢ[ℝ] E) (p : sphere (0 : E) 1) :
    (sphereHomeomorph L p : E) = L p :=
  rfl

/-- A linear isometry preserves the measure of the unit sphere. -/
theorem measurePreserving_sphereHomeomorph [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereHomeomorph L) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  have hm : Measurable (sphereHomeomorph L) := (sphereHomeomorph L).continuous.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ hs, Measure.toSphere_apply' _ (hm hs)]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereHomeomorph L ⁻¹' s) : Set E) =
      L.toHomeomorph.toMeasurableEquiv ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, -, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sphereHomeomorph L p, hp, rfl⟩, (L.map_smul r p).symm⟩
    · rintro ⟨r, hr, -, ⟨q, hq, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨(sphereHomeomorph L).symm q, ?_, rfl⟩, ?_⟩
      · simpa using hq
      · have h1 : L (r • ((sphereHomeomorph L).symm q : E)) = r • (q : E) := by
          rw [L.map_smul, ← coe_sphereHomeomorph, Homeomorph.apply_symm_apply]
        exact L.injective (h1.trans hx)
  rw [hset]
  exact (L.measurePreserving.measure_preimage_equiv (f := L.toHomeomorph.toMeasurableEquiv) _)

end Isometry

/-! ### Right multiplication by a unit quaternion -/

/-- Right multiplication by a quaternion of norm one, as a linear isometry of `ℝ⁴`. -/
def mulRightIsometry (g : ℍ[ℝ]) (hg : ‖g‖ = 1) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Quaternion.linearIsometryEquivTuple.symm.trans
    { toLinearEquiv := LinearEquiv.ofLinearMap (LinearMap.mulRight ℝ g) (LinearMap.mulRight ℝ (star g))
        (LinearMap.ext fun x => by simp [mul_assoc, star_mul_of_norm_eq_one hg])
        (LinearMap.ext fun x => by simp [mul_assoc, mul_star_of_norm_eq_one hg])
      norm_map' := fun x => by simp [hg] }).trans Quaternion.linearIsometryEquivTuple

/-- The isometry of `ℝ⁴` of a quaternion `g` of norm one is right multiplication by `g`. -/
theorem toQuaternion_mulRightIsometry (g : ℍ[ℝ]) (hg : ‖g‖ = 1) (x : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion (mulRightIsometry g hg x) = toQuaternion x * g := by
  rw [toQuaternion_eq_symm, toQuaternion_eq_symm]
  exact Quaternion.linearIsometryEquivTuple.symm_apply_apply _

/-- The integral over the 3-sphere is invariant under right multiplication by a quaternion of
norm one. -/
theorem sphereIntegral_mul_right (F : ℍ[ℝ] → ℝ) {g : ℍ[ℝ]} (hg : ‖g‖ = 1) :
    sphereIntegral (fun x => F (x * g)) = sphereIntegral F := by
  have h := (measurePreserving_sphereHomeomorph (mulRightIsometry g hg)).integral_comp'
    (f := (sphereHomeomorph (mulRightIsometry g hg)).toMeasurableEquiv)
    (fun p => F (toQuaternion p))
  rw [sphereIntegral, sphereIntegral, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show F (toQuaternion p * g) = F (toQuaternion (mulRightIsometry g hg p))
  rw [toQuaternion_mulRightIsometry]

/-! ### Derivatives along the curves of the frame -/

/-- A function that is smooth on the sphere has, along the curve `s ↦ x (cos s + sin s u_a)`
through a point `x` of the sphere, the derivative `e_a(f)` at the point of the curve, at every
time. -/
theorem hasDerivAt_comp_frameCurve_of_smoothOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℍ[ℝ] → F} (hf : SmoothOn f (sphere 0 1)) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
      (frameDeriv a f (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))) s := by
  set γ : ℝ → ℍ[ℝ] := fun s => x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) with hγ
  have hγ1 : ∀ s, ‖γ s‖ = 1 := fun s => by rw [hγ, norm_frameCurve, hx]
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.mul ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const))
  have hφ : Differentiable ℝ fun s => f (γ s) := by
    intro τ
    have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) (γ τ) :=
      hf.contDiffAt_radial isOpen_univ (Set.univ_inter _).symm
        (mem_sphere_zero_iff_norm.2 (hγ1 τ))
    have h2 : (fun s => f (γ s)) = (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) ∘ γ := by
      funext σ
      simp only [Function.comp_apply, hγ1 σ, inv_one, one_smul]
    rw [h2]
    exact (h1.comp τ hγs.contDiffAt).differentiableAt (by simp)
  set φ : ℝ → F := fun s => f (γ s) with hφdef
  have h3 : (fun τ : ℝ => f (γ s * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit a))) =
      fun τ => φ (s + τ) := by
    funext τ
    simp only [hφdef, hγ, frameCurve_mul]
  have h4 : frameDeriv a f (γ s) = deriv φ s := by
    rw [frameDeriv, h3, deriv_comp_const_add, add_zero]
  rw [h4]
  exact (hφ s).hasDerivAt

/-- The derivative along the frame of a function that is smooth on the sphere is continuous on
the sphere. -/
theorem continuousOn_frameDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} (hf : SmoothOn f (sphere 0 1)) (a : Fin 3) :
    ContinuousOn (frameDeriv a f) (sphere 0 1) := by
  have hopen : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := by
    have : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} = {x | x ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
      constructor
      · intro h h0
        rw [h0, smul_zero, norm_zero] at h
        exact zero_ne_one h
      · exact norm_inv_norm_smul
    rw [this]
    exact isOpen_ne
  have hsub : sphere (0 : ℍ[ℝ]) 1 ⊆ {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := by
    intro x hx
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    show ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1
    rwa [hx1, inv_one, one_smul]
  have hd : ContinuousOn (fderiv ℝ fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) (sphere 0 1) :=
    (ContDiffOn.continuousOn_fderiv_of_isOpen hf hopen (by simp)).mono hsub
  have hc : ContinuousOn
      (fun x : ℍ[ℝ] => fderiv ℝ (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x (x * imUnit a))
      (sphere 0 1) :=
    hd.clm_apply (continuous_id.mul continuous_const).continuousOn
  refine hc.congr fun x hx => ?_
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => f (‖y‖⁻¹ • y)) x :=
    hf.contDiffAt_radial isOpen_univ (Set.univ_inter _).symm hx
  rw [← frameDeriv_radial a f hx1,
    frameDeriv_eq_of_hasFDerivAt a (h1.differentiableAt (by simp)).hasFDerivAt]

/-! ### The divergence theorem -/

/-- The divergence theorem on the 3-sphere for the left-invariant frame: the integral over the
sphere of the derivative along `e_a` of a smooth function is zero. -/
theorem sphereIntegral_frameDeriv {h : ℍ[ℝ] → ℝ} (hh : SmoothOn h (sphere 0 1)) (a : Fin 3) :
    sphereIntegral (frameDeriv a h) = 0 := by
  have hnorm : ∀ s : ℝ, ‖Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a‖ = 1 :=
    norm_cos_add_sin_imUnit a
  have hcont := hh.continuousOn subset_rfl
  have hcont' := continuousOn_frameDeriv hh a
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn hcont'
  have hmem : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : ℝ),
      toQuaternion p * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) ∈
        sphere (0 : ℍ[ℝ]) 1 := fun p s => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hnorm, mul_one]
    exact mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
  have hcs : ∀ s : ℝ, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      toQuaternion p * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) := fun s =>
    (continuous_toQuaternion.comp continuous_subtype_val).mul continuous_const
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (F := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      h (toQuaternion p * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
    (F' := fun (s : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
      frameDeriv a h (toQuaternion p * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a)))
    (x₀ := 0) (bound := fun _ => C) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s =>
      (hcont.comp_continuous (hcs s) fun p => hmem p s).aestronglyMeasurable)
    ((hcont.comp_continuous (hcs 0) fun p => hmem p 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hcont'.comp_continuous (hcs 0) fun p => hmem p 0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p s _ => hC _ (hmem p s))
    (integrable_const C)
    (Filter.Eventually.of_forall fun p s _ =>
      hasDerivAt_comp_frameCurve_of_smoothOn hh a
        (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)) s)
  have hconst : (fun s : ℝ => ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h (toQuaternion p * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) = fun _ => sphereIntegral h := by
    funext s
    exact sphereIntegral_mul_right h (hnorm s)
  have h0 := key.2
  rw [hconst] at h0
  have h1 := h0.unique (hasDerivAt_const (0 : ℝ) (sphereIntegral h))
  simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, mul_one] at h1
  exact h1

end SingularInstanton

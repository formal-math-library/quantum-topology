/-
The holonomy of a model connection over `ℝ × S³` around small circles.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.FurtherProofs.SingularCobordism.Embedding
import Mathlib.Analysis.Complex.Isometry

/-!
# Holonomy around small circles

The holonomy of a model connection for a surface and a sheet around small circles is given for
smooth discs on the plane which meet the surface or the sheet transversely.  So it is also given for
discs which are defined near a point.

## Main results

* `FurtherProofs.Orbifold.tendsto_re_holonomyCylinder`: circles around the surface.
* `FurtherProofs.Orbifold.tendsto_holonomyCylinder`: circles around the sheet.
-/

open scoped ContDiff Quaternion Topology
open Filter Function SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

variable {S P : Set (ℝ × ℍ[ℝ])} {A : PairPath} {f : ℂ → ℝ × ℍ[ℝ]}

/-- The plane as the complex numbers. -/
private def plane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

private theorem plane_circle (r τ : ℝ) :
    plane (r • !₂[Real.cos τ, Real.sin τ]) = r * Complex.exp (τ * Complex.I) := by
  rw [map_smul, plane, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.exp_mul_I]
  simp [mul_add]

/-- The plane, with another scale. -/
private theorem hasFDerivAt_scale (η : ℝ) : HasFDerivAt (fun y => (η * plane y : ℂ))
    (η • (plane.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) 0 :=
  (plane.toContinuousLinearEquiv.hasFDerivAt.const_smul η).congr_of_eventuallyEq
    (.of_forall fun _ => (Complex.real_smul).symm)

/-- A disc which is defined near a point gives one on the plane. -/
private theorem exists_disc {Q : ℂ → Prop} (hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z)
    (hQ : ∀ᶠ z in 𝓝 0, Q z) : ∃ (δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]) (η : ℝ), 0 < η ∧
      ContDiff ℝ ∞ δ ∧ ∀ y, ‖y‖ ≤ 1 → δ y = f (η * plane y) ∧ Q (η * plane y) := by
  obtain ⟨g, hg, hgf⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hf
  obtain ⟨η, hη, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hgf.and hQ)
  refine ⟨fun y => g (η * plane y), η, hη, hg.comp (contDiff_const.mul
    plane.toContinuousLinearEquiv.contDiff), fun y hy => h ?_⟩
  rw [mem_closedBall_zero_iff, norm_mul, plane.norm_map, Complex.norm_real,
    Real.norm_of_nonneg hη.le]
  exact mul_le_of_le_one_right hη.le hy

variable {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]} {η : ℝ}

/-- The circles of the two discs. -/
private theorem tendsto_circle {X : Type*} (hη : 0 < η)
    (hδ : ∀ y, ‖y‖ ≤ 1 → δ y = f (η * plane y)) (F : (ℝ → ℝ × ℍ[ℝ]) → X) {l : Filter X}
    (h : Tendsto (fun r : ℝ => F fun τ => δ (r • !₂[Real.cos τ, Real.sin τ])) (𝓝[>] 0) l) :
    Tendsto (fun r : ℝ => F fun τ => f (r * Complex.exp (τ * Complex.I))) (𝓝[>] 0) l := by
  have h1 : Tendsto (fun r : ℝ => η⁻¹ * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' _ _ (mul_zero _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos (inv_pos.2 hη) hr
  refine (h.comp h1).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  refine congrArg F (funext fun τ => ?_)
  rw [hδ, plane_circle]
  · congr 1
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ hη.ne']
  · rw [← plane.norm_map, plane_circle, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos (inv_pos.2 hη) hr.1).le]
    exact (inv_mul_le_one₀ hη).2 hr.2.le

/-- The derivatives of a function along the two discs. -/
private theorem hasFDerivAt_disc {g : ℝ × ℍ[ℝ] → ℂ} (hδ : ∀ y, ‖y‖ ≤ 1 → δ y = f (η * plane y))
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt (fun z => g (f z)) L 0) :
    HasFDerivAt (fun y => g (δ y)) (L.comp
      (η • (plane.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) 0 := by
  refine (HasFDerivAt.comp (g := fun z => g (f z)) 0 (by simpa using hL)
    (hasFDerivAt_scale η)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds 0 one_pos] with y hy
  exact congrArg g (hδ y (mem_closedBall_zero_iff.1 hy))

variable (hA : IsSingularModelAlong S P A) (hf : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z)
  (h1 : ∀ᶠ z in 𝓝 0, ‖(f z).2‖ = 1 ∧ (z ≠ 0 → f z ∉ S ∪ P))
include hA hf h1

/-- **The holonomy around the surface** has a real part which tends to zero. -/
theorem tendsto_re_holonomyCylinder (hS : f 0 ∈ S)
    (ht : ∀ V ζ, f 0 ∈ V → IsSurfaceFunctionOn S V ζ →
      Surjective (fderiv ℝ (fun z => ζ (f z).1 (‖(f z).2‖⁻¹ • (f z).2)) 0)) :
    Tendsto (fun r : ℝ => (holonomyCylinder A fun τ => f (r * Complex.exp (τ * Complex.I))).re)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, η, hη, hδ, h2⟩ := exists_disc hf h1
  have h0 : δ 0 = f 0 := by simpa using (h2 0 (by simp)).1
  refine tendsto_circle hη (fun y hy => (h2 y hy).1) (fun c => (holonomyCylinder A c).re)
    ((hA.2.2 δ hδ fun y hy => ?_).1 (h0 ▸ hS) fun V ζ hV hζ => ?_)
  · rw [(h2 y hy).1]
    exact ⟨(h2 y hy).2.1, fun hy0 => (h2 y hy).2.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')
      (by simpa using hy0))⟩
  · have h3 := ht V ζ (h0 ▸ hV) hζ
    have h4 : DifferentiableAt ℝ (fun z => ζ (f z).1 (‖(f z).2‖⁻¹ • (f z).2)) 0 := by
      by_contra h4
      obtain ⟨v, hv⟩ := h3 1
      rw [fderiv_zero_of_not_differentiableAt h4] at hv
      exact zero_ne_one hv
    rw [(hasFDerivAt_disc (g := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)) (fun y hy => (h2 y hy).1)
      h4.hasFDerivAt).fderiv]
    refine h3.comp fun z => ⟨plane.symm (η⁻¹ • z), ?_⟩
    simp [hη.ne']

/-- **The holonomy around the sheet** tends to `-1`. -/
theorem tendsto_holonomyCylinder (hP1 : ∀ p ∈ P, ‖p.2‖ = 1) (hP : f 0 ∈ P) (hS : f 0 ∉ S)
    {V : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} (hV : f 0 ∈ V) (hζ : IsSurfaceFunctionOn P V ζ)
    (ht : Injective (fderiv ℝ (fun z => ζ (f z).1 (‖(f z).2‖⁻¹ • (f z).2)) 0)) :
    Tendsto (fun r : ℝ => holonomyCylinder A fun τ => f (r * Complex.exp (τ * Complex.I)))
      (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨δ, η, hη, hδ, h2⟩ := exists_disc hf h1
  have h0 : δ 0 = f 0 := by simpa using (h2 0 (by simp)).1
  refine tendsto_circle hη (fun y hy => (h2 y hy).1) (holonomyCylinder A)
    ((hA.2.2 δ hδ fun y hy => ?_).2 (h0 ▸ hP) (h0 ▸ hS) fun φ hφ hφ0 hφP hφi => ?_)
  · rw [(h2 y hy).1]
    exact ⟨(h2 y hy).2.1, fun hy0 => (h2 y hy).2.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')
      (by simpa using hy0))⟩
  · set g : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
    obtain ⟨G, hG⟩ : ∃ G, HasFDerivAt g G (f 0) :=
      ⟨_, ((contDiffAt_surfaceFunction hζ (hP1 _ hP) hV).differentiableAt (by simp)).hasFDerivAt⟩
    have h3 : HasFDerivAt (fun z => g (f z)) _ 0 :=
      HasFDerivAt.comp 0 (g := g) hG (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h4 := (hasFDerivAt_disc (fun y hy => (h2 y hy).1) h3).unique
      (HasFDerivAt.comp 0 (g := g) (h0 ▸ hG) (hδ.differentiable (by simp) 0).hasFDerivAt)
    have h5 := (HasFDerivAt.comp 0 (g := g) ((hφ0.trans h0) ▸ hG)
      (hφ.differentiable (by simp) 0).hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℂ) 0).congr_of_eventuallyEq ?_)
    · show Injective ((fderiv ℝ δ 0).coprod (fderiv ℝ φ 0))
      refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => ?_
      rw [ContinuousLinearMap.coprod_apply] at hab
      have h6 : G (fderiv ℝ δ 0 a) + G (fderiv ℝ φ 0 b) = 0 := by rw [← map_add, hab, map_zero]
      have h7 : G (fderiv ℝ φ 0 b) = 0 := DFunLike.congr_fun h5 b
      rw [h7, add_zero] at h6
      rw [h3.fderiv] at ht
      have h8 := (injective_iff_map_eq_zero _).1 ht _ ((DFunLike.congr_fun h4 a).trans h6)
      have ha : a = 0 := by simpa [hη.ne'] using h8
      rw [ha, map_zero, zero_add] at hab
      exact Prod.ext ha ((injective_iff_map_eq_zero _).1 hφi b hab)
    · filter_upwards [hφP, hφ.continuous.continuousAt.eventually
        (hζ.1.mem_nhds ((hφ0.trans h0) ▸ hV))] with v hv hv'
      have h7 := hP1 _ hv
      simp only [g, comp_apply, h7, inv_one, one_smul]
      exact (hζ.2.2.1 _ _ h7 hv').2 hv

end FurtherProofs.Orbifold

/-
Lemmas only: the map that moves a collar along its flow to the levels of a profile.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Flow
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Collapsing a collar along a flow

A collar flow and a profile `ψ` above the identity give the map that moves `x` along the flow from
the level `f x` to the level `ψ (f x)`.  Where the profile is constant it is the projection along
the field to one level: it kills the field and maps the level through `x` submersively to the level
through the image, so a function composed with it is a product along the field there.  Where the
slope of the profile is not zero its derivative is injective.

## Main results

* `FloerLinks.Detection.IsCollarFlow.collarMap_field`: a constant profile kills the field.
* `FloerLinks.Detection.IsCollarFlow.collarMap_tangent`: it reaches each tangent vector of the
  level of the image.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace FloerLinks.Detection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of moving each point along a flow for its own time. -/
theorem exists_hasFDerivAt_flow_comp {Θ : ℝ → E → E}
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {τ : E → ℝ} {τ' : E →L[ℝ] ℝ} {x n : E}
    (hτ : HasFDerivAt τ τ' x) (hn : HasDerivAt (fun s => Θ s x) n 0) :
    ∃ A : E ≃L[ℝ] E, HasFDerivAt (Θ (τ x)) (A : E →L[ℝ] E) x ∧
      HasFDerivAt (fun y => Θ (τ y) y)
        ((A : E →L[ℝ] E) ∘L (ContinuousLinearMap.id ℝ E + τ'.smulRight n)) x := by
  set D := fderiv ℝ (fun p : ℝ × E => Θ p.1 p.2) (τ x, x) with hD_def
  have hD : HasFDerivAt (fun p : ℝ × E => Θ p.1 p.2) D (τ x, x) :=
    (hΘ.differentiable (by simp) _).hasFDerivAt
  have hΘt : ∀ t y, HasFDerivAt (Θ t) (fderiv ℝ (Θ t) y) y := fun t y =>
    ((hΘ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt
  have hcomp : ∀ a b y, a + b = 0 →
      (fderiv ℝ (Θ a) (Θ b y)).comp (fderiv ℝ (Θ b) y) = ContinuousLinearMap.id ℝ E :=
    fun a b y hab => ((hΘt a _).comp y (hΘt b y)).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [← hadd, hab, h0]))
  have hback : Θ (-τ x) (Θ (τ x) x) = x := by rw [← hadd, neg_add_cancel, h0]
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (Θ (τ x)) x)
    (fderiv ℝ (Θ (-τ x)) (Θ (τ x) x))
    (fun u => by simpa using congrArg (fun L => L u) (hcomp (-τ x) (τ x) x (neg_add_cancel _)))
    (fun u => by
      have := congrArg (fun L => L u) (hcomp (τ x) (-τ x) (Θ (τ x) x) (add_neg_cancel _))
      rw [hback] at this
      simpa using this)
  refine ⟨A, hΘt _ _, (hD.comp (f := fun y => (τ y, y)) x
      (hτ.prodMk (hasFDerivAt_id x))).congr_fderiv ?_⟩
  have hright : ∀ u, D (0, u) = A u := fun u => by
    have h := (hD.comp x ((hasFDerivAt_const (τ x) x).prodMk (hasFDerivAt_id x))).unique
        (hΘt (τ x) x)
    have e := congrArg (fun L => L u) h
    show D (0, u) = fderiv ℝ (Θ (τ x)) x u
    simpa using e
  have hleft : D (1, 0) = A n := by
    have h₁ : HasDerivAt (fun s => Θ (τ x + s) x) (D (1, 0)) 0 :=
      (hD.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).const_add (τ x)).prodMk (hasDerivAt_const (0 : ℝ) x)) (by simp))
    have h₂ : HasDerivAt (fun s => Θ (τ x + s) x) (A n) 0 := by
      have := (hΘt (τ x) x).comp_hasDerivAt_of_eq (0 : ℝ) hn (h0 x).symm
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun s => hadd _ _ _)
    exact h₁.unique h₂
  ext u
  have : (τ' u, u) = τ' u • ((1 : ℝ), (0 : E)) + ((0 : ℝ), u) := by simp
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearEquiv.coe_coe, this, map_add, map_smul, hleft, hright, add_comm]

namespace IsCollarFlow

variable {f : E → ℝ} {W : E → E} {O K : Set E} {c₀ c : ℝ} {Θ : ℝ → E → E} {ψ : ℝ → ℝ}
  (h : IsCollarFlow f W O K c₀ c Θ) {x : E}

include h

/-- In the collar the velocity raises `f` at slope one. -/
theorem slope_eq_one (hf : Differentiable ℝ f) (hx : x ∈ O) (hlt : f x < c₀) :
    fderiv ℝ f x ((fderiv ℝ f x (W x))⁻¹ • W x) = 1 := by
  have h₁ : HasDerivWithinAt (fun s => f (Θ s x)) 1 (Ici 0) 0 := by
    refine ((hasDerivWithinAt_id (0 : ℝ) _).const_add (f x)).congr_of_eventuallyEq ?_
      (by simp [h.zero])
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ))
      (Iio_mem_nhds (show (0 : ℝ) < c₀ - f x by linarith))] with s hs
    simpa using h.level x hx s hs.1 (by linarith [mem_Iio.1 hs.2])
  have h₂ := (hf x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (h.velocity_eq x hx hlt.le)
    (h.zero x).symm
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₂.hasDerivWithinAt h₁

/-- The field is transverse to the levels in the collar. -/
theorem slope_ne_zero (hf : Differentiable ℝ f) (hx : x ∈ O) (hlt : f x < c₀) :
    fderiv ℝ f x (W x) ≠ 0 := fun e => by simpa [e] using h.slope_eq_one hf hx hlt

/-- The map of a profile is smooth. -/
theorem contDiff_collarMap (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ fun y => Θ (ψ (f y) - f y) y :=
  h.contDiff.comp (((hψ.comp hf).sub hf).prodMk contDiff_id)

/-- It stays in `K`. -/
theorem collarMap_mem (hle : f x ≤ ψ (f x)) (hx : x ∈ O) : Θ (ψ (f x) - f x) x ∈ K :=
  h.mem x hx _ (sub_nonneg.2 hle)

/-- It maps levels by the profile. -/
theorem apply_collarMap (hle : f x ≤ ψ (f x)) (hx : x ∈ O) (hlt : ψ (f x) ≤ c₀) :
    f (Θ (ψ (f x) - f x) x) = ψ (f x) := by
  rw [h.level x hx _ (sub_nonneg.2 hle) (by simpa using hlt)]
  ring

/-- The derivative of the map of a profile in the collar. -/
theorem exists_hasFDerivAt_collarMap (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hle : ∀ y, y ≤ ψ y) (hO : IsOpen O) (hx : x ∈ O) (hlt : ψ (f x) < c₀) :
    ∃ A : E ≃L[ℝ] E, HasFDerivAt (fun y => Θ (ψ (f y) - f y) y)
      ((A : E →L[ℝ] E) ∘L (ContinuousLinearMap.id ℝ E +
        ((deriv ψ (f x) - 1) • fderiv ℝ f x).smulRight ((fderiv ℝ f x (W x))⁻¹ • W x))) x ∧
      ∀ u, fderiv ℝ f (Θ (ψ (f x) - f x) x) (A u) = fderiv ℝ f x u := by
  have hτ : HasFDerivAt (fun y => ψ (f y) - f y) ((deriv ψ (f x) - 1) • fderiv ℝ f x) x :=
    (((hψ (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).sub
      (hf x).hasFDerivAt).congr_fderiv (by rw [sub_smul, one_smul])
  obtain ⟨A, hA, hd⟩ := exists_hasFDerivAt_flow_comp h.contDiff h.zero h.add hτ
    (h.velocity_eq x hx ((hle _).trans hlt.le))
  refine ⟨A, hd, fun u => ?_⟩
  have hloc : (fun y => f (Θ (ψ (f x) - f x) y)) =ᶠ[𝓝 x] fun y => f y + (ψ (f x) - f x) := by
    filter_upwards [hO.mem_nhds hx, (hf.continuous.add continuous_const).continuousAt.eventually
      (gt_mem_nhds (show f x + (ψ (f x) - f x) < c₀ by linarith))] with y hy hyc
    exact h.level y hy _ (sub_nonneg.2 (hle _)) hyc.le
  have e := ((hf _).hasFDerivAt.comp x hA).unique
    (((hf x).hasFDerivAt.add_const (ψ (f x) - f x)).congr_of_eventuallyEq hloc)
  simpa using congrArg (fun L => L u) e

/-- **A constant profile kills the field.** -/
theorem collarMap_field (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ) (hle : ∀ y, y ≤ ψ y)
    (hO : IsOpen O) (hx : x ∈ O) (hlt : ψ (f x) < c₀) (hflat : deriv ψ (f x) = 0) :
    fderiv ℝ (fun y => Θ (ψ (f y) - f y) y) x (W x) = 0 := by
  obtain ⟨A, hA, -⟩ := h.exists_hasFDerivAt_collarMap hf hψ hle hO hx hlt
  simp [hA.fderiv, hflat, smul_smul, h.slope_ne_zero hf hx ((hle _).trans_lt hlt)]

/-- **It reaches each tangent vector of the level of the image from the level of the point.** -/
theorem collarMap_tangent (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ) (hle : ∀ y, y ≤ ψ y)
    (hO : IsOpen O) (hx : x ∈ O) (hlt : ψ (f x) < c₀) {u : E}
    (hu : fderiv ℝ f (Θ (ψ (f x) - f x) x) u = 0) :
    ∃ w, fderiv ℝ f x w = 0 ∧ fderiv ℝ (fun y => Θ (ψ (f y) - f y) y) x w = u := by
  obtain ⟨A, hA, hAf⟩ := h.exists_hasFDerivAt_collarMap hf hψ hle hO hx hlt
  have hw : fderiv ℝ f x (A.symm u) = 0 := by rw [← hAf, A.apply_symm_apply, hu]
  exact ⟨A.symm u, hw, by simp [hA.fderiv, hw]⟩

/-- Where the slope of the profile is not zero, the derivative is injective. -/
theorem collarMap_injective (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hle : ∀ y, y ≤ ψ y) (hO : IsOpen O) (hx : x ∈ O) (hlt : ψ (f x) < c₀)
    (hne : deriv ψ (f x) ≠ 0) :
    Function.Injective (fderiv ℝ (fun y => Θ (ψ (f y) - f y) y) x) := by
  obtain ⟨A, hA, -⟩ := h.exists_hasFDerivAt_collarMap hf hψ hle hO hx hlt
  rw [hA.fderiv, injective_iff_map_eq_zero]
  intro u hu
  have h' : u + ((deriv ψ (f x) - 1) * fderiv ℝ f x u) • ((fderiv ℝ f x (W x))⁻¹ • W x) = 0 :=
    A.injective (by simpa using hu)
  have hdu : fderiv ℝ f x u = 0 := by
    have := congrArg (fderiv ℝ f x) h'
    rw [map_add, map_smul, h.slope_eq_one hf hx ((hle _).trans_lt hlt), map_zero, smul_eq_mul,
      mul_one] at this
    exact (mul_eq_zero.1 (show deriv ψ (f x) * fderiv ℝ f x u = 0 by linarith)).resolve_left hne
  simpa [hdu] using h'

end IsCollarFlow

end FloerLinks.Detection

/-
Local diffeomorphisms of Euclidean three-space, and smooth square roots of complex functions.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-!
# Local diffeomorphisms for the construction of bifold charts

A map of three-space is a local diffeomorphism at a point when it is smooth on a neighbourhood of
the point and its derivative there is bijective.  Such maps have smooth local inverses, compose,
and are recognised from a smooth left inverse.  A complex function that is smooth near a point
where it does not vanish has a smooth square root there.

## Main results

* `GaugeAnalysis.WebAtlas.IsDiffeoAt.exists_chart`: the inverse function theorem, smooth on open sets.
* `GaugeAnalysis.WebAtlas.exists_smooth_sqrt`: smooth square roots.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A map is smooth on a neighbourhood of the point `x`. -/
def SmoothNear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E3 → F) (x : E3) :
    Prop :=
  ∀ᶠ r in 𝓝 x, ContDiffAt ℝ ∞ f r

namespace SmoothNear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E3 → F} {x : E3}

theorem contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

theorem differentiableAt (h : SmoothNear f x) : DifferentiableAt ℝ f x :=
  h.contDiffAt.differentiableAt (by simp)

theorem of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  Eventually.of_forall fun _ => h.contDiffAt

theorem of_contDiffOn {s : Set E3} (hs : IsOpen s) (h : ContDiffOn ℝ ∞ f s) (hx : x ∈ s) :
    SmoothNear f x := by
  filter_upwards [hs.mem_nhds hx] with r hr
  exact h.contDiffAt (hs.mem_nhds hr)

theorem congr (h : SmoothNear f x) (e : g =ᶠ[𝓝 x] f) : SmoothNear g x := by
  filter_upwards [h, e.eventuallyEq_nhds] with r hr he
  exact hr.congr_of_eventuallyEq he

/-- Smoothness near a point passes to composites. -/
theorem comp {g : E3 → E3} {f : E3 → F} (hf : SmoothNear f (g x)) (hg : SmoothNear g x) :
    SmoothNear (fun r => f (g r)) x := by
  filter_upwards [hg.contDiffAt.continuousAt hf, hg] with r hfr hgr
  exact ContDiffAt.comp r (show ContDiffAt ℝ ∞ f (g r) from hfr) hgr

/-- A smooth map between two further normed spaces may be applied after a smooth map. -/
theorem map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : F → G}
    (hφ : ContDiff ℝ ∞ φ) (hf : SmoothNear f x) : SmoothNear (fun r => φ (f r)) x :=
  hf.mono fun r hr => hφ.contDiffAt.comp r hr

/-- A smooth map is smooth on an open neighbourhood of the point. -/
theorem exists_contDiffOn (h : SmoothNear f x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 h
  exact ⟨U, hUo, hx, fun r hr => (hU r hr).contDiffWithinAt⟩

end SmoothNear

/-- The map `f` is a local diffeomorphism at `x`. -/
structure IsDiffeoAt (f : E3 → E3) (x : E3) : Prop where
  /-- It is smooth near the point. -/
  smooth : SmoothNear f x
  /-- Its derivative at the point is bijective. -/
  bij : Function.Bijective (fderiv ℝ f x)

/-- A bijective linear endomorphism of three-space as a continuous linear equivalence. -/
def equivOfBijective (L : E3 →L[ℝ] E3) (h : Function.Bijective L) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective L.toLinearMap h).toContinuousLinearEquiv

theorem coe_equivOfBijective (L : E3 →L[ℝ] E3) (h : Function.Bijective L) :
    (equivOfBijective L h : E3 →L[ℝ] E3) = L :=
  ContinuousLinearMap.ext fun _ => rfl

/-- An injective linear endomorphism of three-space is bijective. -/
theorem bijective_of_injective {L : E3 →L[ℝ] E3} (h : Function.Injective L) :
    Function.Bijective L :=
  ⟨h, L.toLinearMap.injective_iff_surjective.1 h⟩

/-- A surjective linear endomorphism of three-space is bijective. -/
theorem bijective_of_surjective {L : E3 →L[ℝ] E3} (h : Function.Surjective L) :
    Function.Bijective L :=
  ⟨L.toLinearMap.injective_iff_surjective.2 h, h⟩

namespace IsDiffeoAt

variable {f g : E3 → E3} {x : E3}

theorem differentiableAt (h : IsDiffeoAt f x) : DifferentiableAt ℝ f x :=
  h.smooth.differentiableAt

theorem id : IsDiffeoAt (fun r => r) x :=
  ⟨SmoothNear.of_contDiff contDiff_id, by rw [fderiv_fun_id]; exact Function.bijective_id⟩

theorem congr (h : IsDiffeoAt f x) (e : g =ᶠ[𝓝 x] f) : IsDiffeoAt g x :=
  ⟨h.smooth.congr e, by rw [e.fderiv_eq]; exact h.bij⟩

theorem comp (hg : IsDiffeoAt g (f x)) (hf : IsDiffeoAt f x) :
    IsDiffeoAt (fun r => g (f r)) x := by
  refine ⟨hg.smooth.comp hf.smooth, ?_⟩
  rw [fderiv_fun_comp (g := g) x hg.differentiableAt hf.differentiableAt]
  exact hg.bij.comp hf.bij

/-- A linear automorphism is a local diffeomorphism. -/
theorem of_linear (L : E3 ≃L[ℝ] E3) : IsDiffeoAt L x :=
  ⟨SmoothNear.of_contDiff L.contDiff, by rw [L.fderiv]; exact L.bijective⟩

/-- A smooth map with a smooth left inverse is a local diffeomorphism. -/
theorem of_leftInverse (hf : SmoothNear f x) (hg : DifferentiableAt ℝ g (f x))
    (e : ∀ᶠ r in 𝓝 x, g (f r) = r) : IsDiffeoAt f x := by
  refine ⟨hf, bijective_of_injective fun v w hvw => ?_⟩
  have h1 : (fun r => g (f r)) =ᶠ[𝓝 x] fun r => r := e
  have h2 := fderiv_fun_comp (g := g) x hg hf.differentiableAt
  rw [h1.fderiv_eq, fderiv_fun_id] at h2
  have hv := DFunLike.congr_fun h2 v
  have hw := DFunLike.congr_fun h2 w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [hv, hw, hvw]

/-- The inverse function theorem, with smoothness on open sets: near `x` the map is a
diffeomorphism of open sets. -/
theorem exists_chart (h : IsDiffeoAt f x) :
    ∃ e : OpenPartialHomeomorph E3 E3, (∀ r, e r = f r) ∧ x ∈ e.source ∧
      (∀ r ∈ e.source, IsDiffeoAt f r) ∧ ∀ y ∈ e.target, IsDiffeoAt e.symm y := by
  have hd : HasFDerivAt f (equivOfBijective _ h.bij : E3 →L[ℝ] E3) x := by
    rw [coe_equivOfBijective]
    exact h.differentiableAt.hasFDerivAt
  let e₀ := h.smooth.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  obtain ⟨U, hUo, hxU, hU⟩ := h.smooth.exists_contDiffOn
  have hcont : ContinuousOn (fderiv ℝ f) U := hU.continuousOn_fderiv_of_isOpen hUo (by simp)
  let W := U ∩ fderiv ℝ f ⁻¹' range ((↑) : (E3 ≃L[ℝ] E3) → E3 →L[ℝ] E3)
  have hWo : IsOpen W := hcont.isOpen_inter_preimage hUo ContinuousLinearEquiv.isOpen
  have hxW : x ∈ W := ⟨hxU, equivOfBijective _ h.bij, coe_equivOfBijective _ h.bij⟩
  let e := e₀.restrOpen W hWo
  have hsrc : e.source = e₀.source ∩ W := rfl
  have hee : ∀ r, e r = f r := fun r => rfl
  have hdiff : ∀ r ∈ e.source, IsDiffeoAt f r := by
    intro r hr
    obtain ⟨L, hL⟩ := hr.2.2
    refine ⟨SmoothNear.of_contDiffOn hUo hU hr.2.1, ?_⟩
    rw [← hL]
    exact L.bijective
  refine ⟨e, hee, ⟨h.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), hxW⟩,
    hdiff, fun y hy => ?_⟩
  have hsm : SmoothNear e.symm y := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    have hr := hdiff _ (e.map_target hz)
    refine e.contDiffAt_symm hz (f₀' := equivOfBijective _ hr.bij) ?_ hr.smooth.contDiffAt
    rw [coe_equivOfBijective]
    exact hr.differentiableAt.hasFDerivAt
  refine IsDiffeoAt.of_leftInverse hsm (hdiff _ (e.map_target hy)).differentiableAt ?_
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact e.right_inv hz

/-- A local diffeomorphism is injective near the point. -/
theorem injOn_nhds (h : IsDiffeoAt f x) : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨e, he, hx, -, -⟩ := h.exists_chart
  exact ⟨e.source, e.open_source.mem_nhds hx, fun a ha b hb hab => e.injOn ha hb
    (by rw [he, he]; exact hab)⟩

/-- A local diffeomorphism maps neighbourhoods onto neighbourhoods. -/
theorem image_mem_nhds (h : IsDiffeoAt f x) {U : Set E3} (hU : U ∈ 𝓝 x) :
    f '' U ∈ 𝓝 (f x) := by
  obtain ⟨e, he, hx, -, -⟩ := h.exists_chart
  refine mem_of_superset (he x ▸ e.image_mem_nhds hx hU) ?_
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨r, hr, (he r).symm⟩

end IsDiffeoAt

/-- A complex function that is smooth near a point and does not vanish there has a smooth square
root near the point. -/
theorem exists_smooth_sqrt {c : E3 → ℂ} {x : E3} (hc : SmoothNear c x) (h0 : c x ≠ 0) :
    ∃ d : E3 → ℂ, SmoothNear d x ∧ d x ≠ 0 ∧ ∀ᶠ r in 𝓝 x, d r ^ 2 = c r := by
  obtain ⟨d₀, hd₀⟩ := IsAlgClosed.exists_pow_nat_eq (c x) two_pos
  have hd0 : d₀ ≠ 0 := by
    rintro rfl
    simp [h0.symm] at hd₀
  refine ⟨fun r => d₀ * Complex.exp (Complex.log (c r / c x) / 2), ?_,
    mul_ne_zero hd0 (Complex.exp_ne_zero _), ?_⟩
  · have hev : ∀ᶠ r in 𝓝 x, c r / c x ∈ Complex.slitPlane :=
      (hc.contDiffAt.continuousAt.div_const _).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by simp [h0]))
    filter_upwards [hc, hev] with r hr hrs
    refine contDiffAt_const.mul ?_
    have hlog : ContDiffAt ℝ ∞ Complex.log (c r / c x) :=
      (Complex.contDiffAt_log hrs).restrict_scalars ℝ
    exact (Complex.contDiff_exp.contDiffAt).comp r
      ((hlog.comp r (hr.div_const _)).div_const _)
  · filter_upwards [hc.contDiffAt.continuousAt.eventually_ne h0] with r hr
    rw [mul_pow, hd₀, ← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Complex.log (c r / c x) / 2) = Complex.log (c r / c x) by
      push_cast; ring, Complex.exp_log (div_ne_zero hr h0)]
    field_simp

end GaugeAnalysis.WebAtlas

end

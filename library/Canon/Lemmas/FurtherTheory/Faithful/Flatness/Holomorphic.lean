/-
Holomorphic sections and functions as germs.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Potential
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Operator
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Holomorphic sections and functions as germs

On a vector space with a family of Kähler structures a section is holomorphic in the sense of germs
when its covariant derivatives near the point are complex linear.  Every function that is
holomorphic for one of the complex structures extends to a family of functions that are holomorphic
for all of them.

## Main results

* `FurtherTheory.Faithful.IsKaehlerFamilyAt.isHolomorphic_iff`;
* `FurtherTheory.Faithful.IsKaehlerFamilyAt.exists_extension`.
-/

open Filter Matrix
open scoped Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

/-- The germs of the functions that are smooth near the point. -/
def smoothGerm.smoothNear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : V) :
    Submonoid (smoothGerm x) where
  carrier := {γ | ∃ f : V → ℂ, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) ∧ IsGermOf γ f}
  one_mem' := ⟨fun _ => 1, .of_forall fun _ => contDiffAt_const, rfl⟩
  mul_mem' := by
    rintro γ γ' ⟨f, hf, hγ⟩ ⟨f', hf', hγ'⟩
    exact ⟨_, (hf.and hf').mono fun y h => h.1.mul h.2, hγ.mul hγ'⟩

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {θ : E → E →L[ℝ] ℝ} {J : T × E → E →L[ℝ] E} {ζ : T × E → ι → ℂ} {p₀ : T × E}
  (h : IsKaehlerFamilyAt θ J ζ p₀) (b : Module.Basis (ι ⊕ ι) ℝ E) {q : ℂ} {Φ F : smoothGerm p₀}
  {f : T × E → ℂ}

omit [FiniteDimensional ℝ E] in
/-- The derivative along the first variable of a function of the second one. -/
theorem fderiv_comp_snd_apply (g : E → ℂ) (p : T × E) (v : T) :
    fderiv ℝ (fun p : T × E => g p.2) p (v, 0) = 0 := by
  by_cases hg : DifferentiableAt ℝ (fun p : T × E => g p.2) p
  · rw [← hg.lineDeriv_eq_fderiv, lineDeriv]
    simp
  · rw [fderiv_zero_of_not_differentiableAt hg, _root_.zero_apply]

/-- The connection form does not depend on the parameter. -/
theorem IsKaehlerFamilyAt.deriv_pot (v : T) (j : ι ⊕ ι) :
    deriv (v, 0) ((h.hitchinFrame b q Φ).pot j) = 0 := by
  have h1 : IsGermOf ((h.hitchinFrame b q Φ).pot j) fun p => (θ p.2 (b j) : ℂ) := rfl
  have h0 : IsGermOf (0 : smoothGerm p₀) fun _ => 0 := rfl
  exact (h1.deriv (v, 0)).ext h0 (.of_forall fun p =>
    fderiv_comp_snd_apply (fun x => (θ x (b j) : ℂ)) p v)

/-- The germ of a section is holomorphic when its covariant derivatives are complex linear. -/
theorem IsKaehlerFamilyAt.isHolomorphic_iff (hF : IsGermOf F f) :
    (h.hitchinFrame b q Φ).IsHolomorphic F ↔ ∀ᶠ p in 𝓝 p₀, ∀ v,
      fibreCov θ q f p (J p v) = Complex.I * fibreCov θ q f p v := by
  have h0 : ∀ k l, IsGermOf ((h.hitchinFrame b q Φ).J k l) fun p => (b.coord l (J p (b k)) : ℂ) :=
    fun k l => rfl
  have h1 : ∀ j, IsGermOf (∑ k, (h.hitchinFrame b q Φ).J j k * (h.hitchinFrame b q Φ).cov k F)
      fun p => fibreCov θ q f p (J p (b j)) := fun j =>
    (IsGermOf.sum fun k _ => (h0 j k).mul (h.isGermOf_cov b hF k)).congr (.of_forall fun p =>
      (apply_eq_sum_coord b (fibreCov θ q f p) (J p (b j))).symm)
  have h2 : ∀ j, IsGermOf (Complex.I • (h.hitchinFrame b q Φ).cov j F)
      fun p => Complex.I * fibreCov θ q f p (b j) := fun j => (h.isGermOf_cov b hF j).smul _
  constructor
  · intro hF
    filter_upwards [eventually_all.2 fun j => (h1 j).eventuallyEq (hF j ▸ h2 j)] with p hp v
    have e := apply_eq_sum_coord b ((fibreCov θ q f p).comp (J p)) v
    rw [ContinuousLinearMap.comp_apply] at e
    rw [e, apply_eq_sum_coord b (fibreCov θ q f p) v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply, hp j]
    ring
  · exact fun hp j => (h1 j).ext (h2 j) (hp.mono fun p hp => hp _)

/-- The germ of a holomorphic function has no derivatives along the conjugate coordinates. -/
theorem IsKaehlerFamilyAt.del_eq_zero (hF : IsGermOf F f)
    (hf : ∀ᶠ p in 𝓝 p₀, ∀ v, fderiv ℝ f p (0, J p v) = Complex.I * fderiv ℝ f p (0, v)) (a : ι) :
    (h.hitchinFrame b q Φ).del (Sum.inr a) F = 0 := by
  have h1 : (h.hitchinFrame b 0 Φ).IsHolomorphic F := (h.isHolomorphic_iff b hF).2 <| by
    filter_upwards [hf] with p hp v
    simp only [fibreCov_apply, zero_mul, add_zero, hp]
  have h2 := HitchinFrame.isHolomorphic_iff.1 h1 a
  have h3 : (h.hitchinFrame b 0 Φ).conn (Sum.inr a) = 0 := zero_smul ℂ _
  rwa [HitchinFrame.coordCov_apply, h3, zero_mul, add_zero] at h2

omit [DecidableEq ι] in
include h in
/-- **Extension of holomorphic functions.**  A function that is holomorphic for the complex
structure of one parameter extends to a family that is holomorphic for those of all parameters. -/
theorem IsKaehlerFamilyAt.exists_extension (hζ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ζ p) {f : E → ℂ}
    (hf : ∀ᶠ x in 𝓝 p₀.2, ContDiffAt ℝ ∞ f x)
    (hfJ : ∀ᶠ x in 𝓝 p₀.2, ∀ v, fderiv ℝ f x (J (p₀.1, x) v) = Complex.I * fderiv ℝ f x v) :
    ∃ φ : T × E → ℂ, (∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ φ p) ∧ (∀ᶠ x in 𝓝 p₀.2, φ (p₀.1, x) = f x) ∧
      ∀ᶠ p in 𝓝 p₀, ∀ v, fderiv ℝ φ p (0, J p v) = Complex.I * fderiv ℝ φ p (0, v) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨t₀, x₀⟩ := p₀
  let z : E → ι → ℂ := fun x => ζ (t₀, x)
  have hx : Tendsto (fun x : E => (t₀, x)) (𝓝 x₀) (𝓝 (t₀, x₀)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hz : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ z x := (hx.eventually hζ).mono fun x hx =>
    hx.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hzd : ∀ᶠ x in 𝓝 x₀, HasFDerivAt z ((fderiv ℝ ζ (t₀, x)).comp (ContinuousLinearMap.inr ℝ T E))
      x := (hx.eventually hζ).mono fun x h =>
        (h.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t₀ x)
  obtain ⟨G, hG0, hGz, hG⟩ := exists_smoothInverse hz (by
    rw [hzd.self_of_nhds.fderiv]
    exact h.bijective)
  let e : E ≃L[ℝ] ι → ℂ := (LinearEquiv.ofBijective
    ((fderiv ℝ ζ (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ T E)).toLinearMap
      h.bijective).toContinuousLinearEquiv
  have hGt : Tendsto G (𝓝 (z x₀)) (𝓝 x₀) := by
    simpa only [hG0] using hG.self_of_nhds.2.continuousAt.tendsto
  have hΨ : ∀ᶠ y in 𝓝 (z x₀), ContDiffAt ℝ ∞ (f ∘ G) y := by
    filter_upwards [hG, hGt.eventually hf] with y hy hy'
    exact hy'.comp y hy.2
  -- the function is complex linear in the coordinates
  have hlin : ∀ᶠ y in 𝓝 (z x₀), ∀ w,
      fderiv ℝ (f ∘ G) y (Complex.I • w) = Complex.I * fderiv ℝ (f ∘ G) y w := by
    have hA :
        ContinuousAt (fun x => (fderiv ℝ ζ (t₀, x)).comp (ContinuousLinearMap.inr ℝ T E)) x₀ :=
      ContinuousAt.comp (f := fun x : E => (t₀, x))
        ((h.contDiffAt_coord.fderiv_right (m := ∞) le_rfl).clm_comp contDiffAt_const).continuousAt
          (continuous_const.prodMk continuous_id).continuousAt
    have hinv : ∀ᶠ x in 𝓝 x₀, ∃ e' : E ≃L[ℝ] ι → ℂ, (e' : E →L[ℝ] ι → ℂ) =
        (fderiv ℝ ζ (t₀, x)).comp (ContinuousLinearMap.inr ℝ T E) := hA.eventually e.nhds
    filter_upwards [hG, hΨ, hGt.eventually (hGz.eventually_nhds), hGt.eventually hzd,
      hGt.eventually hinv, hGt.eventually hfJ, hGt.eventually (hx.eventually h.holomorphic)]
        with y hy hyd hyG hyz ⟨e', he'⟩ hyJ hyh w
    have h1 : ∀ v, fderiv ℝ f (G y) v = fderiv ℝ (f ∘ G) y (fderiv ℝ ζ (t₀, G y) (0, v)) :=
      fun v => by
        have h2 : f =ᶠ[𝓝 (G y)] (f ∘ G) ∘ z := hyG.mono fun x hx => (congrArg f hx).symm
        have h3 := HasFDerivAt.comp (G y) (g := f ∘ G)
          (by rw [hy.1]; exact (hyd.differentiableAt (by simp)).hasFDerivAt) hyz
        rw [h2.fderiv_eq, h3.fderiv]
        rfl
    obtain ⟨v, rfl⟩ := e'.surjective w
    have h4 : ∀ v, e' v = fderiv ℝ ζ (t₀, G y) (0, v) := fun v =>
      congrArg (fun L : E →L[ℝ] ι → ℂ => L v) he'
    rw [h4, ← hyh, ← h1, ← h1, hyJ]
  have hζc : Tendsto ζ (𝓝 (t₀, x₀)) (𝓝 (z x₀)) := h.contDiffAt_coord.continuousAt
  refine ⟨fun p => f (G (ζ p)), ?_, hGz.mono fun x hx => congrArg f hx, ?_⟩
  · filter_upwards [hζ, hζc.eventually hΨ] with p hp hp'
    exact ContDiffAt.comp (g := f ∘ G) p hp' hp
  · filter_upwards [hζ, hζc.eventually hΨ, hζc.eventually hlin, h.holomorphic]
      with p hp hpd hpl hph v
    have h1 : fderiv ℝ (fun p => f (G (ζ p))) p = (fderiv ℝ (f ∘ G) (ζ p)).comp (fderiv ℝ ζ p) :=
      ((hpd.differentiableAt (by simp)).hasFDerivAt.comp p
        (hp.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hph, hpl]

omit [FiniteDimensional ℝ E] in
/-- The covariant derivative depends on the function near the point only. -/
theorem fibreCov_congr (θ : E → E →L[ℝ] ℝ) (q : ℂ) {f f' : T × E → ℂ} {p : T × E}
    (h : f =ᶠ[𝓝 p] f') : fibreCov θ q f p = fibreCov θ q f' p := by
  rw [fibreCov, fibreCov, h.fderiv_eq, h.self_of_nhds]

omit [FiniteDimensional ℝ E] in
/-- The covariant derivative of a product with a function. -/
theorem fibreCov_mul (θ : E → E →L[ℝ] ℝ) (q : ℂ) {f g : T × E → ℂ} {p : T × E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : E) :
    fibreCov θ q (fun p => f p * g p) p v =
      fderiv ℝ f p (0, v) * g p + f p * fibreCov θ q g p v := by
  have h1 : fderiv ℝ (fun p => f p * g p) p (0, v) =
      f p * fderiv ℝ g p (0, v) + g p * fderiv ℝ f p (0, v) :=
    congrArg (fun L : T × E →L[ℝ] ℂ => L (0, v)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [fibreCov_apply, fibreCov_apply, h1]
  ring

/-- **Extension of holomorphic sections.**  If there is a family of holomorphic sections without
zeros, a section that is holomorphic for the complex structure of one parameter extends to a family
of holomorphic sections. -/
theorem IsKaehlerFamilyAt.exists_isHolomorphic (hζ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ ζ p)
    {F₀ : smoothGerm p₀} (h₀ : F₀ ∈ smoothNear p₀) (hu₀ : IsUnit F₀)
    (hF₀ : (h.hitchinFrame b q Φ).IsHolomorphic F₀) {u : E → ℂ}
    (hu : ∀ᶠ x in 𝓝 p₀.2, ContDiffAt ℝ ∞ u x)
    (huJ : ∀ᶠ x in 𝓝 p₀.2, ∀ v, fibreCov θ q (fun p => u p.2) (p₀.1, x) (J (p₀.1, x) v) =
      Complex.I * fibreCov θ q (fun p => u p.2) (p₀.1, x) v) :
    ∃ F ∈ smoothNear p₀, (h.hitchinFrame b q Φ).IsHolomorphic F ∧
      ∃ f, IsGermOf F f ∧ ∀ᶠ x in 𝓝 p₀.2, f (p₀.1, x) = u x := by
  obtain ⟨g, hg, hFg⟩ := h₀
  have hg0 : ∀ᶠ p in 𝓝 p₀, g p ≠ 0 := hg.self_of_nhds.continuousAt.eventually_ne (by
    rw [← hFg.value_eq]
    exact (hu₀.map (value p₀)).ne_zero)
  have hgJ := (h.isHolomorphic_iff b hFg).1 hF₀
  have hx : Tendsto (fun x : E => (p₀.1, x)) (𝓝 p₀.2) (𝓝 p₀) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hφ : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ (fun p => u p.2 * (g p)⁻¹) p := by
    filter_upwards [continuousAt_snd.eventually hu, hg, hg0] with p hp hpg hp0
    exact (hp.comp p contDiffAt_snd).mul (hpg.inv hp0)
  obtain ⟨φ, hφs, hφu, hφJ⟩ := h.exists_extension hζ (f := fun x => u x * (g (p₀.1, x))⁻¹)
    ((hx.eventually hφ).mono fun x hx => hx.comp x (contDiffAt_const.prodMk contDiffAt_id)) (by
      filter_upwards [hx.eventually hφ, hx.eventually hg, hx.eventually hg0.eventually_nhds, huJ,
        hx.eventually hgJ] with x hx1 hx2 hx3 hx4 hx5 v
      have h1 : (fun p : T × E => u p.2) =ᶠ[𝓝 (p₀.1, x)] fun p => u p.2 * (g p)⁻¹ * g p :=
        hx3.mono fun p hp => (inv_mul_cancel_right₀ hp _).symm
      have h2 := hx4 v
      rw [fibreCov_congr θ q h1, fibreCov_mul θ q (hx1.differentiableAt (by simp))
        (hx2.differentiableAt (by simp)), fibreCov_mul θ q (hx1.differentiableAt (by simp))
          (hx2.differentiableAt (by simp)), hx5] at h2
      have h3 := fderiv_comp_prodMk (x := (p₀.1, x)) (hx1.differentiableAt (by simp))
      refine (h3 _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (h3 v).symm))
      refine mul_right_cancel₀ hx3.self_of_nhds ?_
      linear_combination h2)
  refine ⟨smoothGerm.mk φ hφs.self_of_nhds * F₀, (smoothNear p₀).mul_mem ⟨φ, hφs, rfl⟩ ⟨g, hg, hFg⟩,
    hF₀.mul fun a => h.del_eq_zero b (isGermOf_mk _) hφJ a, _, (isGermOf_mk _).mul hFg, ?_⟩
  filter_upwards [hφu, hx.eventually hg0] with x h1 h2
  rw [h1, inv_mul_cancel_right₀ h2]

end FurtherTheory.Faithful

end

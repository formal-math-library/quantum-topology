/-
Pairs with the same integrals for a phase atlas.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasGauge

/-!
# Pairs with the same integrals

The integrals of a phase atlas against all smooth functions determine a pair up to gauge
transformations.

## Main results

* `FurtherProofs.MonopoleKnot.eq_of_forall_integral_inner`: functions with the same integrals.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_gaugeField`: pairs with the same integrals.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **Functions with the same integrals** against all smooth functions are equal where the weight
does not vanish. -/
theorem eq_of_forall_integral_inner [CompactSpace Y] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {ζ : Y → ℝ}
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) {F F' : Y → H} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ F)
    (hF' : ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ F')
    (h : ∀ U : Y → H, ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ U →
      ∫ y, ζ y * ⟪U y, F y⟫ ∂frameVolume e = ∫ y, ζ y * ⟪U y, F' y⟫ ∂frameVolume e) {y : Y}
    (hy : ζ y ≠ 0) : F y = F' y := by
  have := isOpenPosMeasure_frameVolume he
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ fun y => ζ y • (F y - F' y) := hζ.smul (hF.sub hF')
  have hi : ∀ {F₁ : Y → H}, ContMDiff (𝓡 3) 𝓘(ℝ, H) ∞ F₁ → Integrable (fun y =>
      ζ y * ⟪ζ y • (F y - F' y), F₁ y⟫) (frameVolume e) := fun hF₁ => integrable_frameVolume he
    (hζ.continuous.mul (hU.continuous.inner hF₁.continuous))
  have h1 : ∫ y, ‖ζ y • (F y - F' y)‖ ^ 2 ∂frameVolume e = 0 := by
    rw [← sub_eq_zero.2 (h _ hU), ← integral_sub (hi hF) (hi hF')]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← mul_sub, ← inner_sub_right]
    rw [← real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : Continuous fun y => ‖ζ y • (F y - F' y)‖ ^ 2 := hU.continuous.norm.pow 2
  have h2 := (hc.ae_eq_iff_eq (frameVolume e) (continuous_const (y := (0 : ℝ)))).1
    ((integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) (integrable_frameVolume he hc)).1 h1)
  have h3 : ζ y • (F y - F' y) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (congrFun h2 y))
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left hy)

namespace PhaseAtlas

variable (P : PhaseAtlas e) (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)

/-- A test function that sees one component of one form. -/
theorem exists_total_eq_form (u : (x : Y) → TangentSpace (𝓡 3) x) (k : Fin P.card) (i : Fin 3)
    {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    ∃ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v ∧ ∀ x, P.total he u v 1 x =
      ∫ y, P.weight k y * ⟪f y, x.1 y i - frameDeriv e i (P.phase k x.1) y⟫ ∂frameVolume e := by
  let T : ℝ →L[ℝ] P.Test := ContinuousLinearMap.inl ℝ _ _ ∘L ContinuousLinearMap.single ℝ
    (fun _ : Fin P.card => Fin 3 → ℝ) k ∘L ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) i
  refine ⟨fun y => (Pi.single k (Pi.single i (f y)), 0, 0), T.contMDiff.comp hf, fun x => ?_⟩
  rw [total, Finset.sum_eq_single k (fun l _ hl => by
    simp [form, spinor, transition, spinorSMul, Pi.single_eq_of_ne hl]) (by simp)]
  simp [form, spinor, transition, spinorSMul, Pi.single_apply, mul_comm (f _)]

/-- A test function that sees one spinor. -/
theorem exists_total_eq_spinor (u : (x : Y) → TangentSpace (𝓡 3) x) (k : Fin P.card)
    {U : Y → ℍ[ℝ]} (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ U) :
    ∃ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v ∧ ∀ x, P.total he u v 1 x =
      ∫ y, P.weight k y *
        ⟪U y, spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y)⟫ ∂frameVolume e := by
  let T : ℍ[ℝ] →L[ℝ] P.Test := ContinuousLinearMap.inr ℝ _ _ ∘L ContinuousLinearMap.inl ℝ _ _ ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin P.card => ℍ[ℝ]) k
  refine ⟨fun y => (0, Pi.single k (U y), 0), T.contMDiff.comp hU, fun x => ?_⟩
  have h1 : ∀ (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]), spinorSMul n 1 ψ = ψ := fun n ψ => by simp [spinorSMul]
  rw [total, Finset.sum_eq_single k (fun l _ hl => by
    simp [form, spinor, transition, h1, Pi.single_eq_of_ne hl]) (by simp)]
  simp [form, spinor, transition, h1]

/-- A test function that sees one quotient of two factors. -/
theorem exists_total_eq_transition (u : (x : Y) → TangentSpace (𝓡 3) x) (k l : Fin P.card)
    {b : Y → ℂ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b) :
    ∃ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v ∧ ∀ x, P.total he u v 1 x =
      ∫ y, P.weight k y * P.weight l y *
        ⟪b y, P.factor k x.1 y * (P.factor l x.1 y)⁻¹⟫ ∂frameVolume e := by
  let T : ℂ →L[ℝ] P.Test := ContinuousLinearMap.inr ℝ _ _ ∘L ContinuousLinearMap.inr ℝ _ _ ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin P.card => Fin P.card → ℂ) k ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin P.card => ℂ) l ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine ⟨fun y => (0, 0, Pi.single k (Pi.single l (conj (b y)))), T.contMDiff.comp hb,
    fun x => ?_⟩
  simp only [Complex.inner, mul_comm _ (conj (b _))]
  rw [total, Finset.sum_eq_single k (fun m _ hm => by
    simp [form, spinor, transition, spinorSMul, Pi.single_eq_of_ne hm]) (by simp),
    Finset.sum_eq_single l (fun m _ hm => by
      simp [transition, Pi.single_eq_of_ne hm]) (by simp)]
  simp [form, spinor, transition, spinorSMul]

variable {u : (x : Y) → TangentSpace (𝓡 3) x} [CompactSpace Y]

/-- **Pairs with the same integrals are gauge equivalent.** -/
theorem exists_eq_gaugeField
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ x, u x ≠ 0) {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hx' : IsSmoothField x')
    (h : ∀ v : Y → P.Test, ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v →
      P.total he u v 1 x' = P.total he u v 1 x) :
    ∃ g ∈ gaugeGroup Y, (∀ k, HasConstant e (P.weight k) (P.phase k) g 1) ∧
      x' = gaugeField he u g x := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hn1 := fun y => direction_sq_add_sq_add_sq he u (hu.2 y)
  have hc : ∀ {x : MonopoleFloer.Field Y}, IsSmoothField x →
      IsSmoothFunctionFamily fun _ : ℝ => x.1 := fun hx => isSmoothFunctionFamily_const hx.1
  -- the three expressions agree where the weights do not vanish
  have h1 : ∀ k y, P.weight k y ≠ 0 → ∀ i, x'.1 y i - frameDeriv e i (P.phase k x'.1) y =
      x.1 y i - frameDeriv e i (P.phase k x.1) y := fun k y hy i =>
    eq_of_forall_integral_inner he (P.contMDiff_weight k)
      ((P.isSmoothFunctionFamily_sub_frameDeriv he k (hc hx') i).contMDiff 0)
      ((P.isSmoothFunctionFamily_sub_frameDeriv he k (hc hx) i).contMDiff 0) (fun f hf => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_form he u k i hf
        simp only [← hv', h v hv]) hy
  have h2 : ∀ k y, P.weight k y ≠ 0 → spinorSMul (direction he u y) (P.factor k x'.1 y) (x'.2 y) =
      spinorSMul (direction he u y) (P.factor k x.1 y) (x.2 y) := fun k y hy =>
    eq_of_forall_integral_inner he (P.contMDiff_weight k)
      ((P.isSmoothFunctionFamily_spinorSMul he hn k (hc hx')
        (isSmoothFunctionFamily_const hx'.2)).contMDiff 0)
      ((P.isSmoothFunctionFamily_spinorSMul he hn k (hc hx)
        (isSmoothFunctionFamily_const hx.2)).contMDiff 0) (fun U hU => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_spinor he u k hU
        simp only [← hv', h v hv]) hy
  have h3 : ∀ k l y, P.weight k y ≠ 0 → P.weight l y ≠ 0 →
      P.factor k x'.1 y * (P.factor l x'.1 y)⁻¹ = P.factor k x.1 y * (P.factor l x.1 y)⁻¹ :=
    fun k l y hk hl => eq_of_forall_integral_inner he
      ((P.contMDiff_weight k).mul (P.contMDiff_weight l))
      ((P.isSmoothFunctionFamily_factor_mul_inv he k l (hc hx')).contMDiff 0)
      ((P.isSmoothFunctionFamily_factor_mul_inv he k l (hc hx)).contMDiff 0) (fun b hb => by
        obtain ⟨v, hv, hv'⟩ := P.exists_total_eq_transition he u k l hb
        simp only [Pi.mul_apply, ← hv', h v hv]) (mul_ne_zero hk hl)
  -- half the difference of the forms and its phases
  set b : Y → Fin 3 → ℝ := fun y => (1 / 2 : ℝ) • (x.1 y - x'.1 y)
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp (hx.1.sub hx'.1)
  have hA : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (P.phase k b) := fun k =>
    (P.isSmoothing_phase k).contMDiff he hb
  have hA' : ∀ k, P.phase k x.1 = fun y => P.phase k x'.1 y + 2 * P.phase k b y := fun k => by
    rw [← (P.isSmoothing_phase k).map_add_smul he hx'.1 hb]
    refine congrArg (P.phase k) (funext fun y => funext fun i => ?_)
    simp only [b, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hF : ∀ k y, P.factor k x.1 y =
      P.factor k x'.1 y * Complex.exp (P.phase k b y * Complex.I) := fun k y => by
    rw [factor, factor, hA', ← Complex.exp_add]
    push_cast
    ring_nf
  have hF0 : ∀ k y, P.factor k x'.1 y ≠ 0 := fun k y => Complex.exp_ne_zero _
  choose κ hκ using P.exists_weight_ne_zero
  set g : Y → ℂ := fun y => Complex.exp (P.phase (κ y) b y * Complex.I) with hg
  have hgk : ∀ k y, P.weight k y ≠ 0 → g y = 1 * Complex.exp (P.phase k b y * Complex.I) :=
    fun k y hy => by
    have h4 := h3 (κ y) k y (hκ y) hy
    rw [hF, hF k, mul_inv, mul_mul_mul_comm] at h4
    rw [one_mul, hg]
    exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1
      (mul_eq_left₀ (mul_ne_zero (hF0 _ y) (inv_ne_zero (hF0 k y))) |>.1 h4.symm)
  have hev : ∀ y, g =ᶠ[𝓝 y] fun z => 1 * Complex.exp (P.phase (κ y) b z * Complex.I) := fun y => by
    filter_upwards [(P.contMDiff_weight (κ y)).continuous.continuousAt.eventually_ne (hκ y)]
      with z hz
    exact hgk _ z hz
  have hd : (fun y i => ((g y)⁻¹ * frameDeriv e i g y).im) = b := funext fun y => funext fun i => by
    rw [im_inv_mul_frameDeriv one_ne_zero ((hA (κ y)).mdifferentiableAt (by simp)) (hev y)]
    have h4 := h1 (κ y) y (hκ y) i
    rw [hA' (κ y), frameDeriv_add_mul (((P.isSmoothing_phase (κ y)).contMDiff he
      hx'.1).mdifferentiableAt (by simp)) ((hA (κ y)).mdifferentiableAt (by simp))] at h4
    simp only [b, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith
  refine ⟨g, ⟨fun y => ?_, fun y => Complex.norm_exp_ofReal_mul_I _⟩, fun k y hy => ?_,
    Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)⟩
  · exact (((Complex.ofRealCLM.contDiff.mul (contDiff_const (c := Complex.I))).cexp.contMDiff.comp
      (hA (κ y))).contMDiffAt).congr_of_eventuallyEq ((hev y).trans (by simp [Function.comp_def]))
  · rw [hd, hgk k y hy]
  · have h4 : ((g y)⁻¹ * frameDeriv e i g y).im = b y i := congrFun (congrFun hd y) i
    simp only [gaugeField, h4, b, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · have h4 := h2 (κ y) y (hκ y)
    have h5 : ‖P.factor (κ y) x'.1 y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [← spinorSMul_inv_cancel (hn1 y) h5 (x'.2 y), h4, hF, spinorSMul_spinorSMul (hn1 y),
      mul_right_comm, mul_inv_cancel₀ (hF0 _ y), one_mul]
    rfl

end PhaseAtlas

end FurtherProofs.MonopoleKnot

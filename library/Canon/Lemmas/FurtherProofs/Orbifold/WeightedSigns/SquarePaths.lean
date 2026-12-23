/-
Square integrable sections over a cylinder as paths with an exponential weight.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSplit
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.WholeIdentification

/-!
# Paths with an exponential weight

Square integrable sections over the cylinder of a closed orbifold are square integrable functions of
the time.  Products with continuous functions of the time and translations are the same for both.  So
sections which are square integrable after a multiplication with `exp (a t)` are paths, which do not
depend on `a`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.coeFn_sliceEquiv_smul`: products.
* `FurtherProofs.Orbifold.MetricBundle.coeFn_sliceEquiv_translate`: translations.
* `FurtherProofs.Orbifold.MetricBundle.exists_path`: the paths.
* `FurtherProofs.Orbifold.MetricBundle.exists_inner_path`: inner products.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set MeasureTheory UniformSpace

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **Products with functions of the time**, which need not be bounded. -/
theorem coeFn_sliceEquiv_smul {f g : Lp V 2 T.cylinder.volume} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : g =ᵐ[T.cylinder.volume] fun p => φ p.1 • f p) :
    F.sliceEquiv g =ᵐ[volume] fun t => φ t • F.sliceEquiv f t := by
  have h0 (t : ℝ) : 0 < 1 + φ t ^ 2 := by positivity
  have hc : Continuous fun t => (1 + φ t ^ 2)⁻¹ :=
    (continuous_const.add (hφ.pow 2)).inv₀ fun t => (h0 t).ne'
  let L (c : ℝ →ᵇ ℝ) : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Completion (SmoothSection F) →L[ℝ]
      Completion (SmoothSection F)).compLeftContinuousBounded ℝ c
  let c : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => (1 + φ t ^ 2)⁻¹) hc 1 fun t => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (h0 t).le)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (φ t)])
  let d : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => (1 + φ t ^ 2)⁻¹ * φ t) (hc.mul hφ) 1 fun t => by
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (h0 t).le), inv_mul_le_one₀ (h0 t),
      Real.norm_eq_abs]
    nlinarith [sq_abs (φ t), sq_nonneg (|φ t| - 1)]
  have h1 : F.sliceTerm (L c) g =
      F.sliceTerm (L d) f := Lp.ext <| by
    filter_upwards [F.coeFn_sliceTerm_smul (b := L c) (c := c)
        (fun _ _ => rfl) g, F.coeFn_sliceTerm_smul (b := L d) (c := d)
          (fun _ _ => rfl) f, h] with p h1 h2 h3
    rw [h1, h2, h3, smul_smul]
    rfl
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm (L c) g,
    h1 ▸ F.coeFn_sliceEquiv_sliceTerm (L d) f] with t h2 h3
  have h4 : (1 + φ t ^ 2)⁻¹ • F.sliceEquiv g t = ((1 + φ t ^ 2)⁻¹ * φ t) • F.sliceEquiv f t :=
    h2.symm.trans h3
  rw [mul_smul] at h4
  exact smul_right_injective _ (inv_pos.2 (h0 t)).ne' h4

/-- **Translations.** -/
theorem coeFn_sliceEquiv_translate (c : ℝ) (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv ((T.isIdentification_translate c).lpEquiv V rfl rfl f) =ᵐ[volume]
      fun t => F.sliceEquiv f (t + c) := by
  have h := MetricBundle.coeFn_sliceEquiv_cutLp
    ((T.isIdentification_translate c).isSharedCutoff rfl rfl) (F.isIdentification_translate c)
    (c := c) (fun _ _ => rfl) (θ := fun _ => 1) continuous_const (fun _ => abs_one.le)
    (fun _ => rfl) f
  rw [(T.isIdentification_translate c).cutLp_isSharedCutoff rfl rfl f] at h
  simpa only [one_smul] using h

section Weight

variable {W : Type*} {a c : ℝ} {f g : Lp V 2 T.cylinder.volume}
  {p q : ℝ → Completion (SmoothSection F)}

/-- **Paths with a weight**: sections which differ by exponential functions of the time have one
path. -/
theorem exists_path (F : MetricBundle T V) {P : ℝ → W → Lp V 2 T.cylinder.volume → Prop}
    (hP : ∀ {a b w f g}, P a w f → P b w g →
      g =ᵐ[T.cylinder.volume] fun p => Real.exp ((b - a) * p.1) • f p) :
    ∃ p : W → ℝ → Completion (SmoothSection F), ∀ {a w f}, P a w f →
      F.sliceEquiv f =ᵐ[volume] fun t => Real.exp (a * t) • p w t := by
  have key (w : W) : ∃ p : ℝ → Completion (SmoothSection F), ∀ a f, P a w f →
      F.sliceEquiv f =ᵐ[volume] fun t => Real.exp (a * t) • p t := by
    by_cases h : ∃ a f, P a w f
    · obtain ⟨a, f, hf⟩ := h
      refine ⟨fun t => Real.exp (-(a * t)) • F.sliceEquiv f t, fun b g hg => ?_⟩
      filter_upwards [coeFn_sliceEquiv_smul (F := F) (φ := fun t => Real.exp ((b - a) * t))
        (by fun_prop) (hP hf hg)] with t ht
      rw [ht, smul_smul, ← Real.exp_add, sub_mul, sub_eq_add_neg]
    · exact ⟨0, fun a f hf => (h ⟨a, f, hf⟩).elim⟩
  choose p hp using key
  exact ⟨p, fun {a w f} => hp w a f⟩

/-- The path of a section which is moved in time. -/
theorem path_translate (hf : F.sliceEquiv f =ᵐ[volume] fun t => Real.exp (a * t) • p t)
    (hg : F.sliceEquiv (Real.exp (a * c) • (T.isIdentification_translate (-c)).lpEquiv V rfl rfl f)
      =ᵐ[volume] fun t => Real.exp (a * t) • q t) : q =ᵐ[volume] fun t => p (t - c) := by
  rw [map_smul] at hg
  filter_upwards [hg, Lp.coeFn_smul (Real.exp (a * c)) (F.sliceEquiv
    ((T.isIdentification_translate (-c)).lpEquiv V rfl rfl f)), coeFn_sliceEquiv_translate (-c) f,
    (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae hf] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h3, ← sub_eq_add_neg, h4, smul_smul, ← Real.exp_add, mul_sub,
    add_sub_cancel] at h2
  exact smul_right_injective _ (Real.exp_pos _).ne' h2

omit [CompactSpace N] in
/-- Sections of class `L²_1` are moved in time. -/
theorem exists_jetValue_translate (b c : ℝ) (J : F.cylinder.jets) : ∃ J' : F.cylinder.jets,
    F.cylinder.jetValue J' =
      b • (T.isIdentification_translate c).lpEquiv V rfl rfl (F.cylinder.jetValue J) :=
  ⟨b • (F.isIdentification_translate c).jetEquiv rfl rfl J, (map_smul _ _ _).trans
    (congrArg (b • ·) ((F.isIdentification_translate c).jetValue_jetEquiv rfl rfl J))⟩

/-- **Inner products** with a smooth section with compact support do not depend on the weight. -/
theorem exists_inner_path {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w) (hc : HasCompactSupport w) :
    ∃ η : ℝ → Completion (SmoothSection F), Continuous η ∧ HasCompactSupport η ∧
      ∀ a, ∃ l : Lp V 2 T.cylinder.volume →L[ℝ] ℝ, ∀ f,
        l f = ∫ x, ⟪Real.exp (-(a * x.1)) • w x, f x⟫ ∂T.cylinder.volume ∧
          ∀ p : ℝ → Completion (SmoothSection F),
            F.sliceEquiv f =ᵐ[volume] (fun t => Real.exp (a * t) • p t) →
              l f = ∫ t, ⟪η t, p t⟫ := by
  refine ⟨fun t => hw.path t, (Completion.continuous_coe _).comp hw.continuous_path,
    (hw.hasCompactSupport_path hc).mono fun t ht h0 =>
      ht ((congrArg _ h0).trans Completion.coe_zero),
    fun a => ?_⟩
  have hθ : ContDiff ℝ ∞ fun t => Real.exp (-(a * t)) := by fun_prop
  have h0 : F.cylinder.IsSmooth fun x => Real.exp (-(a * x.1)) • w x :=
    hw.smul (hθ.contMDiff.comp contMDiff_fst)
  have h1 := hw.memLp 2 hc
  have h2 := h0.memLp 2 (hc.mono fun x hx h => hx ((congrArg _ h).trans (smul_zero _)))
  have h3 : h2.toLp _ =ᵐ[T.cylinder.volume] fun x => Real.exp (-(a * x.1)) • (h1.toLp w) x := by
    filter_upwards [h2.coeFn_toLp, h1.coeFn_toLp] with x h3 h4
    rw [h3, h4]
  refine ⟨innerSL ℝ (h2.toLp _), fun f => ⟨?_, fun p hp => ?_⟩⟩
  · rw [innerSL_apply_apply, L2.inner_def]
    exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => congrArg (⟪·, f x⟫) hx)
  · rw [innerSL_apply_apply, ← F.sliceEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp, coeFn_sliceEquiv_smul (F := F) (φ := fun t => Real.exp (-(a * t)))
      (by fun_prop) h3, hw.coeFn_sliceEquiv h1.coeFn_toLp] with t h5 h6 h7
    rw [h5, h6, h7, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, one_mul]

/-- **Smooth sections with compact support** have paths with compact support. -/
theorem exists_path_eq_zero {w : ℝ × N → V} (hw : F.cylinder.IsSmooth w) (hc : HasCompactSupport w)
    (hf : f =ᵐ[T.cylinder.volume] fun x => Real.exp (a * x.1) • w x)
    (hp : F.sliceEquiv f =ᵐ[volume] fun t => Real.exp (a * t) • p t) :
    ∃ R, ∀ᵐ t, R < |t| → p t = 0 := by
  obtain ⟨R, hR⟩ := (hw.hasCompactSupport_path hc).isCompact.isBounded.exists_norm_le
  have h1 := hw.memLp 2 hc
  have h2 : f =ᵐ[T.cylinder.volume] fun x => Real.exp (a * x.1) • (h1.toLp w) x := by
    filter_upwards [hf, h1.coeFn_toLp] with x h2 h3
    rw [h2, h3]
  refine ⟨R, ?_⟩
  filter_upwards [hp, coeFn_sliceEquiv_smul (F := F) (φ := fun t => Real.exp (a * t))
    (by fun_prop) h2, hw.coeFn_sliceEquiv h1.coeFn_toLp] with t h3 h4 h5 ht
  rw [h3, h5, image_eq_zero_of_notMem_tsupport fun h => ht.not_ge (hR t h), Completion.coe_zero,
    smul_zero] at h4
  exact (smul_eq_zero_iff_right (Real.exp_pos _).ne').1 h4

end Weight

end FurtherProofs.Orbifold.MetricBundle

/-
The energy of a strip between exact boundary conditions is the difference of the actions.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.SmallDiscs
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Energy and action

Let the one-form `θ` of a normed space vanish on the velocities of the left edge of a strip `u`,
and let `θ - dg` do so for the right edge.  By the theorem of Stokes the integral of `dθ` over the
part of the strip between two times is the difference of the actions `g (u (1, t)) - ∫ θ` of the
arcs at these times.  At an end where the arcs tend to a point `q` the action tends to `g q`.  So
the Dirichlet integral of a tamed strip from `p` to `q` is at most a multiple of `g q - g p`.

## Main definitions

* `SeidelSmith.action θ g u t`: the action of the arc at the time `t`.

## Main results

* `SeidelSmith.integral_curl_eq`: the action identity on a box.
* `SeidelSmith.IsTamedStrip.monotone_action`: the action of a tamed strip increases.
* `SeidelSmith.IsTamedStrip.dirichletIntegral_le_of_action`: the bound by the values of the action.
* `SeidelSmith.tendsto_action`: the action at the ends.
* `SeidelSmith.IsTamedStrip.dirichletIntegral_le_of_ends`: the bound by the ends of the strip.
-/

open Set Filter MeasureTheory Metric FloerAnalysis
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {θ : W → W →L[ℝ] ℝ} {g : W → ℝ}
  {B C : ℝ} {u : ℝ × ℝ → W}

/-- The *action* at the time `t` of the strip `u`, for the one-form `θ` and the function `g`. -/
def action (θ : W → W →L[ℝ] ℝ) (g : W → ℝ) (u : ℝ × ℝ → W) (t : ℝ) : ℝ :=
  g (u (1, t)) - ∫ s in (0 : ℝ)..1, θ (u (s, t)) (stripDeriv u (1, 0) (s, t))

/-- **The action identity** on a box of the strip. -/
theorem integral_curl_eq (hθ : ContDiff ℝ 1 θ) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hg : Differentiable ℝ g) (h₀ : ∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0)
    (h₁ : ∀ t : ℝ, (θ (u (1, t)) - fderiv ℝ g (u (1, t))) (stripDeriv u (0, 1) (1, t)) = 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc a b,
        curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) =
      action θ g u b - action θ g u a := by
  set f : ℝ × ℝ → ℝ := fun z => θ (u z) (stripDeriv u (0, 1) z) with hf
  set k : ℝ × ℝ → ℝ := fun z => -θ (u z) (stripDeriv u (1, 0) z) with hk
  set h : ℝ × ℝ → ℝ := fun z =>
    curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) with hh
  have hθu : ContinuousOn (fun z => θ (u z)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hθ.continuous.comp_continuousOn hu.continuousOn
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hθu.clm_apply (continuousOn_stripDeriv hu _)
  have hkc : ContinuousOn k (Icc (0 : ℝ) 1 ×ˢ univ) :=
    (hθu.clm_apply (continuousOn_stripDeriv hu _)).neg
  have hhc := continuousOn_curl hθ hu
  have key : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ k z ∧
        fderiv ℝ f z (1, 0) + fderiv ℝ k z (0, 1) = h z := fun z hz => by
    obtain ⟨hd, hc⟩ := curl_eq (hθ.differentiable one_ne_zero) hu hz
    refine ⟨hd _, (hd _).neg, ?_⟩
    rw [hh, hk, fderiv_fun_neg]
    exact hc.symm
  have hsub : Icc ((0 : ℝ), a) ((1 : ℝ), b) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    fun z hz => ⟨⟨hz.1.1, hz.2.1⟩, mem_univ _⟩
  have hbox : Icc ((0 : ℝ), a) ((1 : ℝ), b) = Icc (0 : ℝ) 1 ×ˢ Icc a b :=
    (Icc_prod_Icc 0 1 a b).symm
  have hae : (Ioo (0 : ℝ) 1 ×ˢ Ioo a b : Set (ℝ × ℝ)) =ᵐ[volume]
      Icc ((0 : ℝ), a) ((1 : ℝ), b) := by
    rw [hbox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hopen : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hhint : IntegrableOn h (Icc ((0 : ℝ), a) ((1 : ℝ), b)) :=
    (hhc.mono hsub).integrableOn_compact isCompact_Icc
  have hint : IntegrableOn (fun z => fderiv ℝ f z (1, 0) + fderiv ℝ k z (0, 1))
      (Icc ((0 : ℝ), a) ((1 : ℝ), b)) :=
    ((hhint.congr_set_ae hae).congr_fun (fun z hz => ((key z ⟨hz.1, mem_univ _⟩).2.2).symm)
      hopen).congr_set_ae hae.symm
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f k
    (fderiv ℝ f) (fderiv ℝ k) (0, a) (1, b) ⟨zero_le_one, hab⟩ ∅ countable_empty
    (hfc.mono hsub) (hkc.mono hsub)
    (fun z hz => (key z ⟨hz.1.1, mem_univ _⟩).1.hasFDerivAt)
    (fun z hz => (key z ⟨hz.1.1, mem_univ _⟩).2.1.hasFDerivAt) hint
  have hl : (∫ z in Icc ((0 : ℝ), a) ((1 : ℝ), b),
      fderiv ℝ f z (1, 0) + fderiv ℝ k z (0, 1)) = ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc a b, h z := by
    rw [← hbox, ← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
    exact setIntegral_congr_fun hopen fun z hz => (key z ⟨hz.1, mem_univ _⟩).2.2
  -- the right edge
  have hcurve : ∀ t, HasDerivAt (fun t => g (u (1, t))) (f (1, t)) t := fun t => by
    have hmem : ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by simp
    have hd := (hu.differentiableOn (by norm_num) (1, t) hmem).hasFDerivWithinAt
    have hc : HasDerivWithinAt (fun t' : ℝ => ((1, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) univ t :=
      (hasDerivWithinAt_const t univ 1).prodMk (hasDerivWithinAt_id t univ)
    have hcomp := (hd.comp_hasDerivWithinAt t hc fun t' _ => by simp).hasDerivAt univ_mem
    have := (hg (u (1, t))).hasFDerivAt.comp_hasDerivAt t hcomp
    have h1 := h₁ t
    rw [sub_apply, sub_eq_zero] at h1
    rw [hf]
    simp only [h1]
    exact this
  have hedge : ∫ t in a..b, f (1, t) = g (u (1, b)) - g (u (1, a)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcurve t)
      (ContinuousOn.intervalIntegrable (hfc.comp (by fun_prop) fun t _ => by simp))
  rw [hl] at hdiv
  rw [hdiv, hedge, action, action]
  simp only [hf, hk, h₀, intervalIntegral.integral_zero, intervalIntegral.integral_neg]
  ring

/-- The pullback of the exterior derivative by a tamed strip is not negative. -/
theorem IsTamedStrip.curl_nonneg (h : IsTamedStrip θ B C u) (hC : 0 < C) (hθ : ContDiff ℝ 1 θ)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    0 ≤ curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) :=
  nonneg_of_mul_nonneg_right ((by positivity : (0 : ℝ) ≤ _).trans (h.sq_add_sq_le hθ hz)) hC

/-- The action of a tamed strip increases with the time. -/
theorem IsTamedStrip.monotone_action (h : IsTamedStrip θ B C u) (hC : 0 < C)
    (hθ : ContDiff ℝ 1 θ) (hg : Differentiable ℝ g)
    (h₀ : ∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0)
    (h₁ : ∀ t : ℝ, (θ (u (1, t)) - fderiv ℝ g (u (1, t))) (stripDeriv u (0, 1) (1, t)) = 0) :
    Monotone (action θ g u) := fun a b hab => by
  rw [← sub_nonneg, ← integral_curl_eq hθ h.contDiffOn hg h₀ h₁ hab]
  exact setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz =>
    h.curl_nonneg hC hθ ⟨hz.1, mem_univ _⟩

/-- The energy between two times is bounded by the difference of the actions. -/
theorem IsTamedStrip.lintegral_box_le (h : IsTamedStrip θ B C u)
    (hθ : ContDiff ℝ 1 θ) (hg : Differentiable ℝ g)
    (h₀ : ∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0)
    (h₁ : ∀ t : ℝ, (θ (u (1, t)) - fderiv ℝ g (u (1, t))) (stripDeriv u (0, 1) (1, t)) = 0)
    {a b : ℝ} (hab : a ≤ b) :
    dirichletIntegral u (Icc a b) ≤
      ENNReal.ofReal (2 * C * (action θ g u b - action θ g u a)) := by
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Icc a b) := measurableSet_Ioo.prod measurableSet_Icc
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    prod_mono Subset.rfl (subset_univ _)
  have hint : IntegrableOn (fun z => curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    ((continuousOn_curl hθ h.contDiffOn).mono hsub).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_curl_eq hθ h.contDiffOn hg h₀ h₁ hab, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
  · refine (setLIntegral_mono' hmeas fun z hz => ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl))
    have hz' : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz.1, mem_univ _⟩
    refine (sq_norm_le_of_plane _).trans ?_
    rw [mul_assoc, stripDeriv_eq hz', stripDeriv_eq hz']
    exact mul_le_mul_of_nonneg_left (h.tamed z hz') two_pos.le
  · refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
      (Eventually.of_forall fun z hz => ?_)
    have := h.sq_add_sq_le hθ (hsub hz)
    beta_reduce
    rw [Pi.zero_apply]
    linarith [sq_nonneg ‖stripDeriv u (1, 0) z‖, sq_nonneg ‖stripDeriv u (0, 1) z‖]

/-- **The energy is bounded by the oscillation of the action.** -/
theorem IsTamedStrip.dirichletIntegral_le_of_action (h : IsTamedStrip θ B C u) (hC : 0 ≤ C)
    (hθ : ContDiff ℝ 1 θ) (hg : Differentiable ℝ g)
    (h₀ : ∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0)
    (h₁ : ∀ t : ℝ, (θ (u (1, t)) - fderiv ℝ g (u (1, t))) (stripDeriv u (0, 1) (1, t)) = 0)
    {A : ℝ} (hA : ∀ a b, action θ g u b - action θ g u a ≤ A) :
    dirichletIntegral u univ ≤ ENNReal.ofReal (2 * C * A) := by
  have hU : (univ : Set ℝ) = ⋃ n : ℕ, Icc (-(n : ℝ)) n := by
    refine (eq_univ_of_forall fun t => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact mem_iUnion.2 ⟨n, abs_le.1 hn⟩
  have hmono : Monotone fun n : ℕ => Ioo (0 : ℝ) 1 ×ˢ Icc (-(n : ℝ)) n := fun i j hij =>
    prod_mono Subset.rfl (Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hij)) (Nat.cast_le.2 hij))
  rw [dirichletIntegral, hU, prod_iUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n => (h.lintegral_box_le hθ hg h₀ h₁
    (neg_le_self n.cast_nonneg)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (hA _ _) (by positivity)

/-- The action of arcs with bounded velocity that tend to the point `q` tends to `g q`. -/
theorem tendsto_action {l : Filter ℝ} {G : ℝ} {q : W} (hθ : Continuous θ) (hg : Continuous g)
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hG : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖stripDeriv u (1, 0) z‖ ≤ G)
    (hq : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, dist (u (s, t)) q < ε) :
    Tendsto (action θ g u) l (𝓝 (g q)) := by
  have hint : ∀ t, (∫ s in (0 : ℝ)..1, θ (u (s, t)) (stripDeriv u (1, 0) (s, t))) =
      (∫ s in (0 : ℝ)..1, (θ (u (s, t)) - θ q) (stripDeriv u (1, 0) (s, t))) +
        (θ q (u (1, t)) - θ q (u (0, t))) := fun t => by
    have hmaps : MapsTo (fun s : ℝ => (s, t)) (uIcc 0 1) (Icc (0 : ℝ) 1 ×ˢ univ) := fun s hs =>
      mk_mem_prod (uIcc_of_le (zero_le_one' ℝ) ▸ hs) (mem_univ _)
    have hc : Continuous fun s : ℝ => (s, t) := by fun_prop
    have hD := (continuousOn_stripDeriv hu (1, 0)).comp hc.continuousOn hmaps
    have hU := hu.continuousOn.comp hc.continuousOn hmaps
    have hcurve : ∀ s ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => θ q (u (s, t))) (θ q (stripDeriv u (1, 0) (s, t))) s := fun s hs => by
      have hz : (s, t) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
      rw [stripDeriv_eq hz]
      exact (θ q).hasFDerivAt.comp_hasDerivAt s
        (((hu.contDiffAt (Icc_prod_univ_mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
    have hF : ∫ s in (0 : ℝ)..1, θ q (stripDeriv u (1, 0) (s, t)) =
        θ q (u (1, t)) - θ q (u (0, t)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        ((θ q).continuous.comp_continuousOn (uIcc_of_le (zero_le_one' ℝ) ▸ hU)) hcurve
        ((θ q).continuous.comp_continuousOn hD).intervalIntegrable
    have hi : IntervalIntegrable (fun s => (θ (u (s, t)) - θ q) (stripDeriv u (1, 0) (s, t)))
        volume 0 1 :=
      (((hθ.comp_continuousOn hU).sub continuousOn_const).clm_apply hD).intervalIntegrable
    have hi' : IntervalIntegrable (fun s => θ q (stripDeriv u (1, 0) (s, t))) volume 0 1 :=
      ((θ q).continuous.comp_continuousOn hD).intervalIntegrable
    rw [← hF, ← intervalIntegral.integral_add hi hi']
    simp
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => u (s, t)) l (𝓝 q) := fun s hs =>
    Metric.tendsto_nhds.2 fun ε hε => (hq ε hε).mono fun t ht => ht s hs
  have h1 := hedge 1 ⟨zero_le_one, le_rfl⟩
  have h0 := hedge 0 ⟨le_rfl, zero_le_one⟩
  have hsmall : Tendsto (fun t => ∫ s in (0 : ℝ)..1,
      (θ (u (s, t)) - θ q) (stripDeriv u (1, 0) (s, t))) l (𝓝 0) := by
    have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG (0, 0) (by simp))
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδθ⟩ := Metric.continuousAt_iff.1 (hθ.continuousAt (x := q)) (ε / (G + 1))
      (by positivity)
    filter_upwards [hq δ hδ] with t ht
    rw [dist_zero_right]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (G + 1) * G)
      fun s hs => ?_).trans_lt ?_
    · have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le (zero_le_one' ℝ) ▸ hs)
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (hG _ ⟨hs', mem_univ _⟩)
        (norm_nonneg _) (by positivity))
      rw [← dist_eq_norm]
      exact (hδθ (ht s hs')).le
    · rw [sub_zero, abs_one, mul_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hlim := ((hg.tendsto q).comp h1).sub (hsmall.add
    ((((θ q).continuous.tendsto q).comp h1).sub (((θ q).continuous.tendsto q).comp h0)))
  rw [sub_self, add_zero, sub_zero] at hlim
  exact hlim.congr fun t => by rw [action, hint]; rfl

/-- **The energy of a strip is bounded by the difference of the actions of its ends.** -/
theorem IsTamedStrip.dirichletIntegral_le_of_ends (h : IsTamedStrip θ B C u) (hC : 0 < C)
    (hθ : ContDiff ℝ 1 θ) (hg : Differentiable ℝ g)
    (h₀ : ∀ t : ℝ, θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0)
    (h₁ : ∀ t : ℝ, (θ (u (1, t)) - fderiv ℝ g (u (1, t))) (stripDeriv u (0, 1) (1, t)) = 0)
    {G : ℝ} (hG : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖stripDeriv u (1, 0) z‖ ≤ G) {p q : W}
    (hp : ∀ ε > 0, ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, dist (u (s, t)) p < ε)
    (hq : ∀ ε > 0, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, dist (u (s, t)) q < ε) :
    dirichletIntegral u univ ≤ ENNReal.ofReal (2 * C * (g q - g p)) := by
  have hmono := h.monotone_action hC hθ hg h₀ h₁
  have hbot := tendsto_action hθ.continuous hg.continuous h.contDiffOn hG hp
  have htop := tendsto_action hθ.continuous hg.continuous h.contDiffOn hG hq
  exact h.dirichletIntegral_le_of_action hC.le hθ hg h₀ h₁ fun a b =>
    sub_le_sub (hmono.ge_of_tendsto htop b) (hmono.le_of_tendsto hbot a)

end SeidelSmith

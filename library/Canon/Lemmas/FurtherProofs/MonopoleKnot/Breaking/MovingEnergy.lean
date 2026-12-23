/-
The energy of monopole trajectories for perturbations that move in time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction

/-!
# The energy of trajectories for moving perturbations

A perturbation moves for a bounded time.  During this time the functional without the perturbation
decreases along trajectories, up to a constant.  Before and after it the perturbed functional
decreases, and it differs from the other one by a small multiple of the square of the speed.  So the
energy of a trajectory is bounded by the values of the functional at its ends.

## Main result

* `FurtherProofs.MonopoleKnot.IsTameFamily.exists_forall_integral_sq_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function whose integrals are bounded by the values of a function at the ends of the interval,
up to its own values there. -/
private theorem integral_le_of_forall_le {f c : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t)
    {A C R T c₀ c₁ : ℝ} (hA : 0 ≤ A)
    (h : ∀ a ≤ -T, ∀ b ≥ T, ∫ t in a..b, f t ≤ A * (c a - c b) + f a + f b + C)
    (h₀ : ∀ᶠ t in atBot, f t ≤ R ∧ c t ≤ c₀) (h₁ : ∀ᶠ t in atTop, f t ≤ R ∧ c₁ ≤ c t) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, f t ≤ A * (c₀ - c₁) + 2 + C := by
  obtain ⟨a₀, ha₀⟩ := eventually_atBot.1 (h₀.and (eventually_le_atBot (-T)))
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (h₁.and (eventually_ge_atTop T))
  have hmono {a b a' b' : ℝ} (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b') :
      ∫ t in a..b, f t ≤ ∫ t in a'..b', f t :=
    intervalIntegral.integral_mono_interval ha hab hb (.of_forall hf0) (hf.intervalIntegrable _ _)
  have key {a b : ℝ} (ha : a ≤ a₀) (hb : b₀ ≤ b) :
      ∫ t in a..b, f t ≤ A * (c₀ - c₁) + f a + f b + C := by
    have h1 := ha₀ a ha
    have h2 := hb₀ b hb
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub h1.1.2 h2.1.2) hA
    linarith [h a h1.2 b h2.2]
  -- all integrals are bounded
  set M := A * (c₀ - c₁) + R + R + C
  have hM {a b : ℝ} (hab : a ≤ b) : ∫ t in a..b, f t ≤ M := by
    refine (hmono (min_le_left a a₀) hab (le_max_left b b₀)).trans
      ((key (min_le_right a a₀) (le_max_right b b₀)).trans ?_)
    have h1 := (ha₀ _ (min_le_right a a₀)).1.1
    have h2 := (hb₀ _ (le_max_right b b₀)).1.1
    linarith
  have hs {a b : ℝ} (hab : b - a = |M| + 1) : ∃ t ∈ Icc a b, f t ≤ 1 := by
    have h0 := abs_nonneg M
    obtain ⟨t, ht, h1⟩ := exists_mul_le_integral hf (show a ≤ b by linarith)
    refine ⟨t, ht, le_of_mul_le_mul_right ?_ (show 0 < b - a by linarith)⟩
    linarith [hM (show a ≤ b by linarith), le_abs_self M]
  obtain ⟨s, hs1, hs2⟩ := hs (sub_sub_cancel (min a a₀) (|M| + 1))
  obtain ⟨t, ht1, ht2⟩ := hs (add_sub_cancel_left (max b b₀) (|M| + 1))
  refine (hmono (hs1.2.trans (min_le_left _ _)) hab ((le_max_left _ _).trans ht1.1)).trans
    ((key (hs1.2.trans (min_le_right _ _)) ((le_max_right _ _).trans ht1.1)).trans ?_)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

include he in
/-- The energy of a piece of a path along which a function decreases. -/
private theorem integral_sq_le_of_isGradientOf {f : MonopoleFloer.Field Y → ℝ}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hf : IsGradientOf e f q)
    (hq : IsSmoothMap q) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {C s t : ℝ}
    (hst : s ≤ t) (h : ∀ τ ∈ Ioo s t, fieldNorm e 0 (timeDeriv 1 z τ) ^ 2 ≤
      -(16 * fieldInner e (q (z τ)) (timeDeriv 1 z τ)) + C) :
    ∫ τ in s..t, fieldNorm e 0 (timeDeriv 1 z τ) ^ 2 ≤
      16 * (f (z s) - f (z t)) + C * (t - s) := by
  have hd (τ : ℝ) : HasDerivAt (fun τ => -(16 * f (z τ)) + C * τ)
      (-(16 * fieldInner e (q (z τ)) (timeDeriv 1 z τ)) + C) τ :=
    (((hf.hasDerivAt_comp he hq hz τ).const_mul 16).neg.add
      ((hasDerivAt_id τ).const_mul C)).congr_deriv (by simp)
  refine (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => (hd τ).hasDerivWithinAt)
    (continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1)
      0).continuousOn.integrableOn_Icc h).trans_eq ?_
  ring

variable [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The function of a tame perturbation is small compared with the speed of trajectories. -/
private theorem exists_abs_sub_apply_zero_le_gradient (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (f : MonopoleFloer.Field Y → ℝ),
      IsTame he u q → (∀ x, IsSmoothField x →
        fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) →
      (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x) →
      IsGradientOf e f q → ∀ x, IsSmoothField x →
        |f x - f 0| ≤ ε * fieldNorm e 0 (gradient he u q x) ^ 2 + C := by
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 B
  set δ := ε / (2 * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_abs_sub_apply_zero_le he hu0 hu B hδ0
  set η := δ / (C + 1) with hη
  have hη0 : 0 < η := by positivity
  set V := (frameVolume e).real univ
  refine ⟨C * (1 + V / (4 * η)) + ε, fun q f hq hB hf hfq x hx => ?_⟩
  have h1 := hC f q hf hfq (fun x hx => isSmoothField_apply hq.smooth hx) hB x hx
  have h2 := hK x (q x) hx (isSmoothField_apply hq.smooth hx) (hB x hx)
  have h3 := mul_le_mul_of_nonneg_left (integral_norm_sq_le he hdir hx hη0) hC0
  have h4 : ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e ≤ sliceEnergy he u x :=
    integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      (integrable_sliceDensity he hdir hx) (ae_of_all _ fun y =>
        le_add_of_nonneg_left (by positivity))
  have h0 : 0 ≤ sliceEnergy he u x := integral_nonneg (sliceDensity_nonneg he u x)
  change sliceEnergy he u x ≤ K * (1 + fieldNorm e 0 (gradient he u q x) ^ 2) at h2
  have h5 : C * η ≤ δ := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have h6 : 2 * δ * K ≤ ε := by
    rw [hδ, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h7 := mul_le_mul_of_nonneg_right h5 h0
  have h8 := mul_le_mul_of_nonneg_left h4 hδ0.le
  have h9 := mul_le_mul_of_nonneg_left h2 hδ0.le
  have h10 := mul_le_mul_of_nonneg_right h6
    (show 0 ≤ 1 + fieldNorm e 0 (gradient he u q x) ^ 2 by positivity)
  linarith

variable [ConnectedSpace Y]

/-- The speed and the functional at an end of a trajectory. -/
private theorem exists_eventually_le {B : ℝ} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q) (hB : ∀ x, IsSmoothField x →
      fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {l : Filter ℝ}
    (hzq : ∀ᶠ t in l, timeDeriv 1 z t = -gradient he u q (z t)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hzx : TendsToField e l z x) :
    ∃ R, ∀ᶠ t in l, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ R ∧
      |chernSimonsDirac he u (z t) - chernSimonsDirac he u x| ≤ 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_fieldInner he hu hu0 B
  obtain ⟨L, hL0, hL⟩ := exists_abs_chernSimonsDirac_sub_le he u hu hu0
  obtain ⟨ε, hε, A, hA, h1⟩ := exists_fieldNorm_gradient_near (he := he) hu hu0 hq le_rfl hx
  have hs := isSmoothField_slice hz
  have hlim := (tendsToField_iff he hs hx).1 hzx
  have hg {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : IsSmoothField (gradient he u q x) :=
    isSmoothField_apply (isSmoothMap_gradient (SeibergWitten.contMDiff_direction he u hu hu0)
      hq.smooth) hx
  set M := A + fieldNorm e 0 (gradient he u q x)
  set G := fieldNorm e 0 (gradient he u (fun _ => 0) x)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hM : 0 ≤ M := add_nonneg hA (Real.sqrt_nonneg _)
  have h2 := (hlim 0).const_mul (L * (1 + G + C * (1 + M)))
  rw [mul_zero] at h2
  refine ⟨M ^ 2, ?_⟩
  filter_upwards [hzq, (hlim 2).eventually_le_const hε, (hlim 3).eventually_le_const one_pos,
    h2.eventually_le_const one_pos] with t ht h3 h4 h5
  have h6 : fieldNorm e 0 (gradient he u q (z t)) ≤ M := by
    have h7 := fieldNorm_add_le he 0 (x := gradient he u q (z t) - gradient he u q x)
      ⟨(hg (hs t)).1.sub (hg hx).1, (hg (hs t)).2.sub (hg hx).2⟩ (hg hx)
    rw [sub_add_cancel] at h7
    refine h7.trans (add_le_add_left ((fieldNorm_mono (Nat.zero_le 2) _).trans
      ((h1 _ (hs t) h3).trans (mul_le_of_le_one_right hA h4))) _)
  constructor
  · rw [ht]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_eq_of_le ?_ h6) 2
    simp [fieldNorm, derivNormSq]
  · refine (hL _ _ hx (hs t)).trans (le_trans ?_ h5)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
      ((hC _ _ (hs t) (isSmoothField_apply hq.smooth (hs t)) (hB _ (hs t))).2.trans ?_) _) hL0)
        (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right h6 1) hC0

/-- **The energy of trajectories for moving perturbations** is bounded by the values of the
functional at the ends. -/
theorem IsTameFamily.exists_forall_integral_sq_le {p : ℕ → ℝ → MonopoleFloer.Field Y →
      MonopoleFloer.Field Y} (hp : IsTameFamily he u ⊤ p) {S : ℝ}
    (hpS : ∀ n, ∀ σ ∈ ({-1, 1} : Set ℝ), ∃ q, IsTame he u q ∧ ∀ t, S ≤ σ * t → p n t = q) (K : ℝ) :
    ∃ E, ∀ n x y z, IsFlowOn he u (p n) univ z → IsSmoothField x → IsSmoothField y →
      TendsToField e atBot z x → TendsToField e atTop z y →
      chernSimonsDirac he u x - chernSimonsDirac he u y ≤ K → ∀ a b, a ≤ b →
        ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E := by
  obtain ⟨B, hB⟩ := hp.linear_bound
  obtain ⟨C, hC0, hC⟩ := exists_sq_le_fieldInner he hu hu0 B
  obtain ⟨L, hL⟩ := exists_abs_sub_apply_zero_le_gradient (he := he) hu hu0 B
    (show (0 : ℝ) < 1 / 64 by norm_num)
  set T := max S 0
  refine ⟨32 * (K + 2) + 2 + (128 * L + 2 * C * (2 * T + 2)),
    fun n x y z hz hx hy hzx hzy hK a b hab => ?_⟩
  obtain ⟨q₀, hq₀, h0⟩ := hpS n (-1) (.inl rfl)
  obtain ⟨q₁, hq₁, h1⟩ := hpS n 1 (.inr rfl)
  have hB' {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (t : ℝ) (h : p n t = q) :
      ∀ x, IsSmoothField x →
        fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) := h ▸ hB n t
  have hB₀ := hB' (-S) (h0 _ (by linarith))
  have hB₁ := hB' S (h1 _ (by linarith))
  have hzq₀ (t : ℝ) (ht : t ≤ -T) : timeDeriv 1 z t = -gradient he u q₀ (z t) := by
    rw [hz.2 t trivial, h0 t (by linarith [le_max_left S 0])]
  have hzq₁ (t : ℝ) (ht : T ≤ t) : timeDeriv 1 z t = -gradient he u q₁ (z t) := by
    rw [hz.2 t trivial, h1 t (by linarith [le_max_left S 0])]
  have hs := isSmoothField_slice hz.1
  have hv := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1)
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  set f := fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2
  have hf : Continuous f :=
    continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv hz.1 1) 0
  obtain ⟨R₀, hR₀⟩ := exists_eventually_le hu hu0 hq₀ hB₀ hz.1
    ((eventually_le_atBot (-T)).mono hzq₀) hx hzx
  obtain ⟨R₁, hR₁⟩ := exists_eventually_le hu hu0 hq₁ hB₁ hz.1
    ((eventually_ge_atTop T).mono hzq₁) hy hzy
  refine (integral_le_of_forall_le hf (fun t => sq_nonneg _) (T := T + 1) (R := max R₀ R₁)
    (c := fun t => chernSimonsDirac he u (z t)) (c₀ := chernSimonsDirac he u x + 1)
    (c₁ := chernSimonsDirac he u y - 1) (show (0 : ℝ) ≤ 32 by norm_num) ?_
    (hR₀.mono fun t ht => ⟨ht.1.trans (le_max_left _ _), by linarith [(abs_le.1 ht.2).2]⟩)
    (hR₁.mono fun t ht => ⟨ht.1.trans (le_max_right _ _), by linarith [(abs_le.1 ht.2).1]⟩)
    hab).trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith)
      (by norm_num)) _) _)
  -- the three pieces of the trajectory
  intro a ha b hb
  have hT : 0 ≤ T := le_max_right _ _
  obtain ⟨s, hs0, hs1⟩ := exists_mul_le_integral hf (show -(T + 1) ≤ -T by linarith)
  obtain ⟨t, ht0, ht1⟩ := exists_mul_le_integral hf (show T ≤ T + 1 by linarith)
  have hfv {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {τ : ℝ}
      (h : timeDeriv 1 z τ = -gradient he u q (z τ)) :
      f τ = fieldNorm e 0 (gradient he u q (z τ)) ^ 2 := by
    simp [f, h, fieldNorm, derivNormSq]
  have key {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame he u q)
      (hB : ∀ x, IsSmoothField x →
        fieldNorm e 0 (q x) ≤ B * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1)) {a b : ℝ} (hab : a ≤ b)
      (h : ∀ τ ∈ Icc a b, timeDeriv 1 z τ = -gradient he u q (z τ)) :
      ∫ τ in a..b, f τ ≤ 16 * (chernSimonsDirac he u (z a) - chernSimonsDirac he u (z b)) +
        1 / 4 * (f a + f b) + 32 * L := by
    obtain ⟨g, hg, hgq⟩ := hq.exists_gradient
    have h2 := integral_sq_le_of_isGradientOf (he := he) (C := 0)
      (IsGradientOf.chernSimonsDirac_add hu hu0 hgq hq.smooth) (isSmoothMap_gradient hdir hq.smooth)
      hz.1 hab fun τ hτ => by
        have h3 := fieldNorm_zero_sq_le_fieldInner he
          (isSmoothField_apply (isSmoothMap_gradient hdir hq.smooth) (hs τ))
        have h4 := fieldInner_self_nonneg (gradient he u q (z τ)) e
        have h5 := h τ (Ioo_subset_Icc_self hτ)
        refine (hfv h5).trans_le ?_
        rw [h5, fieldInner_neg_right]
        linarith
    have h3 := hL q g hq hB hg hgq (z a) (hs a)
    have h4 := hL q g hq hB hg hgq (z b) (hs b)
    rw [← hfv (h a ⟨le_rfl, hab⟩)] at h3
    rw [← hfv (h b ⟨hab, le_rfl⟩)] at h4
    rw [abs_le] at h3 h4
    linarith
  have h2 := key hq₀ hB₀ (show a ≤ s by linarith [hs0.1]) fun τ hτ => hzq₀ τ (hτ.2.trans hs0.2)
  have h3 := key hq₁ hB₁ (show t ≤ b by linarith [ht0.2]) fun τ hτ => hzq₁ τ (ht0.1.trans hτ.1)
  have h4 := integral_sq_le_of_isGradientOf (he := he) (C := C)
    (isGradientOf_chernSimonsDirac he u hu hu0) (isSmoothMap_gradient hdir fun _ _ _ =>
      ⟨contMDiff_const, contMDiff_const⟩) hz.1 (show s ≤ t by linarith [hs0.2, ht0.1])
    fun τ _ => by
      have h5 : fieldNorm e 0 (gradient he u (p n τ) (z τ)) ^ 2 ≤
          16 * fieldInner e (gradient he u (fun _ => 0) (z τ)) (gradient he u (p n τ) (z τ)) + C :=
        (hC _ _ (hs τ) (isSmoothField_slice (hp.smooth n z hz.1) τ) (hB n τ _ (hs τ))).1
      have h6 := hz.2 τ trivial
      refine (hfv h6).trans_le ?_
      rw [h6, fieldInner_neg_right]
      linarith
  have hmono {a' b' : ℝ} (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
      ∫ t in a'..b', f t ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun _ => sq_nonneg _)
      (hf.intervalIntegrable _ _)
  have h5 := hmono ha (show -(T + 1) ≤ -T by linarith) (by linarith)
  have h6 := hmono (by linarith) (show T ≤ T + 1 by linarith) hb
  have h7 := mul_le_mul_of_nonneg_left (show t - s ≤ 2 * T + 2 by linarith [hs0.1, ht0.2]) hC0
  have h8 : ∫ τ in a..b, f τ =
      (∫ τ in a..s, f τ) + (∫ τ in s..t, f τ) + ∫ τ in t..b, f τ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have h9 : 0 ≤ f a := sq_nonneg _
  have h10 : 0 ≤ f b := sq_nonneg _
  linarith

end FurtherProofs.MonopoleKnot

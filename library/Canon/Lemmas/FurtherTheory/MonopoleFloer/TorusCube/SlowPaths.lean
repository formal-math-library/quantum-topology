/-
Linear equations with scalar coefficients on paths that decay forward and grow slowly backward.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Scalar

/-!
# Scalar equations on slow paths

A path is slow if it decays exponentially as the time tends to plus infinity and grows less than
every exponential as it tends to minus infinity.  The equation `x' + c x = f` on such paths is
governed by the signs of the two limits of `c`.

## Main definitions

* `TorusCube.IsSlow`: the slow paths.
* `TorusCube.HasRatesAt`: a positive solution of `h' + c h = 0` and the limits of `c`.

## Main results

* `TorusCube.HasRatesAt.exists_isSlow`: solutions, if `c` does not fall from positive to negative.
* `TorusCube.HasRatesAt.eq_zero`: uniqueness, if `c` does not grow from negative to positive.
* `TorusCube.HasRatesAt.exists_isSlow_add`: solutions after one unknown is added.
-/

open scoped ContDiff Topology
open MonopoleFloer Set Filter MeasureTheory

noncomputable section

namespace FurtherTheory.TorusCube

section Growth

variable {y g : ℝ → ℝ} {A μ : ℝ} (hy : ∀ t, HasDerivAt y (g t) t)
  (hg : ∀ t, 0 ≤ t → |g t| ≤ A * Real.exp (μ * t))
include hy hg

/-- A path grows at most as its velocity does. -/
theorem exists_abs_le_of_growth (hμ : 0 < μ) : ∃ B, ∀ t, 0 ≤ t → |y t| ≤ B * Real.exp (μ * t) := by
  have hA : 0 ≤ A := by simpa using (abs_nonneg _).trans (hg 0 le_rfl)
  have hB (t : ℝ) : HasDerivAt (fun t => |y 0| + A / μ * Real.exp (μ * t))
      (A * Real.exp (μ * t)) t := by
    refine ((((hasDerivAt_id t).const_mul μ).exp.const_mul (A / μ)).const_add |y 0|).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  refine ⟨|y 0| + A / μ, fun t ht => ?_⟩
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
    (fun s _ => (hy s).continuousAt.continuousWithinAt) (fun s _ => (hy s).hasDerivWithinAt)
    (by simpa using div_nonneg hA hμ.le) hB (fun s hs => hg s hs.1) ⟨ht, le_rfl⟩
  refine h1.trans ?_
  rw [add_mul]
  gcongr
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hμ.le ht))

/-- A path whose velocity decays converges as fast. -/
theorem exists_tendsto_of_decay (hμ : μ < 0) (hgc : Continuous g) :
    ∃ L, Tendsto y atTop (𝓝 L) ∧ ∀ t, 0 ≤ t → |y t - L| ≤ A / -μ * Real.exp (μ * t) := by
  have hi (t : ℝ) (ht : 0 ≤ t) : IntegrableOn g (Ioi t) :=
    ((integrableOn_exp_mul_Ioi hμ t).const_mul A).mono' hgc.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hg s (ht.trans (mem_Ioi.1 hs).le))
  have hL := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun s _ => hy s) (hi 0 le_rfl)
  refine ⟨_, hL, fun t ht => ?_⟩
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hy s) (hi t ht) hL
  rw [abs_sub_comm, ← h1]
  refine (norm_integral_le_of_norm_le (f := g) ((integrableOn_exp_mul_Ioi hμ t).const_mul A)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      hg s (ht.trans (mem_Ioi.1 hs).le))).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi hμ]
  field_simp

end Growth

section Half

variable {x h f : ℝ → ℝ} {K C b δ : ℝ} (hh : ∀ t, 0 < h t)
  (hx : ∀ t, HasDerivAt (fun t => x t / h t) (f t / h t) t)
  (hK : ∀ t, 0 ≤ t → h t ≤ K * Real.exp (-b * t) ∧ Real.exp (-b * t) ≤ K * h t)
  (hf : ∀ t, 0 ≤ t → |f t| ≤ C * Real.exp (-δ * t))
include hh hK hf

/-- The size of the right side after division. -/
theorem abs_div_le_of_bounds (t : ℝ) (ht : 0 ≤ t) :
    |f t / h t| ≤ C * K * Real.exp ((b - δ) * t) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0 le_rfl)
  rw [abs_div, abs_of_pos (hh t), div_le_iff₀ (hh t)]
  calc |f t| ≤ C * Real.exp (-δ * t) := hf t ht
    _ = C * Real.exp ((b - δ) * t) * Real.exp (-b * t) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ C * Real.exp ((b - δ) * t) * (K * h t) := by
        gcongr
        exact (hK t ht).2
    _ = _ := by ring

omit hf in
/-- The size of a function after multiplication. -/
theorem abs_le_of_abs_div_le {B : ℝ} {z : ℝ → ℝ}
    (hz : ∀ t, 0 ≤ t → |z t / h t| ≤ B * Real.exp ((b - δ) * t)) (t : ℝ) (ht : 0 ≤ t) :
    |z t| ≤ B * K * Real.exp (-δ * t) := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hz 0 le_rfl)
  have h1 := hz t ht
  rw [abs_div, abs_of_pos (hh t), div_le_iff₀ (hh t)] at h1
  calc |z t| ≤ B * Real.exp ((b - δ) * t) * h t := h1
    _ ≤ B * Real.exp ((b - δ) * t) * (K * Real.exp (-b * t)) := by
        gcongr
        exact (hK t ht).1
    _ = B * K * (Real.exp ((b - δ) * t) * Real.exp (-b * t)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        ring_nf

include hx

/-- Where the positive solution decays faster than the right side, all solutions decay like it. -/
theorem exists_abs_le_of_lt (hb : δ < b) : ∃ B, ∀ t, 0 ≤ t → |x t| ≤ B * Real.exp (-δ * t) := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_growth hx (abs_div_le_of_bounds hh hK hf) (sub_pos.2 hb)
  exact ⟨_, abs_le_of_abs_div_le hh hK hB⟩

/-- Where it decays more slowly, one solution decays like the right side. -/
theorem exists_abs_sub_le_of_lt (hb : b < δ) (hfc : Continuous f) (hhc : Continuous h) :
    ∃ L, Tendsto (fun t => x t / h t) atTop (𝓝 L) ∧
      ∃ B, ∀ t, 0 ≤ t → |x t - L * h t| ≤ B * Real.exp (-δ * t) := by
  obtain ⟨L, hL, hB⟩ := exists_tendsto_of_decay hx (abs_div_le_of_bounds hh hK hf) (sub_neg.2 hb)
    (hfc.div hhc fun t => (hh t).ne')
  refine ⟨L, hL, _, abs_le_of_abs_div_le hh hK (B := C * K / -(b - δ)) fun t ht => ?_⟩
  rw [sub_div, mul_div_cancel_right₀ _ (hh t).ne']
  exact hB t ht

end Half

/-- The path `x` is smooth, decays exponentially forward and grows less than every exponential
backward. -/
structure IsSlow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ → V) : Prop where
  contDiff : ContDiff ℝ ∞ x
  forward : ∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → ‖x t‖ ≤ C * Real.exp (-δ * t)
  backward : ∀ η > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → ‖x (-t)‖ ≤ C * Real.exp (η * t)

section Slow

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {x y : ℝ → V}

/-- Smooth paths smaller than a multiple of a slow one are slow. -/
theorem IsSlow.of_le {z : ℝ → W} (hx : IsSlow x) (hz : ContDiff ℝ ∞ z) (K : ℝ)
    (h : ∀ t, ‖z t‖ ≤ K * ‖x t‖) : IsSlow z := by
  have h1 {C r t : ℝ} (hr : ‖x t‖ ≤ C * r) : ‖z t‖ ≤ |K| * C * r := by
    calc ‖z t‖ ≤ |K| * ‖x t‖ := (h t).trans (by gcongr; exact le_abs_self K)
      _ ≤ |K| * (C * r) := by gcongr
      _ = _ := by ring
  refine ⟨hz, ?_, fun η hη => ?_⟩
  · obtain ⟨δ, hδ, C, hC⟩ := hx.forward
    exact ⟨δ, hδ, _, fun t ht => h1 (hC t ht)⟩
  · obtain ⟨C, hC⟩ := hx.backward η hη
    exact ⟨_, fun t ht => h1 (hC t ht)⟩

/-- Sums of slow paths are slow. -/
theorem IsSlow.add (hx : IsSlow x) (hy : IsSlow y) : IsSlow fun t => x t + y t := by
  have h1 {C D r t : ℝ} (ha : ‖x t‖ ≤ C * r) (hb : ‖y t‖ ≤ D * r) : ‖x t + y t‖ ≤ (C + D) * r :=
    (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have h2 {C δ ε a t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (h : a ≤ C * Real.exp (-δ * t))
      (hε : ε ≤ δ) : a ≤ C * Real.exp (-ε * t) := h.trans (by gcongr)
  refine ⟨hx.contDiff.add hy.contDiff, ?_, fun η hη => ?_⟩
  · obtain ⟨δ, hδ, C, hC⟩ := hx.forward
    obtain ⟨ε, hε, D, hD⟩ := hy.forward
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 le_rfl)
    have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0 le_rfl)
    exact ⟨min δ ε, lt_min hδ hε, _, fun t ht => h1 (h2 hC0 ht (hC t ht) (min_le_left _ _))
      (h2 hD0 ht (hD t ht) (min_le_right _ _))⟩
  · obtain ⟨C, hC⟩ := hx.backward η hη
    obtain ⟨D, hD⟩ := hy.backward η hη
    exact ⟨_, fun t ht => h1 (hC t ht) (hD t ht)⟩

/-- Differences of slow paths are slow. -/
theorem IsSlow.sub (hx : IsSlow x) (hy : IsSlow y) : IsSlow fun t => x t - y t := by
  have h := hx.add (hy.of_le hy.contDiff.neg 1 fun t => by simp)
  simpa only [← sub_eq_add_neg] using h

/-- Bounded multiples of slow paths are slow. -/
theorem IsSlow.smul {c : ℝ → ℝ} (hx : IsSlow x) (hc : ContDiff ℝ ∞ c) {K : ℝ}
    (hK : ∀ t, |c t| ≤ K) : IsSlow fun t => c t • x t :=
  hx.of_le (hc.smul hx.contDiff) K fun t => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _)

/-- Pairs of slow paths are slow. -/
theorem IsSlow.prodMk {z : ℝ → W} (hx : IsSlow x) (hz : IsSlow z) : IsSlow fun t => (x t, z t) := by
  have h1 : IsSlow fun t => (x t, (0 : W)) :=
    hx.of_le (hx.contDiff.prodMk contDiff_const) 1 fun t => by simp
  have h2 : IsSlow fun t => ((0 : V), z t) :=
    hz.of_le (contDiff_const.prodMk hz.contDiff) 1 fun t => by simp
  simpa using h1.add h2

/-- Slow components make a slow path. -/
theorem isSlow_pi {X : Fin 3 → ℝ → ℝ} (hX : ∀ k, IsSlow (X k)) : IsSlow fun t k => X k t := by
  have h (k : Fin 3) : IsSlow fun t => (X k t) • (Pi.single k 1 : Fin 3 → ℝ) :=
    (hX k).of_le ((hX k).contDiff.smul contDiff_const) ‖(Pi.single k 1 : Fin 3 → ℝ)‖ fun t => by
      rw [norm_smul, mul_comm]
  have h' := ((h 0).add (h 1)).add (h 2)
  refine h'.of_le (contDiff_pi.2 fun k => (hX k).contDiff) 1 fun t => ?_
  refine (congrArg norm (funext fun k => ?_)).trans_le (one_mul _).ge
  fin_cases k <;> simp

end Slow

/-- A smooth function of compact support is slow. -/
theorem isSlow_of_hasCompactSupport {χ : ℝ → ℝ} (h : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    IsSlow χ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := h.continuous.bounded_above_of_compact_support hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨h, ⟨1, one_pos, C * Real.exp R, fun t ht => ?_⟩, fun η hη => ⟨C, fun t ht => ?_⟩⟩
  · by_cases h1 : t ∈ tsupport χ
    · rw [mul_assoc, ← Real.exp_add]
      refine (hC t).trans (le_mul_of_one_le_right hC0 (Real.one_le_exp ?_))
      have h2 := mem_closedBall_zero_iff.1 (hR h1)
      rw [Real.norm_of_nonneg ht] at h2
      linarith
    · rw [image_eq_zero_of_notMem_tsupport h1, norm_zero]
      positivity
  · exact (hC (-t)).trans (le_mul_of_one_le_right hC0 (Real.one_le_exp (by positivity)))

/-- There is a non-negative smooth function of compact support that does not vanish. -/
theorem exists_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0 := by
  obtain ⟨χ, -, hc, hχ, h0, h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (univ_mem (f := 𝓝 (0 : ℝ)))
  exact ⟨χ, hχ, hc, fun t => (h0 (mem_range_self t)).1, fun h => by simp [h] at h1⟩

/-- The positive function `h` solves `h' + c h = 0`, and it is comparable with the exponentials of
`-a t` early and of `-b t` late. -/
structure HasRatesAt (c h : ℝ → ℝ) (a b : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  pos (t : ℝ) : 0 < h t
  hasDerivAt (t : ℝ) : HasDerivAt h (-(c t * h t)) t
  late : ∃ K, ∀ t, 0 ≤ t → h t ≤ K * Real.exp (-b * t) ∧ Real.exp (-b * t) ≤ K * h t
  early : ∃ K, ∀ t, 0 ≤ t → h (-t) ≤ K * Real.exp (a * t) ∧ Real.exp (a * t) ≤ K * h (-t)

namespace HasRatesAt

variable {c h f x : ℝ → ℝ} {a b : ℝ} (hr : HasRatesAt c h a b)
include hr

/-- The quotient of a solution by the positive one. -/
theorem hasDerivAt_div (hx : ∀ t, HasDerivAt x (f t - c t * x t) t) (t : ℝ) :
    HasDerivAt (fun t => x t / h t) (f t / h t) t := by
  refine ((hx t).div (hr.hasDerivAt t) (hr.pos t).ne').congr_deriv ?_
  field_simp [(hr.pos t).ne']
  ring

variable (hf : IsSlow f) (hx : ∀ t, HasDerivAt x (f t - c t * x t) t)
include hf hx

/-- All solutions decay forward if the late limit is positive. -/
theorem forward_of_pos (hb : 0 < b) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → |x t| ≤ C * Real.exp (-δ * t) := by
  obtain ⟨K, hK⟩ := hr.late
  obtain ⟨δ, hδ, C, hC⟩ := hf.forward
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 le_rfl)
  exact ⟨min δ (b / 2), lt_min hδ (half_pos hb), exists_abs_le_of_lt hr.pos
    (hr.hasDerivAt_div hx) hK (C := C) (fun t ht => (hC t ht).trans (by
      gcongr
      exact min_le_left _ _)) ((min_le_right _ _).trans_lt (half_lt_self hb))⟩

/-- One solution decays forward if the late limit is negative. -/
theorem forward_of_neg (hb : b < 0) : ∃ L, Tendsto (fun t => x t / h t) atTop (𝓝 L) ∧
    ∃ δ > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → |x t - L * h t| ≤ C * Real.exp (-δ * t) := by
  obtain ⟨K, hK⟩ := hr.late
  obtain ⟨δ, hδ, C, hC⟩ := hf.forward
  obtain ⟨L, hL, B, hB⟩ := exists_abs_sub_le_of_lt hr.pos (hr.hasDerivAt_div hx) hK hC
    (hb.trans hδ) hf.contDiff.continuous hr.contDiff.continuous
  exact ⟨L, hL, δ, hδ, B, hB⟩

omit hf in
/-- The quotient of a solution in reversed time. -/
theorem hasDerivAt_div_neg (t : ℝ) :
    HasDerivAt (fun t => x (-t) / h (-t)) (-f (-t) / h (-t)) t :=
  ((hr.hasDerivAt_div hx (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)

/-- All solutions grow slowly backward if the early limit is negative. -/
theorem backward_of_neg (ha : a < 0) :
    ∀ η > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → |x (-t)| ≤ C * Real.exp (η * t) := by
  intro η hη
  obtain ⟨K, hK⟩ := hr.early
  obtain ⟨C, hC⟩ := hf.backward η hη
  simpa using exists_abs_le_of_lt (x := fun t => x (-t)) (h := fun t => h (-t))
    (f := fun t => -f (-t)) (b := -a) (δ := -η) (fun t => hr.pos (-t)) (hr.hasDerivAt_div_neg hx)
    (by simpa using hK) (by simpa using hC) (by linarith)

/-- One solution grows slowly backward if the early limit is positive. -/
theorem backward_of_pos (ha : 0 < a) : ∃ L, Tendsto (fun t => x t / h t) atBot (𝓝 L) ∧
    ∀ η > 0, ∃ C : ℝ, ∀ t, 0 ≤ t → |x (-t) - L * h (-t)| ≤ C * Real.exp (η * t) := by
  obtain ⟨K, hK⟩ := hr.early
  have h1 (η : ℝ) (hη : 0 < η) (hη' : η < a) :
      ∃ L, Tendsto (fun t => x (-t) / h (-t)) atTop (𝓝 L) ∧
        ∃ B, ∀ t, 0 ≤ t → |x (-t) - L * h (-t)| ≤ B * Real.exp (η * t) := by
    obtain ⟨C, hC⟩ := hf.backward η hη
    simpa using exists_abs_sub_le_of_lt (x := fun t => x (-t)) (h := fun t => h (-t))
      (f := fun t => -f (-t)) (b := -a) (δ := -η) (fun t => hr.pos (-t)) (hr.hasDerivAt_div_neg hx)
      (by simpa using hK) (by simpa using hC) (by linarith)
      (hf.contDiff.continuous.comp continuous_neg).neg (hr.contDiff.continuous.comp continuous_neg)
  obtain ⟨L, hL, -⟩ := h1 (a / 2) (half_pos ha) (half_lt_self ha)
  refine ⟨L, by simpa [Function.comp_def] using hL.comp tendsto_neg_atBot_atTop, fun η hη => ?_⟩
  obtain ⟨L', hL', B, hB⟩ := h1 (min η (a / 2)) (lt_min hη (half_pos ha))
    ((min_le_right _ _).trans_lt (half_lt_self ha))
  obtain rfl := tendsto_nhds_unique hL hL'
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 0 le_rfl)
  exact ⟨B, fun t ht => (hB t ht).trans (by
    gcongr
    exact min_le_left _ _)⟩

omit hf hx

/-- A multiple of the positive solution changes no right side. -/
theorem hasDerivAt_sub_mul (hx : ∀ t, HasDerivAt x (f t - c t * x t) t) (L t : ℝ) :
    HasDerivAt (fun t => x t - L * h t) (f t - c t * (x t - L * h t)) t :=
  ((hx t).fun_sub ((hr.hasDerivAt t).const_mul L)).congr_deriv (by ring)

/-- The equation has smooth solutions. -/
theorem exists_contDiff (hf : ContDiff ℝ ∞ f) :
    ∃ x, ContDiff ℝ ∞ x ∧ ∀ t, HasDerivAt x (f t - c t * x t) t := by
  have hg : ContDiff ℝ ∞ fun t => f t / h t := hf.div hr.contDiff fun t => (hr.pos t).ne'
  have h1 (t : ℝ) : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s / h s) (f t / h t) t :=
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : ContDiff ℝ ∞ fun t => ∫ s in (0 : ℝ)..t, f s / h s :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, by
      rwa [funext fun t => (h1 t).deriv]⟩
  refine ⟨_, h2.mul hr.contDiff, fun t => ((h1 t).mul (hr.hasDerivAt t)).congr_deriv ?_⟩
  rw [div_mul_cancel₀ _ (hr.pos t).ne']
  ring

/-- **Solutions on slow paths**, if `c` does not fall from positive to negative. -/
theorem exists_isSlow (hf : IsSlow f) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < 0 ∨ 0 < b) :
    ∃ x, IsSlow x ∧ ∀ t, HasDerivAt x (f t - c t * x t) t := by
  obtain ⟨x, hxs, hx⟩ := hr.exists_contDiff hf.contDiff
  have hs (L : ℝ) : ContDiff ℝ ∞ fun t => x t - L * h t := hxs.sub (contDiff_const.mul hr.contDiff)
  rcases hb.lt_or_gt with hb | hb
  · obtain ⟨L, -, hL⟩ := hr.forward_of_neg hf hx hb
    have h1 := hr.hasDerivAt_sub_mul hx L
    exact ⟨_, ⟨hs L, hL, hr.backward_of_neg hf h1 (hab.resolve_right hb.not_gt)⟩, h1⟩
  rcases ha.lt_or_gt with ha | ha
  · exact ⟨x, ⟨hxs, hr.forward_of_pos hf hx hb, hr.backward_of_neg hf hx ha⟩, hx⟩
  · obtain ⟨L, -, hL⟩ := hr.backward_of_pos hf hx ha
    have h1 := hr.hasDerivAt_sub_mul hx L
    exact ⟨_, ⟨hs L, hr.forward_of_pos hf h1 hb, hL⟩, h1⟩

/-- A slow solution is asymptotically smaller than the positive one at an end where that one
grows. -/
theorem tendsto_div_zero (hx : IsSlow x) :
    (b < 0 → Tendsto (fun t => x t / h t) atTop (𝓝 0)) ∧
      (0 < a → Tendsto (fun t => x t / h t) atBot (𝓝 0)) := by
  have he {c : ℝ} (hc : c < 0) (C : ℝ) : Tendsto (fun t => C * Real.exp (c * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)).const_mul C
  refine ⟨fun hb => ?_, fun ha => ?_⟩
  · obtain ⟨K, hK⟩ := hr.late
    obtain ⟨δ, hδ, C, hC⟩ := hx.forward
    exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono (abs_div_le_of_bounds hr.pos hK hC))
      (he (by linarith) _)
  · obtain ⟨K, hK⟩ := hr.early
    obtain ⟨C, hC⟩ := hx.backward (a / 2) (half_pos ha)
    have h0 := abs_div_le_of_bounds (f := fun t => x (-t)) (h := fun t => h (-t)) (b := -a)
      (δ := -(a / 2)) (fun t => hr.pos (-t)) (by simpa using hK) (by simpa using hC)
    have h1 : Tendsto (fun t => x (-t) / h (-t)) atTop (𝓝 0) :=
      squeeze_zero_norm' ((eventually_ge_atTop 0).mono h0) (he (by linarith) _)
    simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop

/-- **Uniqueness on slow paths**, if `c` does not grow from negative to positive. -/
theorem eq_zero (hab : 0 < a ∨ b < 0) (hs : IsSlow x) (hx : ∀ t, HasDerivAt x (-(c t * x t)) t) :
    x = 0 := by
  have h1 (t : ℝ) : HasDerivAt (fun t => x t / h t) 0 t :=
    (hr.hasDerivAt_div (f := 0) (fun t => (hx t).congr_deriv (by simp)) t).congr_deriv (by simp)
  have h2 (t : ℝ) : x t / h t = x 0 / h 0 := is_const_of_deriv_eq_zero
    (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
  have h3 : x 0 / h 0 = 0 := by
    rcases hab with ha | hb
    · exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 t).symm)
        ((hr.tendsto_div_zero hs).2 ha)
    · exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 t).symm)
        ((hr.tendsto_div_zero hs).1 hb)
  exact funext fun t => (div_eq_zero_iff.1 ((h2 t).trans h3)).resolve_right (hr.pos t).ne'

/-- **One unknown**, if `c` falls from positive to negative: the right side has to be changed by a
multiple of a non-negative path. -/
theorem exists_isSlow_add {χ : ℝ → ℝ} (ha : 0 < a) (hb : b < 0) (hχ : IsSlow χ) (h0 : ∀ t, 0 ≤ χ t)
    (h1 : χ ≠ 0) (hf : IsSlow f) :
    ∃ k x, IsSlow x ∧ ∀ t, HasDerivAt x (f t - k * χ t - c t * x t) t := by
  obtain ⟨x, hxs, hx⟩ := hr.exists_contDiff hf.contDiff
  obtain ⟨z, hzs, hz⟩ := hr.exists_contDiff hχ.contDiff
  obtain ⟨L₁, hL₁, -⟩ := hr.forward_of_neg hf hx hb
  obtain ⟨L₀, hL₀, -⟩ := hr.backward_of_pos hf hx ha
  obtain ⟨M₁, hM₁, -⟩ := hr.forward_of_neg hχ hz hb
  obtain ⟨M₀, hM₀, -⟩ := hr.backward_of_pos hχ hz ha
  have hm : Monotone fun t => z t / h t := monotone_of_deriv_nonneg
    (fun t => (hr.hasDerivAt_div hz t).differentiableAt) fun t => by
      rw [(hr.hasDerivAt_div hz t).deriv]
      exact div_nonneg (h0 t) (hr.pos t).le
  have hM : M₁ - M₀ ≠ 0 := fun h5 => h1 (funext fun t => by
    have h2 : (fun t => z t / h t) = fun _ => M₀ := funext fun t =>
      le_antisymm ((hm.ge_of_tendsto hM₁ t).trans_eq (sub_eq_zero.1 h5)) (hm.le_of_tendsto hM₀ t)
    have h3 := hr.hasDerivAt_div hz t
    rw [h2] at h3
    exact (div_eq_zero_iff.1 (h3.unique (hasDerivAt_const t M₀))).resolve_right (hr.pos t).ne')
  set k := (L₁ - L₀) / (M₁ - M₀) with hk
  have hX (t : ℝ) : HasDerivAt (fun t => x t - k * z t) (f t - k * χ t - c t * (x t - k * z t)) t :=
    ((hx t).fun_sub ((hz t).const_mul k)).congr_deriv (by ring)
  have hF : IsSlow fun t => f t - k * χ t :=
    hf.sub (hχ.smul (c := fun _ => k) contDiff_const fun _ => le_rfl)
  obtain ⟨L, hL, h2⟩ := hr.forward_of_neg hF hX hb
  obtain ⟨L', hL', h3⟩ := hr.backward_of_pos hF hX ha
  have h4 : L = L₁ - k * M₁ :=
    tendsto_nhds_unique hL ((hL₁.sub (hM₁.const_mul k)).congr fun t => by ring)
  have h5 : L' = L₀ - k * M₀ :=
    tendsto_nhds_unique hL' ((hL₀.sub (hM₀.const_mul k)).congr fun t => by ring)
  obtain rfl : L = L' := by
    rw [h4, h5, hk]
    field_simp
    ring
  exact ⟨k, _, ⟨(hxs.sub (contDiff_const.mul hzs)).sub (contDiff_const.mul hr.contDiff), h2, h3⟩,
    hr.hasDerivAt_sub_mul hX L⟩

/-- The unknown and the path are determined by the right side. -/
theorem eq_zero_of_add {χ : ℝ → ℝ} {k : ℝ} (ha : 0 < a) (hb : b < 0) (h0 : ∀ t, 0 ≤ χ t)
    (h1 : χ ≠ 0) (hs : IsSlow x) (hx : ∀ t, HasDerivAt x (k * χ t - c t * x t) t) :
    k = 0 ∧ x = 0 := by
  have hd := hr.hasDerivAt_div hx
  have h2 : (fun t => x t / h t) = 0 := by
    obtain ⟨hL, hL'⟩ := hr.tendsto_div_zero hs
    rcases le_total 0 k with hk | hk
    · have hm : Monotone fun t => x t / h t := monotone_of_deriv_nonneg
        (fun t => (hd t).differentiableAt) fun t => by
          rw [(hd t).deriv]
          exact div_nonneg (mul_nonneg hk (h0 t)) (hr.pos t).le
      exact funext fun t => le_antisymm (hm.ge_of_tendsto (hL hb) t) (hm.le_of_tendsto (hL' ha) t)
    · have hm : Antitone fun t => x t / h t := antitone_of_deriv_nonpos
        (fun t => (hd t).differentiableAt) fun t => by
          rw [(hd t).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk (h0 t))
            (hr.pos t).le
      exact funext fun t => le_antisymm (hm.ge_of_tendsto (hL' ha) t) (hm.le_of_tendsto (hL hb) t)
  have h3 : x = 0 := funext fun t =>
    (div_eq_zero_iff.1 (congrFun h2 t)).resolve_right (hr.pos t).ne'
  subst h3
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h1
  have h4 := (hx t).unique (hasDerivAt_const t 0)
  exact ⟨(mul_eq_zero.1 (by simpa using h4)).resolve_right ht, rfl⟩

/-- **The kernel**, if `c` grows from negative to positive: the positive solution is slow. -/
theorem isSlow_self (ha : a < 0) (hb : 0 < b) : IsSlow h := by
  have h0 : IsSlow (0 : ℝ → ℝ) :=
    ⟨contDiff_const, ⟨1, one_pos, 0, by simp⟩, fun η _ => ⟨0, by simp⟩⟩
  have h1 (t : ℝ) : HasDerivAt h ((0 : ℝ → ℝ) t - c t * h t) t :=
    (hr.hasDerivAt t).congr_deriv (by simp)
  exact ⟨hr.contDiff, hr.forward_of_pos h0 h1 hb, hr.backward_of_neg h0 h1 ha⟩

end HasRatesAt

/-- The logarithm of `2 cosh 2t`, a primitive of `2 tanh 2t`. -/
theorem hasDerivAt_log_flowNorm (t : ℝ) :
    HasDerivAt (fun t => 2 * Real.log (flowNorm t)) (2 * crossForm t) t :=
  (((hasDerivAt_flowNorm t).log (flowNorm_pos t).ne').const_mul 2).congr_deriv (by
    rw [mul_div_cancel_right₀ _ (flowNorm_pos t).ne', crossForm])

/-- The logarithm of `2 cosh 2t` is close to `2 |t|`. -/
theorem abs_log_flowNorm_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |2 * Real.log (flowNorm t) - 2 * t| ≤ Real.log 2 := by
  have h1 : 2 * Real.log (flowNorm t) = Real.log (flowNorm t ^ 2) := by
    rw [Real.log_pow]
    norm_num
  have h2 : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (-t) ^ 2 ≤ Real.exp t ^ 2 := by
    gcongr
    linarith
  have h4 := Real.log_exp (2 * t)
  rw [h1, flowNorm_sq, abs_of_nonneg]
  · have h5 := Real.log_le_log (by positivity) (show Real.exp t ^ 2 + Real.exp (-t) ^ 2 ≤
      2 * Real.exp (2 * t) by linarith)
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne'] at h5
    linarith
  · have h5 := Real.log_le_log (Real.exp_pos _) (show Real.exp (2 * t) ≤
      Real.exp t ^ 2 + Real.exp (-t) ^ 2 by linarith [sq_nonneg (Real.exp (-t))])
    linarith

/-- **The coefficients of the flow**: constants plus multiples of `tanh 2t`. -/
theorem hasRatesAt_crossForm (α κ : ℝ) : HasRatesAt (fun t => α + 2 * κ * crossForm t)
    (fun t => Real.exp (-(α * t + κ * (2 * Real.log (flowNorm t))))) (α - 2 * κ) (α + 2 * κ) := by
  have hN (t : ℝ) : flowNorm (-t) = flowNorm t := by simp [flowNorm, add_comm]
  have hd (t : ℝ) : HasDerivAt (fun t => α * t + κ * (2 * Real.log (flowNorm t)))
      (α + 2 * κ * crossForm t) t :=
    (((hasDerivAt_id t).const_mul α).add ((hasDerivAt_log_flowNorm t).const_mul κ)).congr_deriv (by
      ring)
  have hb {t g b : ℝ} (h : |g - b| ≤ |κ| * Real.log 2) :
      Real.exp (-g) ≤ Real.exp (|κ| * Real.log 2) * Real.exp (-b) ∧
        Real.exp (-b) ≤ Real.exp (|κ| * Real.log 2) * Real.exp (-g) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    have := abs_le.1 h
    constructor <;> linarith
  refine ⟨?_, fun t => Real.exp_pos _, fun t => (hd t).fun_neg.exp.congr_deriv (by ring),
    ⟨Real.exp (|κ| * Real.log 2), fun t ht => ?_⟩, ⟨Real.exp (|κ| * Real.log 2), fun t ht => ?_⟩⟩
  · exact Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add (contDiff_const.mul
      (contDiff_const.mul (contDiff_flowNorm.log fun t => (flowNorm_pos t).ne')))).neg
  · rw [neg_mul]
    refine hb (t := t) ?_
    rw [show α * t + κ * (2 * Real.log (flowNorm t)) - (α + 2 * κ) * t =
      κ * (2 * Real.log (flowNorm t) - 2 * t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_flowNorm_sub_le ht) (abs_nonneg κ)
  · rw [show (α - 2 * κ) * t = -(-((α - 2 * κ) * t)) by ring]
    refine hb (t := t) ?_
    rw [hN, show α * -t + κ * (2 * Real.log (flowNorm t)) - -((α - 2 * κ) * t) =
      κ * (2 * Real.log (flowNorm t) - 2 * t) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_flowNorm_sub_le ht) (abs_nonneg κ)

end FurtherTheory.TorusCube

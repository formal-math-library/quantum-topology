/-
Phases along smooth curves of a cone have a limit at the tip.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FastCurve
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The limit of a phase at the tip of a cone

Let a function on a cone be, along every smooth curve that may run through the tip, a continuous
function up to a factor that is locally constant off the tip.  If the cone is connected off its tip,
then the function has a limit at the tip: a curve of infinitely many small loops sees that the
limits along two rays agree, and a curve through a sequence of points that tends to the tip, that
the limit is uniform.

## Main definitions

* `FurtherTheory.Faithful.Tip.SmoothCone`: connected cones without tip, locally connected by smooth
  curves.
* `FurtherTheory.Faithful.Tip.HasPhases`: the functions above.

## Main results

* `FurtherTheory.Faithful.Tip.HasPhases.exists_tendsto`: the limit at the tip.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth curve in `C` leads from `y` to `z`. -/
def IsLinked (C : Set W) (y z : W) : Prop :=
  ∃ p : ℝ → W, ContDiff ℝ ∞ p ∧ p 0 = y ∧ p 1 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ C

/-- A connected cone without its tip, in which near points are linked by short smooth curves. -/
structure SmoothCone (K : Set W) : Prop where
  smul_mem : ∀ s : ℝ, 0 < s → ∀ y ∈ K, s • y ∈ K
  isPreconnected : IsPreconnected K
  eventually_isLinked : ∀ y ∈ K, ∀ O ∈ 𝓝 y, ∀ᶠ z in 𝓝[K] y, IsLinked (K ∩ O) y z

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- Along every smooth curve in the cone `K` with its tip, near the tip, the function `b` is a
continuous function up to a factor that is locally constant off the tip. -/
def HasPhases (K : Set W) (r : ℝ) (b : W → A) : Prop :=
  ∀ w : ℝ → W, ContDiff ℝ ∞ w → (∀ t, w t ∈ Metric.ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
    ∃ e : ℝ → A, Continuous e ∧ ∀ t, w t ∈ K → ∀ᶠ s in 𝓝 t, e s / b (w s) = e t / b (w t)

variable {K : Set W} {r : ℝ} {b : W → A}

/-- A function that is locally constant on a connected set of times is constant. -/
theorem eq_of_eventually_eq {B : Type*} {f : ℝ → B} {J : Set ℝ} (hJ : IsPreconnected J)
    (h : ∀ t ∈ J, ∀ᶠ s in 𝓝 t, f s = f t) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : f s = f t :=
  hJ.induction₂ (fun s t => f s = f t)
    (fun t ht => ((h t ht).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm)
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hs ht

/-- A function with phases has a limit along every ray. -/
theorem HasPhases.exists_tendsto_ray [IsTopologicalGroup A] (hK : SmoothCone K)
    (hb : HasPhases K r b) {y : W} (hy : y ∈ K ∩ Metric.ball (0 : W) r) :
    ∃ l : A, Tendsto (fun s : ℝ => b (s • y)) (𝓝[>] 0) (𝓝 l) := by
  have h1 : ∀ t, expNegInvGlue t ≤ 1 := fun t => by
    rw [expNegInvGlue]
    split_ifs with h
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
  have hpos : ∀ t, 0 < t → expNegInvGlue t • y ∈ K := fun t ht =>
    hK.smul_mem _ (expNegInvGlue.pos_of_pos ht) y hy.1
  obtain ⟨e, he, heb⟩ := hb (fun t => expNegInvGlue t • y)
    (expNegInvGlue.contDiff.smul contDiff_const) fun t => ⟨by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (expNegInvGlue.nonneg t)]
      exact (mul_le_of_le_one_left (norm_nonneg y) (h1 t)).trans_lt (mem_ball_zero_iff.1 hy.2), by
      rcases le_or_gt t 0 with h | h
      · exact Or.inl (by rw [expNegInvGlue.zero_of_nonpos h, zero_smul])
      · exact Or.inr (hpos t h)⟩
  set κ := e 1 / b (expNegInvGlue 1 • y) with hκ
  have h2 : ∀ t ∈ Ioi (0 : ℝ), e t / b (expNegInvGlue t • y) = κ := fun t ht =>
    eq_of_eventually_eq (f := fun t => e t / b (expNegInvGlue t • y)) isPreconnected_Ioi
      (fun t ht => heb t (hpos t ht)) ht (mem_Ioi.2 one_pos)
  refine ⟨e 0 / κ, ?_⟩
  have h3 : Tendsto (fun s : ℝ => -(Real.log s)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).neg
  refine (((he.tendsto 0).comp h3).div_const' κ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
  have hl : Real.log s < 0 := Real.log_neg hs.1 hs.2
  have h4 : 0 < -(Real.log s)⁻¹ := neg_pos.2 (inv_lt_zero.2 hl)
  have h5 : expNegInvGlue (-(Real.log s)⁻¹) = s := by
    rw [expNegInvGlue, if_neg (not_le.2 h4), inv_neg, inv_inv, neg_neg, Real.exp_log hs.1]
  have h6 := h2 _ (mem_Ioi.2 h4)
  rw [h5] at h6
  rw [Function.comp_apply, ← h6, div_div_cancel]

/-- The phases along infinitely many loops through the tip that become small fast enough: they
come together. -/
theorem HasPhases.exists_loops [CompleteSpace W] (hb : HasPhases K r b) {F : ℕ → ℝ → W}
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (h0 : ∀ j, ∀ t ∉ Ioo (0 : ℝ) 1, F j t = 0)
    (hFK : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, F j t ∈ K ∩ Metric.ball (0 : W) r)
    (hB : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j t, ‖iteratedFDeriv ℝ m (F j) t‖ ≤ B * loopSize j) :
    ∃ (e : ℕ → ℝ → A) (a : A), (∀ j, Continuous (e j)) ∧
      (∀ u : ℕ → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) → Tendsto (fun j => e j (u j)) atTop (𝓝 a)) ∧
      ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, e j s / b (F j s) = e j t / b (F j t) := by
  have hr : 0 < r := Metric.pos_of_mem_ball (hFK 0 (1 / 2) (by norm_num)).2
  obtain ⟨e, he, heb⟩ := hb (chain F) (contDiff_chain hF hB) fun t => by
    rcases chain_mem h0 t with h | ⟨j, u, hu, h⟩
    · exact h ▸ ⟨Metric.mem_ball_self hr, Or.inl rfl⟩
    · exact h ▸ ⟨(hFK j u hu).2, Or.inr (hFK j u hu).1⟩
  have hc : ∀ j : ℕ, Continuous fun u : ℝ => (u + 1) / 2 ^ (j + 1) := fun j => by fun_prop
  refine ⟨fun j u => e ((u + 1) / 2 ^ (j + 1)), e 0, fun j => he.comp (hc j), fun u hu =>
    (he.tendsto 0).comp ?_, fun j s hs t ht => ?_⟩
  · refine squeeze_zero (g := fun j : ℕ => (1 / 2 : ℝ) ^ j) (fun j => ?_) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · have := (hu j).1; positivity
    · rw [div_le_iff₀ (by positivity), one_div, inv_pow, pow_succ, ← mul_assoc,
        inv_mul_cancel₀ (by positivity)]
      linarith [(hu j).2]
  · refine eq_of_eventually_eq (f := fun u => e ((u + 1) / 2 ^ (j + 1)) / b (F j u))
      isPreconnected_Ioo (fun t ht => ?_) hs ht
    have h1 := heb ((t + 1) / 2 ^ (j + 1)) (by
      rw [chain_eq h0 (Ioo_subset_Icc_self ht)]
      exact (hFK j t ht).1)
    filter_upwards [((hc j).tendsto t).eventually h1, isOpen_Ioo.mem_nhds ht] with u hu hu'
    rwa [chain_eq h0 (Ioo_subset_Icc_self hu'), chain_eq h0 (Ioo_subset_Icc_self ht)] at hu

/-- The limits along two linked rays agree. -/
theorem HasPhases.ray_eq_of_isLinked [IsTopologicalGroup A] [T2Space A] [CompleteSpace W]
    (hK : SmoothCone K) (hb : HasPhases K r b) {y z : W}
    (h : IsLinked (K ∩ Metric.ball (0 : W) r) y z) {l l' : A}
    (hl : Tendsto (fun s : ℝ => b (s • y)) (𝓝[>] 0) (𝓝 l))
    (hl' : Tendsto (fun s : ℝ => b (s • z)) (𝓝[>] 0) (𝓝 l')) : l = l' := by
  obtain ⟨p, hp, rfl, rfl, hpK⟩ := h
  let q : ℝ → W := fun t => p (Real.smoothTransition (3 * t - 1))
  have hq : ContDiff ℝ ∞ q := hp.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hqK : ∀ t, q t ∈ K ∩ Metric.ball (0 : W) r := fun t =>
    hpK _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let F : ℝ → W := fun t => bump t • q t
  have hF : ContDiff ℝ ∞ F := contDiff_bump.smul hq
  have hF0 : ∀ t ∉ Ioo (0 : ℝ) 1, F t = 0 := fun t ht => by
    simp only [F, bump_eq_zero ht, zero_smul]
  have hsize : ∀ j, loopSize j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨e, a, he, hea, heb⟩ := hb.exists_loops (F := fun j t => loopSize j • F t)
    (fun j => contDiff_const.smul hF) (fun j t ht => by rw [hF0 t ht, smul_zero])
    (fun j t ht => by
      have hpos := mul_pos (loopSize_pos j) (bump_pos ht)
      rw [smul_smul]
      refine ⟨hK.smul_mem _ hpos _ (hqK t).1, ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hsize j) (bump_pos ht).le
        (bump_le_one t))).trans_lt (mem_ball_zero_iff.1 (hqK t).2))
    (fun m => by
      obtain ⟨B, hB, hBF⟩ := exists_norm_iteratedFDeriv_le hF hF0 m
      refine ⟨B, hB, fun j t => ?_⟩
      rw [iteratedFDeriv_const_smul_apply' (hF.of_le (by exact_mod_cast le_top)).contDiffAt,
        norm_smul, Real.norm_of_nonneg (loopSize_pos j).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hBF t) (loopSize_pos j).le)
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  -- the constant on the `j`-th loop, read off at both ends
  have key : ∀ j, e j 0 / l = e j 1 / l' := fun j => by
    have hscale : ∀ c : ℝ, 0 < c → Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝[>] 0) := fun c hc =>
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_const_mul c).tendsto 0).mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [mul_zero]), by
        filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hc hs⟩
    have h1 : Tendsto (fun t => e j t / b (loopSize j • F t)) (𝓝[>] 0) (𝓝 (e j 0 / l)) := by
      refine (((he j).tendsto 0).mono_left nhdsWithin_le_nhds).div' ?_
      refine (hl.comp ((hscale _ (loopSize_pos j)).comp tendsto_bump_zero)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      have : Real.smoothTransition (3 * t - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])
      simp only [Function.comp_apply, F, q, this, smul_smul]
    have h2 : Tendsto (fun t => e j t / b (loopSize j • F t)) (𝓝[<] 1) (𝓝 (e j 1 / l')) := by
      refine (((he j).tendsto 1).mono_left nhdsWithin_le_nhds).div' ?_
      refine (hl'.comp ((hscale _ (loopSize_pos j)).comp tendsto_bump_one)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
      have : Real.smoothTransition (3 * t - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith [ht.1])
      simp only [Function.comp_apply, F, q, this, smul_smul]
    set κ := e j (1 / 2) / b (loopSize j • F (1 / 2))
    have h3 : ∀ t ∈ Ioo (0 : ℝ) 1, κ = e j t / b (loopSize j • F t) := fun t ht =>
      heb j _ hmid t ht
    have h4 : e j 0 / l = κ := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using h3 t ht))
    have h5 : e j 1 / l' = κ := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using h3 t ht))
    exact h4.trans h5.symm
  have h1 : Tendsto (fun j => e j 0 / e j 1) atTop (𝓝 (a / a)) :=
    (hea (fun _ => 0) fun _ => by simp).div' (hea (fun _ => 1) fun _ => by simp)
  have h2 : ∀ j, e j 0 / e j 1 = l / l' := fun j => by
    have := key j
    rw [div_eq_div_iff_mul_eq_mul] at this ⊢
    rw [this, mul_comm]
  simp only [h2, div_self'] at h1
  exact div_eq_one.1 (tendsto_nhds_unique tendsto_const_nhds h1)

/-- In a connected cone a function of the rays that agrees on linked points is constant. -/
theorem SmoothCone.eq_of_ray {B : Type*} (hK : SmoothCone K) {f : W → B}
    (hray : ∀ y ∈ K ∩ Metric.ball (0 : W) r, ∀ s ∈ Ioc (0 : ℝ) 1, f (s • y) = f y)
    (hlink : ∀ y z, IsLinked (K ∩ Metric.ball (0 : W) r) y z → f y = f z) {y z : W}
    (hy : y ∈ K ∩ Metric.ball (0 : W) r) (hz : z ∈ K ∩ Metric.ball (0 : W) r) : f y = f z := by
  have hr : 0 < r := Metric.pos_of_mem_ball hy.2
  have hscale : ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a • y ∈ Metric.ball (0 : W) r →
      b • y ∈ Metric.ball (0 : W) r → f (a • y) = f (b • y) := by
    intro y hy a b ha hb hay hby
    wlog hab : a ≤ b generalizing a b
    · exact (this b a hb ha hby hay (not_le.1 hab).le).symm
    · have h := hray (b • y) ⟨hK.smul_mem b hb y hy, hby⟩ (a / b)
        ⟨by positivity, (div_le_one hb).2 hab⟩
      rwa [smul_smul, div_mul_cancel₀ _ hb.ne'] at h
  have hsmall : ∀ (y : W) (R : ℝ), ‖y‖ < R → (r / R) • y ∈ Metric.ball (0 : W) r := fun y R h => by
    have hR : 0 < R := (norm_nonneg y).trans_lt h
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hR]
    exact mul_lt_mul_of_pos_left h hr
  have key : ∀ y z, y ∈ K → z ∈ K →
      f ((r / (‖y‖ + 1)) • y) = f ((r / (‖z‖ + 1)) • z) := by
    intro y z hy hz
    refine hK.isPreconnected.induction₂
      (fun y z => f ((r / (‖y‖ + 1)) • y) = f ((r / (‖z‖ + 1)) • z)) (fun y hy => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy hz
    filter_upwards [hK.eventually_isLinked y hy _ (Metric.ball_mem_nhds y one_pos),
      self_mem_nhdsWithin] with z hyz hz
    obtain ⟨p, hp, rfl, rfl, hpK⟩ := hyz
    have hpR : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ < ‖p 0‖ + 1 := fun t ht => by
      have h1 := mem_ball_iff_norm.1 (hpK t ht).2
      have h2 := norm_le_norm_add_norm_sub' (p t) (p 0)
      linarith
    have hc : 0 < r / (‖p 0‖ + 1) := by positivity
    refine (hlink _ _ ⟨fun t => (r / (‖p 0‖ + 1)) • p t, contDiff_const.smul hp, rfl, rfl,
      fun t ht => ⟨hK.smul_mem _ hc _ (hpK t ht).1, hsmall _ _ (hpR t ht)⟩⟩).trans ?_
    exact hscale _ hz _ _ hc (by positivity) (hsmall _ _ (hpR 1 (by simp)))
      (hsmall _ _ (lt_add_one _))
  have h1 : ∀ y ∈ K ∩ Metric.ball (0 : W) r, f ((r / (‖y‖ + 1)) • y) = f y := fun y hy => by
    have := hscale y hy.1 (r / (‖y‖ + 1)) 1 (by positivity) one_pos (hsmall _ _ (lt_add_one _))
      (by rw [one_smul]; exact hy.2)
    rwa [one_smul] at this
  rw [← h1 y hy, ← h1 z hz, key y z hy.1 hz.1]

/-- **The limit at the tip.** A function on a connected cone that has phases along the smooth curves
through the tip has a limit at the tip. -/
theorem HasPhases.exists_tendsto [IsTopologicalGroup A] [T2Space A] [CompleteSpace W]
    (hK : SmoothCone K) (hr : 0 < r) (hb : HasPhases K r b) :
    ∃ l : A, Tendsto b (𝓝[K] 0) (𝓝 l) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, by simp⟩
  -- the limit along the rays
  let f : W → A := fun y => limUnder (𝓝[>] 0) fun s : ℝ => b (s • y)
  have hf : ∀ y ∈ K ∩ Metric.ball (0 : W) r,
      Tendsto (fun s : ℝ => b (s • y)) (𝓝[>] 0) (𝓝 (f y)) := fun y hy =>
    tendsto_nhds_limUnder (hb.exists_tendsto_ray hK hy)
  have hball : ∀ y ∈ K ∩ Metric.ball (0 : W) r, ∀ s ∈ Ioc (0 : ℝ) 1,
      s • y ∈ K ∩ Metric.ball (0 : W) r := fun y hy s hs => ⟨hK.smul_mem s hs.1 y hy.1, by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg y) hs.2).trans_lt (mem_ball_zero_iff.1 hy.2)⟩
  have hconst : ∀ y ∈ K ∩ Metric.ball (0 : W) r, ∀ z ∈ K ∩ Metric.ball (0 : W) r, f y = f z := by
    intro y hy z hz
    refine hK.eq_of_ray (r := r) (fun y hy s hs => ?_) (fun y z hyz => ?_) hy hz
    · refine tendsto_nhds_unique (hf _ (hball y hy s hs)) ?_
      refine ((hf y hy).comp (tendsto_nhdsWithin_iff.2
        ⟨(((continuous_mul_const s).tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq
          (by rw [zero_mul]), ?_⟩)).congr fun u => by rw [Function.comp_apply, smul_smul]
      filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hu hs.1
    · have hyz' := hyz
      obtain ⟨p, -, rfl, rfl, hp⟩ := hyz'
      exact hb.ray_eq_of_isLinked hK hyz (hf _ (hp 0 (by simp))) (hf _ (hp 1 (by simp)))
  obtain ⟨y₁, hy₁⟩ : (K ∩ Metric.ball (0 : W) r).Nonempty := by
    refine ⟨(r / (‖y₀‖ + 1)) • y₀, hK.smul_mem _ (by positivity) _ hy₀, ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hr
  refine ⟨f y₁, fun U hU => ?_⟩
  by_contra hbad
  -- a sequence that tends to the tip fast, along which the function stays away
  have hfreq : ∃ᶠ y in 𝓝[K] (0 : W), b y ∉ U := fun h => hbad (h.mono fun y hy => not_not.1 hy)
  have hex : ∀ j : ℕ, ∃ y ∈ K ∩ Metric.ball (0 : W) r, ‖y‖ ≤ loopSize j ∧ b y ∉ U := fun j => by
    obtain ⟨y, hyU, hyr, hyj⟩ := (hfreq.and_eventually (inter_mem
      (inter_mem_nhdsWithin K (Metric.ball_mem_nhds (0 : W) hr))
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : W) (loopSize_pos j))))).exists
    exact ⟨y, hyr, mem_closedBall_zero_iff.1 hyj, hyU⟩
  choose y hyK hys hyU using hex
  obtain ⟨e, a, he, hea, heb⟩ := hb.exists_loops (F := fun j t => bump t • y j)
    (fun j => contDiff_bump.smul contDiff_const) (fun j t ht => by rw [bump_eq_zero ht, zero_smul])
    (fun j t ht => hball _ (hyK j) _ ⟨bump_pos ht, bump_le_one t⟩) fun m => by
      obtain ⟨B, hB, hBF⟩ := exists_norm_iteratedFDeriv_le contDiff_bump
        (fun t ht => bump_eq_zero ht) m
      refine ⟨B, hB, fun j t => ?_⟩
      have h1 : (fun t => bump t • y j) = (ContinuousLinearMap.toSpanSingleton ℝ (y j)) ∘ bump :=
        funext fun t => (ContinuousLinearMap.toSpanSingleton_apply ℝ (y j) (bump t)).symm
      rw [h1]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ contDiff_bump.contDiffAt
        (by exact_mod_cast le_top)).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm]
      exact mul_le_mul (hBF t) (hys j) (norm_nonneg _) hB
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key : ∀ j, b (y j) = f y₁ * (e j (1 / 2) / e j 1) := fun j => by
    have h1 : Tendsto (fun t => e j t / b (bump t • y j)) (𝓝[<] 1) (𝓝 (e j 1 / f (y j))) :=
      (((he j).tendsto 1).mono_left nhdsWithin_le_nhds).div'
        ((hf _ (hyK j)).comp tendsto_bump_one)
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using heb j _ hmid t ht))
    rw [bump_eq_one (by norm_num), one_smul, hconst _ (hyK j) _ hy₁,
      div_eq_div_iff_mul_eq_mul] at h2
    rw [mul_div_assoc', eq_div_iff_mul_eq', mul_comm, h2, mul_comm]
  have h1 : Tendsto (fun j => b (y j)) atTop (𝓝 (f y₁ * (a / a))) := by
    simp only [key]
    exact ((hea (fun _ => 1 / 2) fun _ => by norm_num).div' (hea (fun _ => 1)
      fun _ => by simp)).const_mul _
  rw [div_self', mul_one] at h1
  obtain ⟨j, hj⟩ := (h1.eventually_mem hU).exists
  exact hyU j hj

end FurtherTheory.Faithful.Tip

end

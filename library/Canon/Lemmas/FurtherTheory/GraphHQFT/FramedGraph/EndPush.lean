/-
Pushes of a curve that leaves the base of a square.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a curve that leaves the base of a square

In space with the coordinates `(s, y, z)` a square lies in the plane `z = 0`, on the side `y ≤ 0` of
its base.  A curve leaves the base and is nowhere vertical.  By three pushes near its beginning,
first to the side, then over the base and at last onto a line, it leaves the base straight.  During
the pushes the curve stays off the square and nowhere vertical, and does not meet itself.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.pushed`: a pushed curve.
* `FurtherTheory.GraphHQFT.FramedGraph.IsPush`: pushes with these properties.
* `FurtherTheory.GraphHQFT.FramedGraph.isPush_side`, `isPush_over`, `isPush_line`: the pushes.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT.FramedGraph

/-- The cut-off function that is `1` up to the time `δ / 2` and `0` from the time `δ` on. -/
def cutOff (δ τ : ℝ) : ℝ :=
  Real.smoothTransition (2 - 2 * τ / δ)

variable {δ τ : ℝ}

theorem cutOff_nonneg : 0 ≤ cutOff δ τ :=
  Real.smoothTransition.nonneg _

theorem cutOff_le_one : cutOff δ τ ≤ 1 :=
  Real.smoothTransition.le_one _

theorem cutOff_of_le (hδ : 0 < δ) (h : τ ≤ δ / 2) : cutOff δ τ = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : 2 * τ / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
    linarith)

theorem cutOff_of_ge (hδ : 0 < δ) (h : δ ≤ τ) : cutOff δ τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 2 * τ / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith)

theorem contDiff_cutOff : ContDiff ℝ ∞ (cutOff δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem antitone_cutOff (hδ : 0 < δ) : Antitone (cutOff δ) := fun s t h =>
  Real.smoothTransition.monotone (by
    have : 2 * s / δ ≤ 2 * t / δ := by gcongr
    linarith)

/-- The square, seen from its base. -/
def baseSquare : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2.1 ∈ Icc (-1) 0 ∧ p.2.2 = 0}

/-- The curve `a`, pushed by the multiple `u` of `h` near its beginning. -/
def pushed (a h : ℝ → ℝ × ℝ × ℝ) (δ u τ : ℝ) : ℝ × ℝ × ℝ :=
  a τ + (u * cutOff δ τ) • h τ

/-- Pushing the curve `a` by `h` near its beginning keeps it off the square and nowhere vertical,
and it does not meet itself, as one of the first two coordinates has no critical point. -/
def IsPush (a h : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ δ ∈ Ioo 0 ε, ∀ u ∈ Icc (0 : ℝ) 1,
    ((∀ τ ∈ Icc 0 ε, deriv (fun τ => (pushed a h δ u τ).1) τ ≠ 0) ∨
      ∀ τ ∈ Icc 0 ε, deriv (fun τ => (pushed a h δ u τ).2.1) τ ≠ 0) ∧
    ∀ τ ∈ Ioc 0 ε, pushed a h δ u τ ∉ baseSquare

variable {a : ℝ → ℝ × ℝ × ℝ} {x : ℝ}

/-- A continuous property of the beginning. -/
theorem exists_forall_Icc {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝 (0 : ℝ), p τ) :
    ∃ ε > 0, ∀ τ ∈ Icc 0 ε, p τ := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨ε / 2, half_pos hε, fun τ hτ => h τ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
  linarith [hτ.2]

theorem exists_forall_Ioc {p : ℝ → Prop} (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), p τ) :
    ∃ ε > 0, ∀ τ ∈ Ioc 0 ε, p τ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_Icc (eventually_nhdsWithin_iff.1 h)
  exact ⟨ε, hε, fun τ hτ => h τ ⟨hτ.1.le, hτ.2⟩ hτ.1⟩

/-- A function without critical points on a segment is injective there. -/
theorem injOn_of_deriv_ne_zero {f : ℝ → ℝ} {ε : ℝ} (hf : Continuous f)
    (h : ∀ τ ∈ Icc 0 ε, deriv f τ ≠ 0) : InjOn f (Icc 0 ε) := by
  intro s hs t ht he
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs he.symm (le_of_not_ge hst)).symm
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_zero (lt_of_le_of_ne hst hne) hf.continuousOn he
  exact h c ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩ hc'

/-- A short push stays near the beginning of the curve. -/
theorem exists_pushed_mem {h : ℝ → ℝ × ℝ × ℝ} (ha : Continuous a) (hh : Continuous h)
    (h₀ : h 0 = 0) {V : Set (ℝ × ℝ × ℝ)} (hV : V ∈ 𝓝 (a 0)) :
    ∃ ε > 0, ∀ δ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc 0 ε, pushed a h δ u τ ∈ V := by
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  have h₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), dist (a τ) (a 0) < ρ / 2 ∧ ‖h τ‖ < ρ / 2 :=
    (ha.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hρ))).and
      (hh.norm.continuousAt.eventually_lt continuousAt_const (by simpa [h₀] using half_pos hρ))
  obtain ⟨ε, hε, h₂⟩ := exists_forall_Icc h₁
  refine ⟨ε, hε, fun δ u hu τ hτ => hρV ?_⟩
  have h₃ : ‖(u * cutOff δ τ) • h τ‖ ≤ ‖h τ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hu.1 cutOff_nonneg)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hu.2 cutOff_nonneg cutOff_le_one)
  rw [Metric.mem_ball, pushed, dist_eq_norm, add_sub_right_comm]
  have h₄ := (h₂ τ hτ).1
  rw [dist_eq_norm] at h₄
  linarith [norm_add_le (a τ - a 0) ((u * cutOff δ τ) • h τ), (h₂ τ hτ).2]

/-- A coordinate that is not critical at the beginning is not critical near it. -/
theorem eventually_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : deriv f 0 ≠ 0) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), deriv f τ ≠ 0 :=
  (hf.continuous_deriv (by simp)).continuousAt.eventually_ne h

/-- **The push to the side.** -/
theorem isPush_side (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = (x, 0, 0))
    (hK : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a τ ∉ baseSquare) (hy : deriv (fun τ => (a τ).2.1) 0 ≠ 0) :
    ∃ c ≠ (0 : ℝ), IsPush a fun τ => (c * τ, 0, 0) := by
  have hs : ∀ᶠ τ in 𝓝 (0 : ℝ), |(a τ).1 - x| < 1 / 4 := by
    have hc := ha.continuous
    have : ContinuousAt (fun τ => |(a τ).1 - x|) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by rw [h₀]; norm_num)
  obtain ⟨ε₁, h₁, hε₁⟩ := exists_forall_Icc (hs.and (eventually_deriv_ne_zero (by fun_prop) hy))
  obtain ⟨ε₂, h₂, hε₂⟩ := exists_forall_Ioc hK
  have key : ∀ c : ℝ, (∀ s' s v : ℝ, |s - x| < 1 / 4 → 0 ≤ v → s' = s + v * c → s' ∈ Icc (0 : ℝ) 1 →
      s ∈ Icc (0 : ℝ) 1) → IsPush a fun τ => (c * τ, 0, 0) := by
    refine fun c hc => ⟨min ε₁ ε₂, lt_min h₁ h₂, fun δ hδ u hu => ⟨.inr fun τ hτ => ?_,
      fun τ hτ hp => ?_⟩⟩
    · simpa [pushed] using (hε₁ τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩).2
    · refine hε₂ τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ ⟨?_, by simpa [pushed] using hp.2.1,
        by simpa [pushed] using hp.2.2⟩
      refine hc _ _ (u * cutOff δ τ * τ)
        (hε₁ τ ⟨hτ.1.le, hτ.2.trans (min_le_left _ _)⟩).1
        (mul_nonneg (mul_nonneg hu.1 cutOff_nonneg) hτ.1.le) ?_ hp.1
      simp only [pushed, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
  rcases le_total x (1 / 2) with h | h
  · refine ⟨-1, by norm_num, key _ fun s' s v hs hv he h' => ?_⟩
    have := (abs_lt.1 hs).2
    exact ⟨by linarith [h'.1], by linarith⟩
  · refine ⟨1, by norm_num, key _ fun s' s v hs hv he h' => ?_⟩
    have := (abs_lt.1 hs).1
    exact ⟨by linarith, by linarith [h'.2]⟩

/-- **The push over the base.** -/
theorem isPush_over (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = (x, 0, 0))
    (hK : ∀ᶠ τ in 𝓝[>] (0 : ℝ), a τ ∉ baseSquare) (hs : deriv (fun τ => (a τ).1) 0 ≠ 0) {m : ℝ}
    (hm : 0 ≤ m) : IsPush a fun τ => (0, m * τ, 0) := by
  have hy : ∀ᶠ τ in 𝓝 (0 : ℝ), -1 < (a τ).2.1 := by
    have hc := ha.continuous
    have : ContinuousAt (fun τ => (a τ).2.1) 0 := by fun_prop
    exact continuousAt_const.eventually_lt this (by rw [h₀]; norm_num)
  obtain ⟨ε₁, h₁, hε₁⟩ := exists_forall_Icc (hy.and (eventually_deriv_ne_zero (by fun_prop) hs))
  obtain ⟨ε₂, h₂, hε₂⟩ := exists_forall_Ioc hK
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun δ hδ u hu => ⟨.inl fun τ hτ => ?_, fun τ hτ hp => ?_⟩⟩
  · simpa [pushed] using (hε₁ τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩).2
  · refine hε₂ τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩ ⟨by simpa [pushed] using hp.1, ⟨?_, ?_⟩,
        by simpa [pushed] using hp.2.2⟩
    · exact (hε₁ τ ⟨hτ.1.le, hτ.2.trans (min_le_left _ _)⟩).1.le
    · have h₃ := hp.2.1.2
      have h₄ : 0 ≤ u * cutOff δ τ * (m * τ) :=
        mul_nonneg (mul_nonneg hu.1 cutOff_nonneg) (mul_nonneg hm hτ.1.le)
      simp only [pushed, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul] at h₃
      linarith

/-- **The push onto a line.** -/
theorem isPush_line (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = (x, 0, 0))
    (hy : 3 < deriv (fun τ => (a τ).2.1) 0) : IsPush a fun τ => (x, 3 * τ, 0) - a τ := by
  have hyc : ContDiff ℝ ∞ fun τ => (a τ).2.1 := by fun_prop
  obtain ⟨ε, hε, h⟩ := exists_forall_Icc
    ((hyc.continuous_deriv (by simp)).continuousAt.eventually_const_lt hy)
  have hd : ∀ τ, HasDerivAt (fun τ => (a τ).2.1) (deriv (fun τ => (a τ).2.1) τ) τ := fun τ =>
    (hyc.differentiable (by simp) τ).hasDerivAt
  have hle : ∀ τ ∈ Icc 0 ε, 3 * τ ≤ (a τ).2.1 := fun τ hτ => by
    have := (convex_Icc 0 ε).mul_sub_le_image_sub_of_le_deriv (C := 3)
      (f := fun τ => (a τ).2.1) hyc.continuous.continuousOn
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => (h t (interior_subset ht)).le) 0 ⟨le_rfl, hε.le⟩ τ hτ hτ.1
    simpa [h₀] using this
  have hv : ∀ (δ u τ : ℝ), u ∈ Icc (0 : ℝ) 1 → u * cutOff δ τ ∈ Icc (0 : ℝ) 1 := fun δ u τ hu =>
    ⟨mul_nonneg hu.1 cutOff_nonneg, mul_le_one₀ hu.2 cutOff_nonneg cutOff_le_one⟩
  refine ⟨ε, hε, fun δ hδ u hu => ⟨.inr fun τ hτ => ?_, fun τ hτ hp => ?_⟩⟩
  · have hc : HasDerivAt (cutOff δ) (deriv (cutOff δ) τ) τ :=
      ((contDiff_cutOff (δ := δ)).differentiable (by simp) τ).hasDerivAt
    have h₁ : deriv (cutOff δ) τ ≤ 0 := (antitone_cutOff hδ.1).deriv_nonpos
    have h₂ := (hd τ).add ((hc.const_mul u).mul
      (((hasDerivAt_id τ).const_mul 3).sub (hd τ)))
    have h₃ : (fun τ => (pushed a (fun τ => (x, 3 * τ, 0) - a τ) δ u τ).2.1) =
        fun τ => (a τ).2.1 + u * cutOff δ τ * (3 * id τ - (a τ).2.1) := by
      funext t
      simp [pushed]
    rw [h₃]
    refine ne_of_gt (lt_of_lt_of_eq ?_ h₂.deriv.symm)
    have h₄ := hv δ u τ hu
    have h₅ := mul_nonneg (mul_nonneg hu.1 (neg_nonneg.2 h₁)) (sub_nonneg.2 (hle τ hτ))
    have h₆ := mul_nonneg (sub_nonneg.2 h₄.2) (sub_nonneg.2 (h τ hτ).le)
    simp only [id, Pi.sub_apply]
    nlinarith
  · have h₄ := hv δ u τ hu
    have h₅ := mul_nonneg (sub_nonneg.2 h₄.2) (sub_nonneg.2 (hle τ ⟨hτ.1.le, hτ.2⟩))
    have h₆ := hp.2.1.2
    simp only [pushed, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_sub,
      Prod.fst_sub, smul_eq_mul] at h₆
    nlinarith [hτ.1]

end FurtherTheory.GraphHQFT.FramedGraph

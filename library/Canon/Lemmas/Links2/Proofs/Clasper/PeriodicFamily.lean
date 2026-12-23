/-
A smooth family of closed curves given for a time interval, continued to all times.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Closing a family of curves

A smooth map of the plane to a manifold whose rows at the times in `[0, 1]` are closed curves need
not have closed curves as its rows at other times.  After a change of the time that keeps `0` and
`1` it can be replaced by a smooth family of closed curves: at negative times the two ends of a
period are joined in a chart.

## Main results

* `Published2.Links.SingularProperLink.exists_periodic_family`
-/

open Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SingularProperLink

/-- A change of time: it increases at the time `0`, reaches its largest value `1` at the time `1`
and tends to `0` at infinity. -/
def bend (s : ℝ) : ℝ := 2 * s / (1 + s ^ 2)

/-- The change of time is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2)) fun s => by
    positivity

/-- The time `0` stays. -/
@[simp] theorem bend_zero : bend 0 = 0 := by simp [bend]

/-- The time `1` stays. -/
@[simp] theorem bend_one : bend 1 = 1 := by norm_num [bend]

/-- The new time is at most `1`. -/
theorem bend_le_one (s : ℝ) : bend s ≤ 1 := by
  rw [bend, div_le_one (by positivity)]
  nlinarith [sq_nonneg (s - 1)]

/-- Positive times stay positive. -/
theorem bend_pos {s : ℝ} (hs : 0 < s) : 0 < bend s := by unfold bend; positivity

/-- At the time `0` the new time runs twice as fast. -/
theorem hasDerivAt_bend_zero : HasDerivAt bend 2 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul 2).fun_div
    (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1) (by norm_num)
  show HasDerivAt (fun s => 2 * s / (1 + s ^ 2)) 2 0
  simpa using h

/-- Some change of time is `bend` at the times that are not negative, and goes back before the
time `0` only a little. -/
private theorem exists_time {δ : ℝ} (hδ : 0 < δ) : ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧
    (∀ s, 0 ≤ s → T s = bend s) ∧ ∀ s, -δ < T s ∧ T s ≤ 1 := by
  refine ⟨fun s => bend s * smoothTransition ((bend s + δ) / δ), contDiff_bend.mul
    (smoothTransition.contDiff.comp ((contDiff_bend.add contDiff_const).div_const _)),
    fun s hs => ?_, fun s => ?_⟩ <;> dsimp only
  · have h0 : 0 ≤ bend s := by unfold bend; positivity
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith), mul_one]
  · have h1 := smoothTransition.nonneg ((bend s + δ) / δ)
    have h2 := smoothTransition.le_one ((bend s + δ) / δ)
    have h3 := bend_le_one s
    rcases le_or_gt 0 (bend s) with h | h
    · exact ⟨by nlinarith, by nlinarith⟩
    rcases le_or_gt (bend s) (-δ) with h' | h'
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
      constructor <;> linarith
    · exact ⟨by nlinarith, by nlinarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- Near a point where two smooth maps agree, with an interior point as the value, they can be
joined in a chart along every weight: there is a smooth map that agrees with the first where the
weight is `0`, with the second where it is `1`, and with both where they agree. -/
private theorem exists_joined {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → M}
    (hf : ContMDiff 𝓘(ℝ, X) J ∞ f) (hg : ContMDiff 𝓘(ℝ, X) J ∞ g) {a : X} (hfg : g a = f a)
    (h0 : J.IsInteriorPoint (f a)) : ∃ j : (X → ℝ) → X → M, ∀ᶠ p in 𝓝 a, ∀ χ : X → ℝ,
      ContDiff ℝ ∞ χ → (∀ p, χ p ∈ Icc (0 : ℝ) 1) → ContMDiffAt 𝓘(ℝ, X) J ∞ (j χ) p ∧
        (χ p = 0 → j χ p = f p) ∧ (χ p = 1 → j χ p = g p) ∧ (f p = g p → j χ p = f p) := by
  set κ := extChartAt J (f a)
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (κ (f a)) r ⊆ κ.target :=
    Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (J.isInteriorPoint_iff.1 h0))
  have hnear : ∀ {h : X → M}, ContMDiff 𝓘(ℝ, X) J ∞ h → h a = f a →
      ∀ᶠ p in 𝓝 a, h p ∈ κ.source ∧ κ (h p) ∈ Metric.ball (κ (f a)) r := fun {h} hh ha => by
    have hc : Tendsto h (𝓝 a) (𝓝 (f a)) := ha ▸ hh.continuous.continuousAt
    exact (hc.eventually (extChartAt_source_mem_nhds (f a))).and
      (((continuousAt_extChartAt (f a)).tendsto.comp hc).eventually (Metric.ball_mem_nhds _ hr))
  refine ⟨fun χ p => κ.symm ((1 - χ p) • κ (f p) + χ p • κ (g p)), ?_⟩
  filter_upwards [hnear hf rfl, hnear hg hfg] with p hp hq χ hχ h01
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hmem : (1 - χ p) • κ (f p) + χ p • κ (g p) ∈ Metric.ball (κ (f a)) r :=
      convex_ball _ _ hp.2 hq.2 (sub_nonneg.2 (h01 p).2) (h01 p).1 (by ring)
    refine ContMDiffAt.comp (I' := 𝓘(ℝ, E)) p ((contMDiffOn_extChartAt_symm (f a)).contMDiffAt
      (mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) hball)) ?_
    have h1 : ∀ {h : X → M}, ContMDiff 𝓘(ℝ, X) J ∞ h → h p ∈ κ.source →
        ContDiffAt ℝ ∞ (fun p => κ (h p)) p := fun {h} hh hs =>
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source J])).comp p (hh p)).contDiffAt
    exact (((contDiffAt_const.sub hχ.contDiffAt).smul (h1 hf hp.1)).add
      (hχ.contDiffAt.smul (h1 hg hq.1))).contMDiffAt
  · simp [h, κ.left_inv hp.1]
  · simp [h, κ.left_inv hq.1]
  · rw [← h, ← add_smul, sub_add_cancel, one_smul, κ.left_inv hp.1]

/-- **Closing a family of curves.**  A smooth map of the plane whose rows are closed at the times in
`[0, 1]` agrees, at the times `bend s` for `s` not negative, with a smooth family of closed
curves. -/
theorem exists_periodic_family {Φ : ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ Φ)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Φ (u, t + 1) = Φ (u, t)) (h0 : J.IsInteriorPoint (Φ (0, 0))) :
    ∃ F : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ F ∧ (∀ s t, F (s, t + 1) = F (s, t)) ∧
      ∀ s, 0 ≤ s → ∀ t, F (s, t) = Φ (bend s, t) := by
  have h01 : Φ (0, 1) = Φ (0, 0) := by simpa using hper 0 (by simp) 0
  -- near the time `0` the two ends of a period are joined in a chart
  obtain ⟨j, hj⟩ := exists_joined (f := fun p : ℝ × ℝ => Φ (p.1, p.2 + 1)) (g := Φ) (a := (0, 0))
    (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff) hΦ
    (by simpa using h01.symm) (by simpa [h01] using h0)
  obtain ⟨ε, hε, hj⟩ := Metric.eventually_nhds_iff.1 hj
  obtain ⟨δ, hδ, hδε, hδ1⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ 1 / 4 :=
    ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  set χ : ℝ × ℝ → ℝ := fun p => smoothTransition (p.2 / δ + 1 / 2)
  set G := j χ
  have hG : ∀ u t, |u| < δ → |t| < δ → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞ G (u, t) ∧
      (t ≤ -(δ / 2) → G (u, t) = Φ (u, t + 1)) ∧ (δ / 2 ≤ t → G (u, t) = Φ (u, t)) ∧
      (0 ≤ u → G (u, t) = Φ (u, t)) := fun u t hu ht => by
    obtain ⟨h1, h2, h3, h4⟩ := hj (y := (u, t)) (by
      simpa [Prod.dist_eq] using ⟨hu.trans_le hδε, ht.trans_le hδε⟩) χ
      (smoothTransition.contDiff.comp ((contDiff_snd.div_const _).add contDiff_const))
      fun p => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    refine ⟨h1, fun h => h2 (smoothTransition.zero_of_nonpos ?_),
      fun h => h3 (smoothTransition.one_of_one_le ?_), fun h => ?_⟩
    · have : t / δ ≤ -(1 / 2) := by rw [div_le_iff₀ hδ]; linarith
      linarith
    · have : 1 / 2 ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
    · have := hper u ⟨h, by linarith [le_abs_self u]⟩ t
      exact (h4 this).trans this
  obtain ⟨T, hT, hTb, hTδ⟩ := exists_time hδ
  have hint : ∀ s, 0 ≤ T s → ∀ (n : ℤ) t, Φ (T s, t - n) = Φ (T s, t) := fun s hs n t => by
    have hp : Function.Periodic (fun t => Φ (T s, t)) 1 := hper _ ⟨hs, (hTδ s).2⟩
    simpa using hp.sub_int_mul_eq n
  let F : ℝ × ℝ → M := fun p => if 0 ≤ T p.1 then Φ (T p.1, p.2) else
    if Int.fract p.2 < δ then G (T p.1, Int.fract p.2) else
      if 1 - δ < Int.fract p.2 then G (T p.1, Int.fract p.2 - 1) else Φ (T p.1, Int.fract p.2)
  have hF0 : ∀ s, 0 ≤ T s → ∀ t, F (s, t) = Φ (T s, t) := fun s hs t => if_pos hs
  have hneg : ∀ s, ¬0 ≤ T s → |T s| < δ := fun s hs =>
    abs_lt.2 ⟨(hTδ s).1, by linarith [not_le.1 hs]⟩
  have hF1 : ∀ (s t : ℝ) (n : ℤ), δ / 2 < t - n → t - n < 1 - δ / 2 →
      F (s, t) = Φ (T s, t - n) := by
    intro s t n h1 h2
    by_cases hs : 0 ≤ T s
    · rw [hF0 s hs, hint s hs]
    have hfr : Int.fract t = t - n := Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by ring⟩
    simp only [F, if_neg hs, hfr]
    split_ifs with h3 h4
    · exact (hG _ _ (hneg s hs) (abs_lt.2 ⟨by linarith, h3⟩)).2.2.1 h1.le
    · rw [(hG _ _ (hneg s hs) (abs_lt.2 ⟨by linarith, by linarith⟩)).2.1 (by linarith),
        sub_add_cancel]
    · rfl
  have hF2 : ∀ (s t : ℝ) (n : ℤ), |t - n| < δ → T s < δ → F (s, t) = G (T s, t - n) := by
    intro s t n h1 h2
    have h1' := abs_lt.1 h1
    by_cases hs : 0 ≤ T s
    · rw [hF0 s hs, (hG _ _ (abs_lt.2 ⟨by linarith, h2⟩) h1).2.2.2 hs, hint s hs]
    rcases le_or_gt 0 (t - n) with h3 | h3
    · have hfr : Int.fract t = t - n := Int.fract_eq_iff.2 ⟨h3, by linarith, n, by ring⟩
      simp only [F, if_neg hs, hfr, if_pos h1'.2]
    · have hfr : Int.fract t = t - n + 1 :=
        Int.fract_eq_iff.2 ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
      simp only [F, if_neg hs, hfr]
      rw [if_neg (by linarith), if_pos (by linarith), add_sub_cancel_right]
  refine ⟨F, fun p => ?_, fun s t => ?_, fun s hs t => ?_⟩
  · obtain ⟨s, t⟩ := p
    have hcT : Continuous fun p : ℝ × ℝ => T p.1 := hT.continuous.comp continuous_fst
    have hmap : ∀ n : ℤ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (T p.1, p.2 - n) :=
      fun n => ((hT.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)).contMDiff
    by_cases hs : 0 < T s
    · refine ((hΦ.comp (hmap 0)) (s, t)).congr_of_eventuallyEq ?_
      filter_upwards [(hcT.tendsto (s, t)).eventually (lt_mem_nhds hs)] with p hp
      simpa using hF0 p.1 hp.le p.2
    by_cases hn : ∃ n : ℤ, |t - n| < δ
    · obtain ⟨n, hn⟩ := hn
      refine (ContMDiffAt.comp (s, t) (hG (T s) (t - n)
        (abs_lt.2 ⟨(hTδ s).1, by linarith⟩) hn).1 (hmap n (s, t))).congr_of_eventuallyEq ?_
      filter_upwards [(hcT.tendsto (s, t)).eventually (gt_mem_nhds (show T s < δ by linarith)),
        ((continuous_snd.sub continuous_const).abs.tendsto (s, t)).eventually (gt_mem_nhds hn)]
        with p hp hp'
      exact hF2 p.1 p.2 n hp' hp
    · push Not at hn
      have h1 := hn ⌊t⌋
      have h2 := hn (⌊t⌋ + 1)
      have h3 := Int.floor_le t
      have h4 := Int.lt_floor_add_one t
      rw [abs_of_nonneg (by linarith)] at h1
      push_cast at h2
      rw [abs_of_nonpos (by linarith)] at h2
      refine ((hΦ.comp (hmap ⌊t⌋)) (s, t)).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_snd.sub continuous_const).tendsto (s, t)).eventually
        (Ioo_mem_nhds (show δ / 2 < t - (⌊t⌋ : ℝ) by linarith)
          (show t - (⌊t⌋ : ℝ) < 1 - δ / 2 by linarith))] with p hp
      exact hF1 p.1 p.2 _ hp.1 hp.2
  · by_cases hs : 0 ≤ T s
    · rw [hF0 s hs, hF0 s hs, hper _ ⟨hs, (hTδ s).2⟩]
    · simp only [F, Int.fract_add_one, if_neg hs]
  · rw [← hTb s hs]
    refine hF0 s ?_ t
    rw [hTb s hs]
    unfold bend
    positivity

end Published2.Links.SingularProperLink

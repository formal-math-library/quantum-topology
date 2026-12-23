/-
The charts of a bordered code with loops along the arcs of an analytic diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Loops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Straighten
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.CodeDomain

/-!
# The charts of a code at the puncture and elsewhere

When the loops of a code run along the arcs of an analytic diagram of genus one at the ends,
their directions tell where the chart of the extra point sends its half axes: into the rays of
the ends `0`, `3`, `2`, `1`, which is counterclockwise.  So that chart, and with it every chart
of the code, induces the complex orientation, and the corners at the extra point lie between
those rays.

## Main definitions

* `FloerTheory.BorderedUniqueness.endRay`: the end of each half axis.

## Main results

* `FloerTheory.BorderedUniqueness.exists_rays`: the half axes and corners in the end chart.
* `FloerTheory.BorderedUniqueness.localSign_chart_eq_one`: the orientation of all charts.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The end at which the half axis `I ^ j` of the chart at the extra point points. -/
def endRay : ZMod 4 → Fin (4 * 1) := ![0, 3, 2, 1]

theorem endRay_injective : Function.Injective endRay := by decide

variable {Z : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram Z}

/-- The loops run along two different arcs. -/
theorem matching_backEnd_ne (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s)) :
    Z.matching (backEnd 0) ≠ Z.matching (backEnd 1) := fun h => by
  have h2 := (Z.eq_or_eq_partner (hZ 0)).resolve_left (by decide)
  have h3 := (Z.eq_or_eq_partner h.symm).resolve_left (by decide)
  exact absurd (h2.trans h3.symm) (by decide)

/-- Every end on the arc of a loop is one of the two ends of the loop. -/
theorem eq_backEnd_or_frontEnd (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s))
    {s : Fin 2} {q : Fin (4 * 1)} (h : Z.matching q = Z.matching (backEnd s)) :
    q = backEnd s ∨ q = frontEnd s := by
  have h2 := (Z.eq_or_eq_partner (hZ s)).resolve_left
    ((by decide : ∀ s, frontEnd s ≠ backEnd s) s)
  rw [h2]
  exact Z.eq_or_eq_partner h

variable {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPairAt H γ)
  (hZ : ∀ s, Z.matching (frontEnd s) = Z.matching (backEnd s))

include hγ hZ in
/-- The α-circles and the loops are the α-curves of the diagram. -/
theorem IsLoopPairAt.union_eq :
    (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s) = H.alphaSet := by
  have hs : Function.Surjective fun s => Z.matching (backEnd s) :=
    Finite.surjective_of_injective (f := fun s : Fin 2 => Z.matching (backEnd s)) fun s t h => by
      have := matching_backEnd_ne hZ
      fin_cases s <;> fin_cases t <;> first | rfl | exact absurd h this | exact absurd h.symm this
  have h : (⋃ s, range (γ s)) = ⋃ i, range (H.arc i) :=
    (iUnion_congr fun s => (hγ s).2.1).trans (hs.iUnion_comp fun i => range (H.arc i))
  have hp : H.puncture ∈ ⋃ i, range (H.arc i) :=
    mem_iUnion.2 ⟨0, 1, (H.arc_spec.1 0).2.1⟩
  rw [h, AnalyticBorderedDiagram.alphaSet, union_assoc {H.puncture}, singleton_union]
  exact (insert_eq_of_mem (mem_union_right _ hp)).symm

/-- A connected family of points on the rays of two ends, off the puncture, stays on one ray. -/
theorem exists_ray_of_isPreconnected {K : Set ℝ} (hK : IsPreconnected K) {f : ℝ → H.Surface}
    (hf : ContinuousOn f K) (hsrc : ∀ t ∈ K, f t ∈ H.endChart.source) {q q' : Fin (4 * 1)}
    (hne : ∀ t ∈ K, f t ≠ H.puncture) (h : ∀ t ∈ K, f t = rayPoint H q ‖H.endChart (f t)‖ ∨
      f t = rayPoint H q' ‖H.endChart (f t)‖) :
    (∀ t ∈ K, f t = rayPoint H q ‖H.endChart (f t)‖) ∨
      ∀ t ∈ K, f t = rayPoint H q' ‖H.endChart (f t)‖ := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t, ht, htq⟩, ⟨t', ht', htq'⟩⟩ := hc
  set z : ℝ → ℂ := fun u => H.endChart (f u)
  have hz : ∀ u ∈ K, z u ≠ 0 := fun u hu => chart_ne_zero H (hsrc u hu) (hne u hu)
  set e := Complex.exp ((H.angle q : ℂ) * Complex.I)
  set e' := Complex.exp ((H.angle q' : ℂ) * Complex.I)
  set φ : ℝ → ℝ := fun u => ‖z u / (‖z u‖ : ℂ) - e‖
  have hval : ∀ u ∈ K, ∀ p, f u = rayPoint H p ‖H.endChart (f u)‖ →
      z u / (‖z u‖ : ℂ) = Complex.exp ((H.angle p : ℂ) * Complex.I) := fun u hu p hp => by
    have hn := norm_pos_iff.2 (hz u hu)
    have hlt : ‖z u‖ < 1 :=
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source (hsrc u hu))
    have h1 := congrArg H.endChart hp
    rw [(rayPoint_spec H p ⟨hn, hlt⟩).2.2.1] at h1
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 hn.ne'), mul_comm]
    exact h1
  have hφc : ContinuousOn φ K := by
    have hzc : ContinuousOn z K := H.endChart.continuousOn.comp hf hsrc
    exact ((hzc.div (Complex.continuous_ofReal.comp_continuousOn hzc.norm) fun u hu =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hz u hu))).sub continuousOn_const).norm
  have hd : 0 < ‖e' - e‖ := norm_pos_iff.2 (sub_ne_zero.2 fun he => htq ((h t ht).resolve_right
    fun h' => htq (h'.trans
      (congrArg (fun v => H.endChart.symm ((‖H.endChart (f t)‖ : ℂ) * v)) he))))
  have h0 : φ t' = 0 := by
    simp only [φ, hval t' ht' q ((h t' ht').resolve_right htq'), e, sub_self, norm_zero]
  have h1 : φ t = ‖e' - e‖ := by
    simp only [φ, hval t ht q' ((h t ht).resolve_left htq)]
    rfl
  obtain ⟨u, hu, hu'⟩ := hK.intermediate_value ht' ht hφc
    (show ‖e' - e‖ / 2 ∈ Icc (φ t') (φ t) by rw [h0, h1]; constructor <;> linarith)
  rcases h u hu with h' | h' <;>
    simp only [φ, hval u hu _ h', e, e', sub_self, norm_zero] at hu' <;> linarith

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge low up P
    pt c w)

include hγ hZ h in
/-- **The chart at the extra point in the end chart**: near the centre its half axes go to the
rays of the ends, in counterclockwise order, it preserves orientation, and its quarters go
between the rays. -/
theorem exists_rays : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    (∀ z ∈ ball (0 : ℂ) ρ, ((c p₀).symm z : H.Surface) ∈ H.endChart.source) ∧
    (∀ j : ZMod 4, ∀ r ∈ Ioo 0 ρ, ∃ s ∈ Ioo (0 : ℝ) 1,
      ((c p₀).symm (r * Complex.I ^ j.val) : H.Surface) = rayPoint H (endRay j) s) ∧
    IsOrientationPreservingAt (fun z => H.endChart ((c p₀).symm z : H.Surface)) 0 ∧
    ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 → z.im ≠ 0 → ∃ r ∈ Ioo (0 : ℝ) 1, ∃ θ,
      ((c p₀).symm z : H.Surface) = chartPolar H r θ ∧
        (0 < z.re → 0 < z.im → θ ∈ Ioo (H.angle 0) (H.angle 3 + 2 * π)) ∧
        (z.re < 0 → 0 < z.im → θ ∈ Ioo (H.angle 3 + 2 * π) (H.angle 2 + 2 * π)) ∧
        (z.re < 0 → z.im < 0 → θ ∈ Ioo (H.angle 2 + 2 * π) (H.angle 1 + 2 * π)) ∧
        (0 < z.re → z.im < 0 → θ ∈ Ioo (H.angle 1 + 2 * π) (H.angle 0 + 2 * π)) := by
  obtain ⟨hdc, hdi, hd0⟩ := CodeDomain.disc_spec h p₀
  set D : ℂ → H.Surface := fun z => ((c p₀).symm z : H.Surface) with hD
  have hpu : D 0 = H.puncture := hd0.trans (h.1.2.1.trans (hγ 0).2.2.1)
  -- a small disc inside the chart at the puncture
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1
    ((hdc.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds
      (H.endChart.open_source.mem_nhds (show D 0 ∈ _ from hpu ▸ H.endChart_spec.1)))
  set ρ := min ε 1
  have hρ : 0 < ρ := lt_min hε one_pos
  have hρ1 : ball (0 : ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hsrc : ∀ z ∈ ball (0 : ℂ) ρ, D z ∈ H.endChart.source := fun z hz =>
    hεs (ball_subset_ball (min_le_left _ _) hz)
  have hneD : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → D z ≠ H.puncture := fun z hz hz0 e =>
    hz0 (hdi (hρ1 hz) (mem_ball_self one_pos) (e.trans hpu.symm))
  have hball : ∀ {r : ℝ}, r ∈ Ioo (-ρ) ρ → ∀ {v : ℂ}, ‖v‖ = 1 → (r : ℂ) * v ∈ ball (0 : ℂ) ρ :=
    fun {r} hr {v} hv => by
      rw [mem_ball_zero_iff, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hr.1, hr.2⟩
  -- the axis of each loop lies on its two rays
  have haxis : ∀ (s : Fin 2), ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 →
      ((if s = 0 then z.im else z.re) = 0 ↔
        D z = rayPoint H (backEnd s) ‖H.endChart (D z)‖ ∨
          D z = rayPoint H (frontEnd s) ‖H.endChart (D z)‖) := by
    intro s z hz hz0
    have hax : D z ∈ range (γ s) ↔ (if s = 0 then z.im else z.re) = 0 := by
      obtain ⟨h1, h2, -⟩ := (h.2.2.1 p₀).2.2 z (hρ1 hz)
      fin_cases s
      · simpa using h1
      · simpa using h2
    rw [← hax, (hγ s).2.1]
    constructor
    · intro hm
      obtain ⟨q, hq, -, e⟩ := exists_rayPoint H hm (hsrc z hz) (hneD z hz hz0)
      rcases eq_backEnd_or_frontEnd hZ hq with rfl | rfl
      exacts [.inl e, .inr e]
    · have hn : ‖H.endChart (D z)‖ ∈ Ioo (0 : ℝ) 1 :=
        ⟨norm_pos_iff.2 (chart_ne_zero H (hsrc z hz) (hneD z hz hz0)),
          mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source (hsrc z hz))⟩
      rintro (e | e) <;> rw [e]
      exacts [(rayPoint_spec H _ hn).2.2.2, hZ s ▸ (rayPoint_spec H _ hn).2.2.2]
  -- each half axis is on one ray
  set v : Fin 2 → ℂ := ![1, Complex.I] with hv
  have hv1 : ∀ s, ‖v s‖ = 1 := fun s => by fin_cases s <;> simp [hv]
  have hv0 : ∀ s, (if s = 0 then (v s).im else (v s).re) = 0 := fun s => by
    fin_cases s <;> simp [hv]
  have hvne : ∀ s (r : ℝ), r ≠ 0 → (r : ℂ) * v s ≠ 0 := fun s r hr =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr) (norm_ne_zero_iff.1 (by rw [hv1]; norm_num))
  have hon : ∀ s, ∀ r ∈ Ioo (-ρ) ρ, r ≠ 0 →
      D (r * v s) = rayPoint H (backEnd s) ‖H.endChart (D (r * v s))‖ ∨
        D (r * v s) = rayPoint H (frontEnd s) ‖H.endChart (D (r * v s))‖ := fun s r hr hr0 => by
    refine (haxis s _ (hball hr (hv1 s)) (hvne s r hr0)).1 ?_
    have := hv0 s
    fin_cases s <;> simp [hv] at this ⊢
  have hcont : ∀ s, ContinuousOn (fun r : ℝ => D (r * v s)) (Ioo (-ρ) ρ) := fun s =>
    hdc.comp (by fun_prop) fun r hr => hρ1 (hball hr (hv1 s))
  have hhalf : ∀ s (K : Set ℝ), IsPreconnected K → K ⊆ Ioo (-ρ) ρ → (0 : ℝ) ∉ K →
      (∀ r ∈ K, D (r * v s) = rayPoint H (backEnd s) ‖H.endChart (D (r * v s))‖) ∨
        ∀ r ∈ K, D (r * v s) = rayPoint H (frontEnd s) ‖H.endChart (D (r * v s))‖ :=
    fun s K hK hKs hK0 => exists_ray_of_isPreconnected hK ((hcont s).mono hKs)
      (fun r hr => hsrc _ (hball (hKs hr) (hv1 s)))
      (fun r hr => hneD _ (hball (hKs hr) (hv1 s)) (hvne s r fun e => hK0 (e ▸ hr)))
      fun r hr => hon s r (hKs hr) fun e => hK0 (e ▸ hr)
  -- the positive half follows the loop backwards
  obtain ⟨ε₀, hε₀, hclause⟩ := h.2.2.2.1
  have hsub : Ioo 0 ρ ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo_left (by linarith)
  have hsub' : Ioo (-ρ) 0 ⊆ Ioo (-ρ) ρ := Ioo_subset_Ioo_right hρ.le
  have hpos : ∀ s, ∀ r ∈ Ioo 0 ρ,
      D (r * v s) = rayPoint H (backEnd s) ‖H.endChart (D (r * v s))‖ := by
    intro s
    have hO : IsOpen (D '' ball 0 ρ) := by
      rw [hD, ← image_image (g := Subtype.val)]
      exact isOpen_univ.isOpenMap_subtype_val _
        ((c p₀).isOpen_image_symm_of_subset_target isOpen_ball ((h.2.2.1 p₀).1 ▸ hρ1))
    have htend : Tendsto (fun t : ℝ => γ s (Circle.exp (2 * π * -t))) (𝓝[>] 0) (𝓝 (D 0)) := by
      have hc : Continuous fun t : ℝ => γ s (Circle.exp (2 * π * -t)) :=
        (hγ s).1.continuous.comp (by fun_prop)
      exact (hc.tendsto' 0 (D 0) (by simp [hpu, (hγ s).2.2.1])).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨r', hr', hrr⟩, ⟨z, hz, hzD⟩, ht⟩ := ((hγ s).2.2.2.and
      ((htend.eventually (hO.mem_nhds ⟨0, mem_ball_self hρ, rfl⟩)).and
        (Ioo_mem_nhdsGT hε₀))).exists
    obtain ⟨hc0, hc1⟩ := hclause t ht
    obtain ⟨r, hr, hrD⟩ : ∃ r ∈ Ioo (0 : ℝ) 1,
        γ s (Circle.exp (2 * π * -t)) = D (r * v s) := by
      fin_cases s
      · obtain ⟨r, hr, e⟩ := hc0; exact ⟨r, hr, by simpa [hv] using e⟩
      · obtain ⟨r, hr, e⟩ := hc1; exact ⟨r, hr, by simpa [hv] using e⟩
    have hrb : (r : ℂ) * v s ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, hv1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hrz : (r : ℂ) * v s = z := hdi hrb (hρ1 hz) (hrD.symm.trans hzD.symm)
    have hrρ : r ∈ Ioo 0 ρ := ⟨hr.1, by
      have := mem_ball_zero_iff.1 (hrz ▸ hz)
      rwa [norm_mul, hv1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at this⟩
    refine (hhalf s _ isPreconnected_Ioo hsub fun e => e.1.false).resolve_right fun hf => ?_
    have e1 := hf r hrρ
    rw [← hrD, hrr] at e1
    refine absurd (rayPoint_injective H (q := backEnd s) hr' ?_ e1).1
      ((by decide : ∀ s, backEnd s ≠ frontEnd s) s)
    have hs := (rayPoint_spec H (backEnd s) hr').1
    exact ⟨norm_pos_iff.2 (chart_ne_zero H hs (rayPoint_spec H (backEnd s) hr').2.1),
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)⟩
  -- the negative half leaves by the other end
  have hneg : ∀ s, ∀ r ∈ Ioo (-ρ) 0,
      D (r * v s) = rayPoint H (frontEnd s) ‖H.endChart (D (r * v s))‖ := by
    intro s
    refine (hhalf s _ isPreconnected_Ioo hsub' fun e => e.2.false).resolve_left fun hb => ?_
    set n : ℝ → ℝ := fun r => ‖H.endChart (D (r * v s))‖
    have hnc : ContinuousOn n (Ioo (-ρ) ρ) :=
      (H.endChart.continuousOn.comp (hcont s) fun r hr => hsrc _ (hball hr (hv1 s))).norm
    have hn0 : n 0 = 0 := by simp [n, hpu, H.endChart_spec.2.1]
    have hnp : ∀ r ∈ Ioo (-ρ) ρ, r ≠ 0 → 0 < n r := fun r hr hr0 =>
      norm_pos_iff.2 (chart_ne_zero H (hsrc _ (hball hr (hv1 s)))
        (hneD _ (hball hr (hv1 s)) (hvne s r hr0)))
    have hsame : ∀ r₁ ∈ Ioo 0 ρ, ∀ r₂ ∈ Ioo (-ρ) 0, n r₁ ≠ n r₂ := fun r₁ h₁ r₂ h₂ e => by
      have h12 : D (r₁ * v s) = D (r₂ * v s) := by
        rw [hpos s r₁ h₁, hb r₂ h₂]
        exact congrArg _ e
      have := hdi (hρ1 (hball (hsub h₁) (hv1 s))) (hρ1 (hball (hsub' h₂) (hv1 s))) h12
      have := mul_right_cancel₀ (norm_ne_zero_iff.1 (by rw [hv1]; norm_num)) this
      linarith [Complex.ofReal_injective this, h₁.1, h₂.2]
    have ha : ρ / 2 ∈ Ioo 0 ρ := ⟨by linarith, by linarith⟩
    have hb' : -(ρ / 2) ∈ Ioo (-ρ) 0 := ⟨by linarith, by linarith⟩
    rcases le_or_gt (n (ρ / 2)) (n (-(ρ / 2))) with hle | hlt
    · obtain ⟨r, hr, e⟩ := intermediate_value_Icc' (show -(ρ / 2) ≤ 0 by linarith)
        (hnc.mono (Icc_subset_Ioo (by linarith) (by linarith)))
        (show n (ρ / 2) ∈ Icc (n 0) (n (-(ρ / 2))) from
          ⟨by rw [hn0]; exact (hnp _ (hsub ha) ha.1.ne').le, hle⟩)
      have hr0 : r ≠ 0 := fun h' => (hnp _ (hsub ha) ha.1.ne').ne' (by rw [← e, h', hn0])
      exact hsame _ ha r ⟨by linarith [hr.1], lt_of_le_of_ne hr.2 hr0⟩ e.symm
    · obtain ⟨r, hr, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ ρ / 2 by linarith)
        (hnc.mono (Icc_subset_Ioo (by linarith) (by linarith)))
        (show n (-(ρ / 2)) ∈ Icc (n 0) (n (ρ / 2)) from
          ⟨by rw [hn0]; exact (hnp _ (hsub' hb') hb'.2.ne).le, hlt.le⟩)
      have hr0 : r ≠ 0 := fun h' => (hnp _ (hsub' hb') hb'.2.ne).ne' (by rw [← e, h', hn0])
      exact hsame r ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), by linarith [hr.2]⟩ _ hb' e
  -- read in the coordinate
  set T : ℂ → ℂ := fun z => H.endChart (D z) with hT
  have hTc : ContinuousOn T (ball 0 ρ) := H.endChart.continuousOn.comp (hdc.mono hρ1) hsrc
  have hn : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ‖T z‖ ∈ Ioo (0 : ℝ) 1 := fun z hz hz0 =>
    ⟨norm_pos_iff.2 (chart_ne_zero H (hsrc z hz) (hneD z hz hz0)),
      mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source (hsrc z hz))⟩
  have hpol : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ∀ q (θ : ℝ),
      Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((H.angle q : ℂ) * Complex.I) →
      (D z = rayPoint H q ‖T z‖ ↔ T z = (‖T z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro z hz hz0 q θ he
    constructor
    · intro e
      rw [he, ← (rayPoint_spec H q (hn z hz hz0)).2.2.1, ← e]
    · intro e
      rw [he] at e
      rw [rayPoint, ← e, hT, H.endChart.left_inv (hsrc z hz)]
  have hper : ∀ x : ℝ, Complex.exp (((x + 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := fun x => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hanti := H.angle_spec.1
  have h10 : H.angle 1 < H.angle 0 := hanti (by decide)
  have h21 : H.angle 2 < H.angle 1 := hanti (by decide)
  have h32 : H.angle 3 < H.angle 2 := hanti (by decide)
  have h03 : H.angle 0 < H.angle 3 + 2 * π := by
    linarith [(H.angle_spec.2 3).1, (H.angle_spec.2 0).2]
  have hray : ∀ s, ∀ r ∈ Ioo 0 ρ,
      D (r * v s) = rayPoint H (backEnd s) ‖T (r * v s)‖ ∧
        D (-((r : ℂ) * v s)) = rayPoint H (frontEnd s) ‖T (-((r : ℂ) * v s))‖ := fun s r hr => by
    refine ⟨hpos s r hr, ?_⟩
    have := hneg s (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simpa [T] using this
  obtain ⟨hor, hquad⟩ := isOrientationPreservingAt_of_rays hρ h03
    (by linarith : H.angle 3 + 2 * π < H.angle 2 + 2 * π)
    (by linarith : H.angle 2 + 2 * π < H.angle 1 + 2 * π) (by linarith) hTc
    (by simp [T, hpu, H.endChart_spec.2.1]) (fun z hz hz0 => norm_pos_iff.1 (hn z hz hz0).1)
    (fun r hr => by
      have hb : ∀ s, (r : ℂ) * v s ∈ ball (0 : ℂ) ρ ∧ -((r : ℂ) * v s) ∈ ball (0 : ℂ) ρ :=
        fun s => ⟨hball (hsub hr) (hv1 s), by
          simpa using hball (hsub hr) (hv1 s)⟩
      have h0 := hray 0 r hr
      have h1 := hray 1 r hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [hv] using (hpol _ (hb 0).1 (hvne 0 r hr.1.ne') 0 (H.angle 0) rfl).1 h0.1
      · simpa [hv] using (hpol _ (hb 1).1 (hvne 1 r hr.1.ne') 3 _ (hper _)).1 h1.1
      · simpa [hv] using
          (hpol _ (hb 0).2 (neg_ne_zero.2 (hvne 0 r hr.1.ne')) 2 _ (hper _)).1 h0.2
      · simpa [hv] using
          (hpol _ (hb 1).2 (neg_ne_zero.2 (hvne 1 r hr.1.ne')) 1 _ (hper _)).1 h1.2)
    (fun z hz hh => by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      exact (haxis 1 z hz hz0).2 (hh.imp (hpol z hz hz0 3 _ (hper _)).2
        (hpol z hz hz0 1 _ (hper _)).2))
    (fun z hz hh => by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp
      exact (haxis 0 z hz hz0).2 (hh.imp (hpol z hz hz0 0 _ rfl).2
        (hpol z hz hz0 2 _ (hper _)).2))
  refine ⟨ρ, hρ, min_le_right _ _, hsrc, fun j r hr => ?_, hor, fun z hz h1 h2 => ?_⟩
  · have hr' : ∀ s, (r : ℂ) * v s ∈ ball (0 : ℂ) ρ ∧ -((r : ℂ) * v s) ∈ ball (0 : ℂ) ρ :=
      fun s => ⟨hball (hsub hr) (hv1 s), by simpa using hball (hsub hr) (hv1 s)⟩
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · exact ⟨_, hn _ (hr' 0).1 (hvne 0 r hr.1.ne'), by
        simpa [hv, endRay, backEnd] using (hray 0 r hr).1⟩
    · exact ⟨_, hn _ (hr' 1).1 (hvne 1 r hr.1.ne'), by
        simpa [hv, endRay, backEnd, show (1 : ZMod 4).val = 1 from rfl] using (hray 1 r hr).1⟩
    · exact ⟨_, hn _ (hr' 0).2 (neg_ne_zero.2 (hvne 0 r hr.1.ne')), by
        simpa [hv, endRay, frontEnd, show (2 : ZMod 4).val = 2 from rfl] using (hray 0 r hr).2⟩
    · exact ⟨_, hn _ (hr' 1).2 (neg_ne_zero.2 (hvne 1 r hr.1.ne')), by
        simpa [hv, endRay, frontEnd, show (3 : ZMod 4).val = 3 from rfl, pow_succ] using
          (hray 1 r hr).2⟩
  · obtain ⟨θ, e, hθ⟩ := hquad z hz h1 h2
    have hz0 : z ≠ 0 := fun e => h1 (by simp [e])
    refine ⟨_, hn z hz hz0, θ, ?_, hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2⟩
    rw [chartPolar, ← e]
    exact (H.endChart.left_inv (hsrc z hz)).symm

include hγ hZ h in
/-- **All charts of the code induce the complex orientation.** -/
theorem localSign_chart_eq_one (p : Fin m) :
    Complex.localSign (fun z => chartAt ℂ (pt p) ((c p).symm z : H.Surface)) 0 = 1 := by
  have hmem : ∀ q, ((c q).symm 0 : H.Surface) ∈ (chartAt ℂ (pt q)).source := fun q =>
    (CodeDomain.disc_spec h q).2.2.symm ▸ mem_chart_source ℂ _
  rw [CodeOrientation.localSign_eq_of_areCoherentlyOriented (χ := fun q => chartAt ℂ (pt q))
    h.2.2.2.2.1 (fun q => CodeOrientation.isPositive_chartAt _) hmem p p₀]
  obtain ⟨hc, hi, h0⟩ := CodeDomain.disc_spec h p₀
  obtain ⟨ρ, hρ, -, hsrc, -, hor, -⟩ := exists_rays hγ hZ h
  refine (CodeOrientation.localSign_chart_eq one_pos hc hi
    (CodeDomain.isPositive_of_mem_maximalAtlas (endChart_mem_maximalAtlas H))
    (CodeOrientation.isPositive_chartAt _) (hsrc 0 (mem_ball_self hρ)) (hmem p₀)).trans ?_
  exact if_pos hor

end FloerTheory.BorderedUniqueness

end

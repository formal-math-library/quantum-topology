/-
Positive domains of a coded diagram as functions on the corners of the code.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode
import Canon.Lemmas.BorderedFloer.Gluing.Neck
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors
import Canon.Lemmas.FloerAnalysis.HAT.CrossingSign

/-!
# Positive domains on a code

A code of an analytic bordered diagram, whose chart at the puncture turns the end chart, has
charts that induce the complex orientation.  So the values of a positive domain at the corners
form a non-negative function, constant on the circuits, zero at the marked corners and with the
jumps of the two ends at the crossings, and they determine the values in the sectors at the
puncture.

## Main results

* `FloerTheory.BorderedUniqueness.CodeDomain.exists_cornerFunction`: the function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.CodeGluing
open FloerTheory.BorderedPairing

noncomputable section

namespace FloerTheory.BorderedUniqueness.CodeDomain

/-- A chart of the maximal atlas of a Riemann surface is positive. -/
theorem isPositive_of_mem_maximalAtlas {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {χ : OpenPartialHomeomorph S ℂ}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) : Cells.IsPositive χ := by
  intro y hy
  have hd := ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas y) hχ
    (mem_chart_source ℂ y) hy
  exact ⟨_, hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ,
    Cells.area_mul_pos (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas y) hχ
      (mem_chart_source ℂ y) hy)⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {L : AnalyticBorderedDiagram Z} {m g : ℕ}
  {a : Fin g → Circle → L.Surface} {b : Fin (g + 1) → Circle → L.Surface}
  {l : Fin 2 → Circle → L.Surface} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → L.Surface} {c : Fin m → OpenPartialHomeomorph (univ : Set L.Surface) ℂ}
  {w : L.Surface}
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)

include h in
/-- Every chart of the code is an embedded disc with centre its crossing. -/
theorem disc_spec (p : Fin m) :
    ContinuousOn (fun z => ((c p).symm z : L.Surface)) (ball 0 1) ∧
      InjOn (fun z => ((c p).symm z : L.Surface)) (ball 0 1) ∧
      ((c p).symm 0 : L.Surface) = pt p := by
  obtain ⟨htgt, h0, -⟩ := h.2.2.1 p
  refine ⟨?_, ?_, h0⟩
  · rw [← htgt]
    exact continuous_subtype_val.comp_continuousOn (c p).continuousOn_symm
  · rw [← htgt]
    exact Subtype.val_injective.comp_injOn (c p).symm.injOn

variable {u : ℂ} (hu : u ≠ 0)
  (hend : ∀ᶠ z in 𝓝 (0 : ℂ), ((c p₀).symm z : L.Surface) = L.endChart.symm (u * z))

include h hend in
/-- The extra point is the puncture. -/
theorem pt_eq_puncture : pt p₀ = L.puncture := by
  rw [← (disc_spec h p₀).2.2, hend.self_of_nhds, mul_zero]
  conv_rhs => rw [← L.endChart.left_inv L.endChart_spec.1, L.endChart_spec.2.1]

include h hu hend in
/-- **The charts of the code induce the complex orientation.** -/
theorem localSign_eq_one (p : Fin m) :
    Complex.localSign (fun z => chartAt ℂ (pt p) ((c p).symm z : L.Surface)) 0 = 1 := by
  have hmem : ∀ q, ((c q).symm 0 : L.Surface) ∈ (chartAt ℂ (pt q)).source := fun q =>
    (disc_spec h q).2.2.symm ▸ mem_chart_source ℂ _
  rw [CodeOrientation.localSign_eq_of_areCoherentlyOriented (χ := fun q => chartAt ℂ (pt q))
    h.2.2.2.2.1 (fun q => CodeOrientation.isPositive_chartAt _) hmem p p₀]
  obtain ⟨hc, hi, h0⟩ := disc_spec h p₀
  have hsrc : ((c p₀).symm 0 : L.Surface) ∈ L.endChart.source := by
    rw [h0, pt_eq_puncture h hend]
    exact L.endChart_spec.1
  refine (CodeOrientation.localSign_chart_eq one_pos hc hi
    (isPositive_of_mem_maximalAtlas (Gluing.endChart_mem_maximalAtlas L))
    (CodeOrientation.isPositive_chartAt _) hsrc (hmem p₀)).trans ?_
  have hlin : HasDerivAt (fun z : ℂ => u * z) u 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul u
  refine (Complex.localSign_congr (g' := fun z : ℂ => u * z) ?_).trans ?_
  swap
  · exact Complex.localSign_eq_one_of_hasFDerivAt (hlin.hasFDerivAt.restrictScalars ℝ)
      (Eventually.of_forall fun y => (continuous_const.mul continuous_id).continuousAt)
      (CodeOrientation.area_eq_det _ ▸ Cells.area_mul_pos hu)
  · have hball : ∀ᶠ z in 𝓝 (0 : ℂ), u * z ∈ L.endChart.target := by
      refine ((continuous_const.mul continuous_id).continuousAt).preimage_mem_nhds
        (L.endChart.open_target.mem_nhds ?_)
      simp [L.endChart_spec.2.2.1]
    filter_upwards [hend, hball] with z hz hz'
    rw [Function.comp_apply, hz, L.endChart.right_inv hz']

variable (hA : (⋃ i, range (a i)) ∪ ⋃ s, range (l s) = L.alphaSet)
  (hB : ⋃ j, range (b j) = L.betaSet)
include h hA hB

/-- The chart at a crossing is a crossing chart of the diagram. -/
theorem isCrossingChart {p : Fin m} (hp : p ≠ p₀) :
    IsCrossingChart univ L.alphaSet L.betaSet (pt p) (c p) := by
  obtain ⟨htgt, h0, hax⟩ := h.2.2.1 p
  refine ⟨htgt, h0, fun z hz => ?_⟩
  obtain ⟨h1, h2, -⟩ := hax z hz
  rw [if_neg hp, hA] at h1
  rw [if_neg hp, hB] at h2
  exact ⟨h1, h2⟩

/-- The corners are off the curves. -/
theorem cornerSet_subset (d : Fin m × ZMod 4) :
    cornerSet (c d.1) d.2 ⊆ (L.alphaSet ∪ L.betaSet)ᶜ := fun q hq => by
  have := (cornerSet_subset_diff h d hq).2
  rwa [hA, hB] at this

include hu hend in
/-- At a crossing the alternating sum in the chart of the code is that of a positive chart. -/
theorem alternatingSum_eq {n : L.Surface → ℤ}
    (hn : ∀ q ∉ L.alphaSet ∪ L.betaSet,
      ∀ q' ∈ connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ q, n q' = n q)
    {p : Fin m} (hp : p ≠ p₀) {Ψ : OpenPartialHomeomorph L.Surface ℂ}
    (hΨ : IsStraightening 1 (pt p) Ψ)
    (hax : ∀ q ∈ Ψ.source, (q ∈ L.alphaSet ↔ (Ψ q).im = 0) ∧ (q ∈ L.betaSet ↔ (Ψ q).re = 0)) :
    CornerChart.alternatingSum n (c p) = CornerChart.alternatingSum n (CornerChart.onUniv Ψ) :=
  CodeOrientation.alternatingSum_eq_of_localSign hn (isCrossingChart h hA hB hp)
    (localSign_eq_one h hu hend p) hΨ hax

variable {x y : L.Generator} {n : L.Surface → ℤ} (hn : Boundedness.IsPositiveDomain L x y n)
  (hbase : L.baseRay ⊆ region univ (L.alphaSet ∪ L.betaSet) w)

include hu hend hn hbase in
/-- **The values of a positive domain at the corners.** -/
theorem exists_cornerFunction :
    ∃ N : Fin m × ZMod 4 → ℤ, (∀ d, N (faceNext edge d) = N d) ∧ (∀ d, 0 ≤ N d) ∧
      (∀ d ∈ P, N d = 0) ∧
      (∀ p, p ≠ p₀ → N (p, 0) - N (p, 1) + N (p, 2) - N (p, 3) =
        x.1.indicator 1 (pt p) - y.1.indicator 1 (pt p)) ∧
      ((∀ j, N (p₀, j) = 0) → ∀ j, n (L.sectorPoint j) = 0) := by
  classical
  set N : Fin m × ZMod 4 → ℤ := fun d => n (quadrantPoint (c d.1) d.2)
  have hoff := cornerSet_subset h hA hB
  have hmid : ∀ d : Fin m × ZMod 4, quadrantPoint (c d.1) d.2 ∈ cornerSet (c d.1) d.2 :=
    fun d => ⟨_, CornerChart.middle_mem_sector d.2, rfl⟩
  have hconst : ∀ (d : Fin m × ZMod 4), ∀ q ∈ cornerSet (c d.1) d.2, n q = N d := fun d q hq =>
    hn.eq_on_regions _ (hoff d (hmid d)) _
      ((isPreconnected_cornerSet h d).subset_connectedComponentIn (hmid d) (hoff d) hq)
  refine ⟨N, fun d => ?_, fun d => hn.nonneg _ (hoff d (hmid d)), fun d hd => ?_, fun p hp => ?_,
    fun hz j => ?_⟩
  · obtain ⟨-, -, H, hH, -, -, -, -, -, hs⟩ := h.2.2.2.2.2.1 d
    obtain ⟨h₀, h₁, hin⟩ := hs 1 ⟨one_pos, le_rfl⟩
    have hK : IsPreconnected ((fun t => H t 1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ (hH.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
    have hsub : (fun t => H t 1) '' Icc 0 1 ⊆ (L.alphaSet ∪ L.betaSet)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      have := (hin t ht).2
      rwa [hA, hB] at this
    rw [← hconst _ _ h₁, ← hconst _ _ h₀]
    exact hn.eq_on_regions _ (hoff d h₀) _ (hK.subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ hsub ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
  · obtain ⟨q, hq⟩ : L.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hr := hbase hq
    rw [region, ← compl_eq_univ_sdiff] at hr
    have hm : quadrantPoint (c d.1) d.2 ∈ connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ w := by
      have := (h.2.2.2.2.2.2.2 d).1 hd (hmid d)
      rwa [region, hA, hB, ← compl_eq_univ_sdiff] at this
    have hw : w ∈ (L.alphaSet ∪ L.betaSet)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hr⟩
    show n _ = 0
    rw [hn.eq_on_regions w hw _ hm, ← hn.eq_on_regions w hw _ hr]
    exact hn.baseRay q hq
  · have hpt : pt p ∈ L.alphaSet ∩ L.betaSet := by
      obtain ⟨hinj, hp₀, -, hr⟩ := h.1
      rcases (hr (pt p)).1 ⟨p, rfl⟩ with e | e
      · exact absurd (hinj (e.trans hp₀.symm)) hp
      · rwa [hA, hB] at e
    obtain ⟨Ψ, hΨ, hax, hj⟩ := hn.corners _ hpt
    rw [← hj, ← alternatingSum_eq h hu hend hA hB hn.eq_on_regions hp hΨ hax]
    rfl
  · obtain ⟨θ, -, hθ, -⟩ := exists_inSector_sectorPoint L j
    obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff_ball.1
      (hend.and (ball_mem_nhds (0 : ℂ) one_pos))
    set r := min (1 / 2) (ε * ‖u‖ / 2)
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) / u
    have hz' : z ∈ ball (0 : ℂ) ε := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_iff₀ hun]
      linarith [min_le_right (1 / 2 : ℝ) (ε * ‖u‖ / 2), mul_pos hε hun]
    obtain ⟨hze, hzb⟩ := hev z hz'
    obtain ⟨hoffp, hval⟩ := apply_inSector L hn.eq_on_regions (r := r)
      ⟨hr0, (min_le_left _ _).trans_lt (by norm_num)⟩ hθ
    rw [← hval]
    have heq : L.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((c p₀).symm z : L.Surface) := by
      rw [hze, mul_div_cancel₀ _ hu]
    rw [heq] at hoffp ⊢
    obtain ⟨h1, h2, -⟩ := (h.2.2.1 p₀).2.2 z hzb
    rw [if_pos rfl] at h1 h2
    have hno : ∀ s, ((c p₀).symm z : L.Surface) ∉ range (l s) := fun s hs =>
      hoffp (.inl (hA ▸ .inr (mem_iUnion.2 ⟨s, hs⟩)))
    obtain ⟨i, hi⟩ := exists_mem_sector (mem_ball_zero_iff.1 hzb)
      (fun e => hno 1 (h2.2 e)) (fun e => hno 0 (h1.2 e))
    rw [hconst (p₀, i) _ ⟨z, hi, rfl⟩]
    exact hz i

end FloerTheory.BorderedUniqueness.CodeDomain

end

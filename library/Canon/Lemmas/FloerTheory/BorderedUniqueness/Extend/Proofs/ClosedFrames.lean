/-
The frames at the crossings of the diagram closed by the peripheral circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Carried
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Edges

/-!
# The frames at the crossings of the closed diagram

At a crossing of the bordered diagram the chart of a code agrees with the frame up to a half turn.
So does at a crossing of the collar the chart along the radii and the circle: of its half axes the
first runs inwards along the ray, the second clockwise along the circle.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_codeShift`: at a crossing of a code.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_rimShift`: at a crossing of the collar.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y]
  {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {ε : ℝ} {w : Y}
  (h : IsClosing H ε ι w)
include h

/-- **The frame at a crossing of a code**, with a point of each quarter away from the puncture. -/
theorem IsClosing.exists_codeShift {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {m : ℕ}
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
    {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
    {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {v : H.Surface}
    (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
    {p : Fin m} (hp : p ≠ p₀) (x : (FarFloer.Based.Cells.cellPair (closedDiagram h)).Crossing)
    (hx : x.1 = closingMap ι (pt p)) :
    ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧
      (∀ j : ZMod 4, ∀ᶠ y in 𝓝 (pt p), ∀ r ∈ Ioo (0 : ℝ) 1,
        y = ((c p).symm (r * Complex.I ^ j.val) : H.Surface) →
          closingMap ι y ∈
            (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, j + t) '' Ioo 0 1) ∧
      ∀ j : ZMod 4, ∃ y ∈ cornerComponent c (p, j),
        y ∉ H.endChart.symm '' closedBall 0 (5 / 8) ∧ y ∈ (closingMap ι).source ∧
          closingMap ι y ∈
            (FarFloer.Based.Cells.cellPair (closedDiagram h)).quarter (x, j + t) := by
  have hγ' := isLoopPairAt_iff.2 hγ
  have hZ : ∀ s, torusCircle.matching (frontEnd s) = torusCircle.matching (backEnd s) := by decide
  obtain ⟨hA, hB⟩ := curves_eq hγ' hZ hcode
  have hcl : ∀ {r : ℝ}, r < 1 → IsOpen (H.endChart.symm '' closedBall 0 r)ᶜ := fun hr =>
    ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono fun z hz => mem_endChart_target H
        ((mem_closedBall_zero_iff.1 hz).trans_lt hr))).isClosed.isOpen_compl
  obtain ⟨hm, hs, hsrc⟩ := h.pt_mem hγ hcode hp
  set O := (closingMap ι).source ∩ (H.endChart.symm '' closedBall 0 (5 / 8))ᶜ
  have hO : ∀ y ∈ O, y ∉ H.endChart.symm '' closedBall 0 (1 / 3) ∧ y ∉ range (halfCircle H) :=
    fun y hy => ⟨fun h' => hy.2 (image_mono (closedBall_subset_closedBall (by norm_num)) h'),
      fun ⟨u, hu⟩ => hy.2 (hu ▸ ⟨_, mem_closedBall_zero_iff.2
        ((Nice.norm_half u).trans_le (by norm_num)), rfl⟩)⟩
  obtain ⟨hmd, hmd'⟩ := h.mdifferentiable_closingMap
  obtain ⟨t, ht, hev, hq⟩ := exists_carried (closingMap ι) hmd hmd'
    (P := FarFloer.Based.Cells.cellPair (closedDiagram h)) (A := H.alphaSet) (B := H.betaSet)
    ((closingMap ι).open_source.inter (hcl (by norm_num))) inter_subset_left
    (fun y hy => h.closingMap_mem_lower_iff hy.1 (hO y hy).1)
    (fun y hy => (h.closingMap_mem_upper_iff hy.1).trans (or_iff_left (hO y hy).2))
    ⟨hsrc, notMem_disc H hs (closedBall_subset_ball (by norm_num))⟩
    (CodeDomain.isCrossingChart hcode hA hB hp) (localSign_chart_eq_one hγ' hZ hcode p) x hx
  refine ⟨t, ht, hev, fun j => ?_⟩
  obtain ⟨z, hz, ⟨hzs, hzd⟩, hzq⟩ := hq j
  exact ⟨_, cornerSet_subset_cornerComponent hγ' hZ hcode (p, j) ⟨z, hz, rfl⟩, hzd, hzs, hzq⟩

/-- **The frame at a crossing of the collar**, with a point of each quarter: the half axes `0`,
`1`, `2`, `3` run inwards, clockwise, outwards and counterclockwise. -/
theorem IsClosing.exists_rimShift (q : Fin (4 * 1))
    (x : (FarFloer.Based.Cells.cellPair (closedDiagram h)).Crossing)
    (hx : x.1 = closingMap ι (rayPoint H q (1 / 2))) :
    ∃ t : ZMod 4, (t = 0 ∨ t = 2) ∧
      (∃ η > 0,
        (∀ s ∈ Ioo (1 / 2 - η : ℝ) (1 / 2), closingMap ι (rayPoint H q s) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 0 + t) '' Ioo 0 1) ∧
        (∀ τ ∈ Ioo (0 : ℝ) η, closingMap ι (halfCircle H (Circle.exp (H.angle q - τ))) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 1 + t) '' Ioo 0 1) ∧
        (∀ s ∈ Ioo (1 / 2 : ℝ) (1 / 2 + η), closingMap ι (rayPoint H q s) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 2 + t) '' Ioo 0 1) ∧
        ∀ τ ∈ Ioo (0 : ℝ) η, closingMap ι (halfCircle H (Circle.exp (H.angle q + τ))) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 3 + t) '' Ioo 0 1) ∧
      (∀ k : ZMod 4, k = 0 ∨ k = 3 → ∃ r ∈ Ioo (5 / 12 : ℝ) (1 / 2), ∃ θ,
        chartPolar H r θ ∈ (closingMap ι).source ∧ closingMap ι (chartPolar H r θ) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).quarter (x, k + t)) ∧
      ∃ δ > 0, (∀ τ ∈ Ioo (-δ) δ, ∀ q', Complex.exp (((H.angle q + τ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((H.angle q' : ℂ) * Complex.I) → q' = q ∧ τ = 0) ∧
        (∃ r ∈ Ioo (1 / 2 : ℝ) (7 / 12), ∃ τ ∈ Ioo (0 : ℝ) δ,
          chartPolar H r (H.angle q - τ) ∈ (closingMap ι).source ∧
            closingMap ι (chartPolar H r (H.angle q - τ)) ∈
              (FarFloer.Based.Cells.cellPair (closedDiagram h)).quarter (x, 1 + t)) ∧
        ∃ r ∈ Ioo (1 / 2 : ℝ) (7 / 12), ∃ τ ∈ Ioo (0 : ℝ) δ,
          chartPolar H r (H.angle q + τ) ∈ (closingMap ι).source ∧
            closingMap ι (chartPolar H r (H.angle q + τ)) ∈
              (FarFloer.Based.Cells.cellPair (closedDiagram h)).quarter (x, 2 + t) := by
  obtain ⟨δ, c, hδ, hgap, hcf, hc, hsign⟩ := exists_rimChart H q
  obtain ⟨hmd, hmd'⟩ := h.mdifferentiable_closingMap
  obtain ⟨hrim, ha, hcs, hnd⟩ := rayPoint_half_mem (H := H) q
  have hd : rayPoint H q (1 / 2) ∉ H.endChart.symm '' closedBall 0 (1 / 3) := fun h' =>
    hnd (image_mono (closedBall_subset_ball (by norm_num)) h')
  have hop : IsOpen (H.endChart.symm '' closedBall 0 (1 / 3))ᶜ :=
    ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono fun z hz => mem_endChart_target H
        ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)))).isClosed.isOpen_compl
  obtain ⟨t, ht, hev, hquad⟩ := exists_carried (closingMap ι) hmd hmd'
    (P := FarFloer.Based.Cells.cellPair (closedDiagram h)) (A := H.alphaSet)
    (B := range (halfCircle H))
    (O := (closingMap ι).source ∩ ((H.endChart.symm '' closedBall 0 (1 / 3))ᶜ ∩ H.endChart.source))
    ((closingMap ι).open_source.inter (hop.inter H.endChart.open_source)) inter_subset_left
    (fun y hy => h.closingMap_mem_lower_iff hy.1 hy.2.1)
    (fun y hy => (h.closingMap_mem_upper_iff hy.1).trans
      (or_iff_right fun hb => notMem_source_of_mem_betaSet H hb hy.2.2))
    ⟨h.mem_source hd (.inl ha), hd, hcs⟩ hc hsign x hx
  -- the chart in polar coordinates
  have hpolar : ∀ z ∈ ball (0 : ℂ) 1, (c.symm z : H.Surface) =
      chartPolar H (1 / 2 * Real.exp (-(δ * z.re))) (H.angle q - δ * z.im) := fun z hz => by
    rw [hcf z hz, rimCoordinate_eq]
    rfl
  have hball : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ j : ℕ,
      (r : ℂ) * Complex.I ^ j ∈ ball (0 : ℂ) 1 := fun {r} hr j => by
    simpa [abs_of_pos hr.1] using hr.2
  have hhalf : ∀ a : ℝ, halfCircle H (Circle.exp a) = chartPolar H (1 / 2) a := fun a => by
    rw [halfCircle, chartPolar, Circle.coe_exp, div_eq_mul_inv, mul_comm]
    norm_num
  -- along the circle
  have hτ : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < τ →
      closingMap ι (halfCircle H (Circle.exp (H.angle q - τ))) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 1 + t) '' Ioo 0 1 ∧
        closingMap ι (halfCircle H (Circle.exp (H.angle q + τ))) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 3 + t) '' Ioo 0 1 := by
    have hcont : Continuous fun a : ℝ => halfCircle H (Circle.exp a) :=
      (Nice.halfCircle_regular H 1).2.2.continuous
    have h0 : halfCircle H (Circle.exp (H.angle q)) = rayPoint H q (1 / 2) := hhalf _
    have e1 : Tendsto (fun τ => halfCircle H (Circle.exp (H.angle q - τ))) (𝓝 0)
        (𝓝 (rayPoint H q (1 / 2))) :=
      (hcont.comp (continuous_const.sub continuous_id)).tendsto' _ _ (by simpa using h0)
    have e3 : Tendsto (fun τ => halfCircle H (Circle.exp (H.angle q + τ))) (𝓝 0)
        (𝓝 (rayPoint H q (1 / 2))) :=
      (hcont.comp (continuous_const.add continuous_id)).tendsto' _ _ (by simpa using h0)
    filter_upwards [e1.eventually (hev 1), e3.eventually (hev 3),
      eventually_lt_nhds hδ.1] with τ h1 h3 hlt hpos
    have hr : τ / δ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hpos hδ.1, (div_lt_one hδ.1).2 hlt⟩
    refine ⟨h1 _ hr ?_, h3 _ hr ?_⟩ <;> rw [hpolar _ (hball hr _), hhalf] <;>
      simp [show (1 : ZMod 4).val = 1 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ,
        mul_div_cancel₀ _ hδ.1.ne']
  -- along the ray
  have hs : ∀ᶠ s in 𝓝 (1 / 2 : ℝ),
      (s < 1 / 2 → closingMap ι (rayPoint H q s) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 0 + t) '' Ioo 0 1) ∧
        (1 / 2 < s → closingMap ι (rayPoint H q s) ∈
          (FarFloer.Based.Cells.cellPair (closedDiagram h)).edgePath (x, 2 + t) '' Ioo 0 1) := by
    have hcont : Tendsto (fun s => rayPoint H q s) (𝓝 (1 / 2 : ℝ))
        (𝓝 (rayPoint H q (1 / 2))) := by
      refine (H.endChart.continuousAt_symm (mem_endChart_target H ?_)).tendsto.comp
        (Continuous.tendsto (f := fun s : ℝ => (s : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I))
          (by fun_prop) _)
      simp [Complex.norm_exp_ofReal_mul_I]
      norm_num
    have hsmall : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), |Real.log (2 * s) / δ| < 1 ∧ 0 < s := by
      have hc0 : ContinuousAt (fun s : ℝ => |Real.log (2 * s) / δ|) (1 / 2) := by
        fun_prop (disch := norm_num)
      exact (hc0.eventually_lt continuousAt_const (by norm_num)).and
        (eventually_gt_nhds (by norm_num))
    filter_upwards [hcont.eventually (hev 0), hcont.eventually (hev 2), hsmall]
      with s h0 h2 ⟨hlog, hpos⟩
    have he : Real.exp (Real.log (2 * s)) = 2 * s := Real.exp_log (by linarith)
    rw [abs_lt] at hlog
    refine ⟨fun hlt => h0 (-(Real.log (2 * s) / δ)) ⟨?_, by linarith⟩ ?_,
      fun hgt => h2 (Real.log (2 * s) / δ) ⟨?_, hlog.2⟩ ?_⟩
    · rw [neg_pos]
      exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hδ.1
    · rw [hpolar _ (hball ⟨?_, by linarith⟩ _)]
      · simp [chartPolar, rayPoint, mul_div_cancel₀ _ hδ.1.ne', he]
      · rw [neg_pos]
        exact div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hδ.1
    · exact div_pos (Real.log_pos (by linarith)) hδ.1
    · rw [hpolar _ (hball ⟨div_pos (Real.log_pos (by linarith)) hδ.1, hlog.2⟩ _)]
      simp [chartPolar, rayPoint, show (2 : ZMod 4).val = 2 from rfl,
        mul_div_cancel₀ _ hδ.1.ne', he]
  obtain ⟨a, ha0, hsa⟩ := Metric.eventually_nhds_iff.1 hs
  obtain ⟨b, hb0, htb⟩ := Metric.eventually_nhds_iff.1 hτ
  have ds : ∀ {s}, s ∈ Ioo (1 / 2 - min a b) (1 / 2 + min a b) → dist s (1 / 2) < a := fun hs' => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, min_le_left a b]
  have dt : ∀ {τ}, τ ∈ Ioo 0 (min a b) → dist τ 0 < b := fun {τ} hτ' => by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ'.1]
    exact hτ'.2.trans_le (min_le_right _ _)
  -- the quarters
  have hpoint : ∀ k : ZMod 4, ∃ z : ℂ, z ∈ ball (0 : ℂ) 1 ∧
      0 < (-1 : ℝ) ^ ((k.val + 1) / 2) * z.re ∧ 0 < (-1 : ℝ) ^ (k.val / 2) * z.im ∧
      1 / 2 * Real.exp (-(δ * z.re)) ∈ Ioo (5 / 12 : ℝ) (7 / 12) ∧
      chartPolar H (1 / 2 * Real.exp (-(δ * z.re))) (H.angle q - δ * z.im) ∈
        (closingMap ι).source ∧
      closingMap ι (chartPolar H (1 / 2 * Real.exp (-(δ * z.re))) (H.angle q - δ * z.im)) ∈
        (FarFloer.Based.Cells.cellPair (closedDiagram h)).quarter (x, k + t) := fun k => by
    obtain ⟨z, hz, hzO, hzq⟩ := hquad k
    obtain ⟨hn, hre, him⟩ := (mem_sector_iff k z).1 hz
    have hb := mem_ball_zero_iff.2 hn
    refine ⟨z, hb, hre, him, norm_rimCoordinate (H.angle q) δ z ▸
      (norm_rimCoordinate_mem hδ (H.angle q) hb).1, ?_, ?_⟩
    · exact hpolar z hb ▸ hzO.1
    · exact hpolar z hb ▸ hzq
  have hτmem : ∀ {a : ℝ}, 0 < a → a < 1 → δ * a ∈ Ioo (0 : ℝ) δ := fun ha0 ha1 =>
    ⟨mul_pos hδ.1 ha0, mul_lt_of_lt_one_right hδ.1 ha1⟩
  refine ⟨t, ht, ⟨min a b, lt_min ha0 hb0,
    fun s hs' => (hsa (ds ⟨hs'.1, by linarith [lt_min ha0 hb0, hs'.2]⟩)).1 hs'.2,
    fun τ hτ' => (htb (dt hτ') hτ'.1).1,
    fun s hs' => (hsa (ds ⟨by linarith [lt_min ha0 hb0, hs'.1], hs'.2⟩)).2 hs'.1,
    fun τ hτ' => (htb (dt hτ') hτ'.1).2⟩, fun k hk => ?_,
    δ, hδ.1, hgap, ?_⟩
  · obtain ⟨z, -, hre, -, hr, hsrc, hq'⟩ := hpoint k
    have hre' : 0 < z.re := by
      rcases hk with rfl | rfl <;>
        simpa [show (3 : ZMod 4).val = 3 from rfl] using hre
    refine ⟨_, ⟨hr.1, ?_⟩, _, hsrc, hq'⟩
    have : Real.exp (-(δ * z.re)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith [hδ.1])
    linarith
  have hout : ∀ {z : ℂ}, z.re < 0 → 1 / 2 < 1 / 2 * Real.exp (-(δ * z.re)) := fun {z} hz => by
    have : 1 < Real.exp (-(δ * z.re)) := Real.one_lt_exp_iff.2 (by nlinarith [hδ.1])
    linarith
  have himlt : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → |z.im| < 1 := fun {z} hz =>
    (Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hb, hre, him, hr, hsrc, hq'⟩ := hpoint 1
    simp [show (1 : ZMod 4).val = 1 from rfl] at hre him
    exact ⟨_, ⟨hout hre, hr.2⟩, _, hτmem him (abs_lt.1 (himlt hb)).2, hsrc, hq'⟩
  · obtain ⟨z, hb, hre, him, hr, hsrc, hq'⟩ := hpoint 2
    simp [show (2 : ZMod 4).val = 2 from rfl] at hre him
    have e : H.angle q + δ * -z.im = H.angle q - δ * z.im := by ring
    exact ⟨_, ⟨hout hre, hr.2⟩, _, hτmem (neg_pos.2 him) (by linarith [(abs_lt.1 (himlt hb)).1]),
      e.symm ▸ hsrc, e.symm ▸ hq'⟩

end FloerTheory.BorderedUniqueness.Extend

end

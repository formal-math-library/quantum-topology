/-
Smooth families of arcs in a surface extend beyond the ends of the arcs.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Tangle.FramingClass
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extension of families of arcs

A smooth family of arcs in a surface, which need not lie in one chart, is part of a smooth family
of curves on the whole line.

## Main results

* `Published2.Links.SkeinCategory.exists_contMDiff_extension_arcs`
-/

open Set Filter Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The map `g` **extends** `f` from the strip at the point `z₀`: near `z₀` it is smooth, and it
agrees with `f` in the strip of the parameters in `[0, 1]`. -/
def ExtendsAt (f g : ℝ × ℝ → M) (z₀ : ℝ × ℝ) : Prop :=
  ∀ᶠ z in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g z ∧ (z.2 ∈ Icc (0 : ℝ) 1 → g z = f z)

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- Extensions depend on the map near the point only. -/
theorem ExtendsAt.congr {f g g' : ℝ × ℝ → M} {z₀ : ℝ × ℝ} (h : ExtendsAt f g z₀)
    (he : g' =ᶠ[𝓝 z₀] g) : ExtendsAt f g' z₀ := by
  filter_upwards [h, he.eventually_nhds] with z hz hz'
  exact ⟨hz.1.congr_of_eventuallyEq hz', fun h => hz'.self_of_nhds.trans (hz.2 h)⟩

/-- A smooth family of arcs extends beyond the first end of one arc. -/
theorem exists_extendsAt {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f (univ ×ˢ Icc 0 1)) (s : ℝ) :
    ∃ g, ExtendsAt f g (s, 0) := by
  have h0 : ((s, 0) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨mem_univ _, left_mem_Icc.2 zero_le_one⟩
  set φ := chartAt (ℝ × ℝ) (f (s, 0)) with hφ
  obtain ⟨W, hW, hW0, hWs⟩ := mem_nhdsWithin.1 ((hf.continuousOn _ h0).preimage_mem_nhdsWithin
    (φ.open_source.mem_nhds (mem_chart_source _ _)))
  have hW' : W ∩ {z : ℝ × ℝ | z.2 < 1} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
    inter_mem (hW.mem_nhds hW0) ((isOpen_lt continuous_snd continuous_const).mem_nhds (by simp))
  have hs : ContDiffOn ℝ ∞ (fun z => φ (f z)) (W ∩ {z : ℝ × ℝ | z.2 < 1} ∩
      {z | 0 ≤ (ContinuousLinearMap.snd ℝ ℝ ℝ) z}) := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (x := f (s, 0))).comp
      (hf.mono fun z hz => ⟨mem_univ _, hz.2, hz.1.2.le⟩) fun z hz => hWs ⟨hz.1.1, mem_univ _,
        hz.2, hz.1.2.le⟩)
  obtain ⟨g, O, hO, hsO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (e := (0, 1)) rfl hs hW'
  have hgs : g (s, 0) ∈ φ.target := by
    rw [hgf _ hsO le_rfl]
    exact mem_chart_target _ _
  refine ⟨fun z => φ.symm (g z), ?_⟩
  filter_upwards [hO.mem_nhds hsO, hW',
    (hg.continuousOn.continuousAt (hO.mem_nhds hsO)).preimage_mem_nhds
      (φ.open_target.mem_nhds hgs)] with z hz hzW hzt
  refine ⟨((contMDiffOn_chart_symm (x := f (s, 0))).contMDiffAt (φ.open_target.mem_nhds hzt)).comp
    z (hg.contDiffAt (hO.mem_nhds hz)).contMDiffAt, fun h => ?_⟩
  show φ.symm (g z) = f z
  rw [hgf z hz h.1]
  exact φ.left_inv (hWs ⟨hzW.1, mem_univ _, h⟩)

/-- **Extensions can be joined**: two extensions at the first end of an arc are parts of one. -/
theorem ExtendsAt.exists_join {f g₁ g₂ : ℝ × ℝ → M} {s₀ : ℝ} (h₁ : ExtendsAt f g₁ (s₀, 0))
    (h₂ : ExtendsAt f g₂ (s₀, 0)) :
    ∃ g, (∀ s ≤ s₀, ExtendsAt f g₁ (s, 0) → ExtendsAt f g (s, 0)) ∧
      ∀ s ≥ s₀, ExtendsAt f g₂ (s, 0) → ExtendsAt f g (s, 0) := by
  set φ := chartAt (ℝ × ℝ) (f (s₀, 0)) with hφ
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hx := mem_chart_source (ℝ × ℝ) (f (s₀, 0))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hx)
  have key : ∀ {g : ℝ × ℝ → M}, ExtendsAt f g (s₀, 0) → ∀ᶠ z in 𝓝 ((s₀, 0) : ℝ × ℝ),
      g z ∈ φ.source ∧ φ (g z) ∈ Metric.ball (φ (f (s₀, 0))) r := fun {g} h => by
    have he : g (s₀, 0) = f (s₀, 0) := h.self_of_nhds.2 hmem
    have hc : ContinuousAt g (s₀, 0) := h.self_of_nhds.1.continuousAt
    have h1 : ∀ᶠ y in 𝓝 (g (s₀, 0)), y ∈ φ.source ∧ φ y ∈ Metric.ball (φ (f (s₀, 0))) r := by
      rw [he]
      exact Filter.Eventually.and (φ.open_source.mem_nhds hx)
        ((φ.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
    exact hc.eventually h1
  obtain ⟨η, hη, hN⟩ := Metric.eventually_nhds_iff.1 ((h₁.and h₂).and ((key h₁).and (key h₂)))
  set l : ℝ × ℝ → ℝ := fun z => Real.smoothTransition ((z.1 - s₀) / η + 1 / 2) with hl
  have hls : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    (((contDiff_fst.sub contDiff_const).div_const η).add contDiff_const)
  set b : ℝ × ℝ → M := fun z => φ.symm ((1 - l z) • φ (g₁ z) + l z • φ (g₂ z)) with hb
  set g : ℝ × ℝ → M := fun z =>
    if z.1 ≤ s₀ - η / 2 then g₁ z else if s₀ + η / 2 ≤ z.1 then g₂ z else b z with hg
  have hl0 : ∀ z : ℝ × ℝ, z.1 ≤ s₀ - η / 2 → l z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by
      have : (z.1 - s₀) / η ≤ -(1 / 2) := by rw [div_le_iff₀ hη]; linarith
      linarith)
  have hl1 : ∀ z : ℝ × ℝ, s₀ + η / 2 ≤ z.1 → l z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by
      have : 1 / 2 ≤ (z.1 - s₀) / η := by rw [le_div_iff₀ hη]; linarith
      linarith)
  have hgb : ∀ z, dist z (s₀, 0) < η → g z = b z := fun z hz => by
    obtain ⟨-, ⟨hs1, -⟩, hs2, -⟩ := hN hz
    simp only [hg, hb]
    split_ifs with h h'
    · rw [hl0 z h, sub_zero, one_smul, zero_smul, add_zero, φ.left_inv hs1]
    · rw [hl1 z h', sub_self, one_smul, zero_smul, zero_add, φ.left_inv hs2]
    · rfl
  have hmid : ∀ z, dist z (s₀, 0) < η → ExtendsAt f g z := fun z₀ hz₀ => by
    have hopen := Metric.isOpen_ball.mem_nhds (show z₀ ∈ Metric.ball ((s₀, 0) : ℝ × ℝ) η from hz₀)
    refine ExtendsAt.congr (g := b) ?_ (eventually_of_mem hopen hgb)
    filter_upwards [hopen] with z hz
    obtain ⟨⟨⟨hc1, he1⟩, hc2, he2⟩, ⟨hs1, hb1⟩, hs2, hb2⟩ := hN hz
    have hlz : l z ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨?_, fun h => ?_⟩
    · have hch : ∀ {g : ℝ × ℝ → M}, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g z → g z ∈ φ.source →
          ContDiffAt ℝ ∞ (fun z => φ (g z)) z := fun h hs => contMDiffAt_iff_contDiffAt.1
        (((contMDiffOn_chart (x := f (s₀, 0))).contMDiffAt (φ.open_source.mem_nhds hs)).comp z h)
      have ht : (1 - l z) • φ (g₁ z) + l z • φ (g₂ z) ∈ φ.target :=
        hball ((convex_ball _ _) hb1 hb2 (sub_nonneg.2 hlz.2) hlz.1 (sub_add_cancel _ _))
      exact ((contMDiffOn_chart_symm (x := f (s₀, 0))).contMDiffAt
        (φ.open_target.mem_nhds ht)).comp z
          (((contDiffAt_const.sub hls.contDiffAt).smul (hch hc1 hs1)).add
            (hls.contDiffAt.smul (hch hc2 hs2))).contMDiffAt
    · simp only [hb]
      rw [← he1 h, ← show g₁ z = g₂ z from (he1 h).trans (he2 h).symm, ← add_smul, sub_add_cancel,
        one_smul, φ.left_inv hs1]
  have hdist : ∀ s : ℝ, dist ((s, 0) : ℝ × ℝ) (s₀, 0) = |s - s₀| := fun s => by
    rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
  refine ⟨g, fun s hs h => ?_, fun s hs h => ?_⟩
  · by_cases hs' : dist ((s, 0) : ℝ × ℝ) (s₀, 0) < η
    · exact hmid _ hs'
    · rw [hdist, abs_of_nonpos (sub_nonpos.2 hs), not_lt] at hs'
      refine h.congr ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((s, 0) : ℝ × ℝ).1 < s₀ - η / 2 by dsimp only; linarith)] with z hz
      exact if_pos (le_of_lt hz)
  · by_cases hs' : dist ((s, 0) : ℝ × ℝ) (s₀, 0) < η
    · exact hmid _ hs'
    · rw [hdist, abs_of_nonneg (sub_nonneg.2 hs), not_lt] at hs'
      refine h.congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show s₀ + η / 2 < ((s, 0) : ℝ × ℝ).1 by dsimp only; linarith)] with z hz
      have hz' : s₀ + η / 2 < z.1 := hz
      simp only [hg]
      rw [if_neg (by linarith), if_pos hz'.le]

/-- A smooth family of arcs extends beyond the first ends of the arcs of a compact interval of
times. -/
theorem exists_forall_extendsAt {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f (univ ×ˢ Icc 0 1)) :
    ∃ g, ∀ s ∈ Icc (0 : ℝ) 1, ExtendsAt f g (s, 0) := by
  choose G hG using exists_extendsAt hf
  have hO : ∀ i s, s ∈ {s : ℝ | ExtendsAt f (G i) (s, 0)} →
      {s : ℝ | ExtendsAt f (G i) (s, 0)} ∈ 𝓝 s := fun i s hs =>
    (continuousAt_id.prodMk continuousAt_const).eventually (eventually_eventually_nhds.2 hs)
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one' ℝ) (c := fun i : ℝ => (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹'
      {s : ℝ | ExtendsAt f (G i) (s, 0)})
    (fun i => (isOpen_iff_mem_nhds.2 (hO i)).preimage continuous_subtype_val)
    fun s _ => mem_iUnion.2 ⟨s, hG s⟩
  have key : ∀ m, ∃ g, ∀ s ∈ Icc (0 : ℝ) (t m), ExtendsAt f g (s, 0) := fun m => by
    induction m with
    | zero =>
      refine ⟨G 0, fun s hs => ?_⟩
      rw [ht0] at hs
      obtain rfl : s = 0 := le_antisymm hs.2 hs.1
      exact hG 0
    | succ m ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨i, hi⟩ := hsub m
      have hi' : ∀ s ∈ Icc (t m : ℝ) (t (m + 1)), ExtendsAt f (G i) (s, 0) := fun s hs =>
        hi (show (⟨s, (t m).2.1.trans hs.1, hs.2.trans (t (m + 1)).2.2⟩ : Icc (0 : ℝ) 1) ∈
          Icc (t m) (t (m + 1)) from hs)
      obtain ⟨g', h1, h2⟩ := (hg _ (right_mem_Icc.2 (t m).2.1)).exists_join
        (hi' _ (left_mem_Icc.2 (htm m.le_succ)))
      refine ⟨g', fun s hs => ?_⟩
      rcases le_total s (t m) with h | h
      · exact h1 s h (hg s ⟨hs.1, h⟩)
      · exact h2 s h (hi' s ⟨h, hs.2⟩)
  obtain ⟨g, hg⟩ := key n
  rw [hn n le_rfl] at hg
  exact ⟨g, hg⟩

/-- **A smooth family of arcs is part of a smooth family of curves**, for the times in `[0, 1]`. -/
theorem exists_contMDiff_extension_arcs {f : ℝ × ℝ → M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f (univ ×ˢ Icc 0 1)) :
    ∃ g : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g ∧
      EqOn g f (Icc 0 1 ×ˢ Icc 0 1) := by
  have hflip : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, 1 - z.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  obtain ⟨g₀, h₀⟩ := exists_forall_extendsAt hf
  obtain ⟨g₁, h₁⟩ := exists_forall_extendsAt (f := fun z => f (z.1, 1 - z.2))
    (hf.comp hflip.contMDiff.contMDiffOn fun z hz => ⟨mem_univ _, by
      obtain ⟨-, h1, h2⟩ := hz
      exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩)
  set G : ℝ × ℝ → M := fun z =>
    if z.2 < 0 then g₀ z else if 1 < z.2 then g₁ (z.1, 1 - z.2) else f z with hG
  have hGs : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ G w := by
    rintro ⟨s, t⟩ ⟨hs, ht0, ht1⟩
    dsimp only at hs ht0 ht1
    rcases ht0.eq_or_lt with rfl | ht0
    · have he : G =ᶠ[𝓝 (s, 0)] g₀ := by
        filter_upwards [h₀ s hs, (isOpen_lt continuous_snd continuous_const).mem_nhds
          (show ((s, 0) : ℝ × ℝ).2 < 1 from zero_lt_one)] with z hz hz1
        have hz1' : z.2 < 1 := hz1
        simp only [hG]
        split_ifs with h h'
        · rfl
        · exact absurd h' hz1'.not_gt
        · exact (hz.2 ⟨not_lt.1 h, hz1'.le⟩).symm
      filter_upwards [h₀ s hs, he.eventually_nhds] with z hz hz'
      exact hz.1.congr_of_eventuallyEq hz'
    rcases ht1.eq_or_lt with rfl | ht1
    · have h1 : ∀ᶠ z in 𝓝 ((s, 1) : ℝ × ℝ),
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g₁ (z.1, 1 - z.2) ∧
            (1 - z.2 ∈ Icc (0 : ℝ) 1 → g₁ (z.1, 1 - z.2) = f (z.1, 1 - (1 - z.2))) := by
        have hc : Tendsto (fun z : ℝ × ℝ => (z.1, 1 - z.2)) (𝓝 (s, 1)) (𝓝 (s, 0)) := by
          simpa using hflip.continuous.tendsto ((s, 1) : ℝ × ℝ)
        exact hc.eventually (h₁ s hs)
      have he : G =ᶠ[𝓝 (s, 1)] fun z => g₁ (z.1, 1 - z.2) := by
        filter_upwards [h1, (isOpen_lt continuous_const continuous_snd).mem_nhds
          (show 0 < ((s, 1) : ℝ × ℝ).2 from zero_lt_one)] with z hz hz0
        have hz0' : 0 < z.2 := hz0
        simp only [hG]
        split_ifs with h h'
        · exact absurd h hz0'.not_gt
        · rfl
        · rw [hz.2 ⟨by linarith, by linarith⟩, sub_sub_cancel]
      filter_upwards [h1, he.eventually_nhds] with z hz hz'
      exact (hz.1.comp z hflip.contMDiff.contMDiffAt).congr_of_eventuallyEq hz'
    · have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
      filter_upwards [hopen.mem_nhds (show ((s, t) : ℝ × ℝ) ∈ _ from ⟨mem_univ _, ht0, ht1⟩)]
        with z hz
      refine (hf.contMDiffAt (mem_of_superset (hopen.mem_nhds hz)
        (prod_mono subset_rfl Ioo_subset_Icc_self))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp only [hG]
      rw [if_neg hw.2.1.not_gt, if_neg hw.2.2.not_gt]
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open
    (isOpen_setOfPred_eventually_nhds (p := fun w => ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ G w)) hGs
  obtain ⟨ρ, hρ, hρ1, hρδ⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  refine ⟨fun z => G (ρ z.1, ρ z.2), fun z => ?_, fun z hz => ?_⟩
  · have hnear : ∀ x, ∃ y ∈ Icc (0 : ℝ) 1, dist (ρ x) y ≤ δ := fun x => by
      obtain ⟨h1, h2⟩ := hρδ x
      rcases le_total (ρ x) 0 with h | h
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
      rcases le_total (ρ x) 1 with h' | h'
      · exact ⟨ρ x, ⟨h, h'⟩, by rw [dist_self]; exact hδ.le⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith⟩
    obtain ⟨x, hx, hxd⟩ := hnear z.1
    obtain ⟨y, hy, hyd⟩ := hnear z.2
    have hmem : (ρ z.1, ρ z.2) ∈ Metric.cthickening δ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      Metric.mem_cthickening_of_dist_le _ (x, y) _ _ ⟨hx, hy⟩ (max_le hxd hyd)
    exact (hδG hmem).self_of_nhds.comp z
      ((hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)).contMDiff.contMDiffAt
  · dsimp only
    rw [hρ1 _ hz.1, hρ1 _ hz.2]
    simp only [hG]
    rw [if_neg hz.2.1.not_gt, if_neg hz.2.2.not_gt]

end Published2.Links.SkeinCategory

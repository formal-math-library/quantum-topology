/-
Isomorphisms of joined bundles consist of isomorphisms over the two parts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CompositeTimes
import Canon.Lemmas.FurtherProofs.FoamMaps.PartMarked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticSlice

/-!
# Isomorphisms of joined bundles

Two marked bundles over a composite of cobordisms consist of marked bundles over the two parts.  An
isomorphism between them may be changed near the neck so that it does not depend on the time there.
It restricts to isomorphisms over the parts, which have the same slice on the neck.

## Main results

* `FurtherProofs.FoamMaps.IsPart.isBundleIso`: isomorphisms of marked bundles restrict to parts.
* `FurtherProofs.FoamMaps.Composite.exists_isBundleIso_parts`: **isomorphisms over a composite**.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.BifoldConnection
open FarTopology.Excision.ParallelFrame (conjTurn)

namespace FurtherProofs.FoamMaps

section Part

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S U w : Set W} {A : BifoldAtlas n I W S} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W'] {S' U' w' : Set W'}
  {A' : BifoldAtlas n I' W' S'} {j : W' → W} {k : A'.Index → A.Index}
  {c d : MarkedConnection A U w} {c' d' : MarkedConnection A' U' w'}

/-- The lift over a part is the pull-back of the lift. -/
theorem IsMarkedPart.isPulled (hc : IsMarkedPart c' c k) (h : IsPart A' A j k) :
    c'.spin.IsPulled c.spin (fun p => (k p.1, p.2)) fun _ => id where
  mem_pieces := hc.mem_pieces
  continuousOn _ := continuousOn_id
  mapsTo _ := mapsTo_id _
  chart_eq hp hq _ _ hx hy e := (h.chart_eq_iff ((c'.spin.isOpen_piece _ hp).2 _ hx).1.1
    ((c'.spin.isOpen_piece _ hq).2 _ hy).1.1).2 e
  lift_eq hp hq _ _ hx hy e := (hc.lift_eq hp hq _ hx _ hy e).symm

/-- **Isomorphisms of marked bundles** restrict to parts. -/
theorem IsPart.isBundleIso (h : IsPart A' A j k) (hc : IsMarkedPart c' c k)
    (hd : IsMarkedPart d' d k) (hU : j ⁻¹' U = U') (hw : j ⁻¹' w = w') {τ : FrameZeroForm A}
    (hτ : c.bundle.IsBundleIso d.bundle τ) (hs : c.spin.IsCompatible d.spin (U \ (S ∪ w)) τ) :
    c'.bundle.IsBundleIso d'.bundle (fun i => τ (k i)) ∧
      c'.spin.IsCompatible d'.spin (U' \ (S' ∪ w')) fun i => τ (k i) := by
  subst hU hw
  refine ⟨⟨fun i => h.domain_eq i ▸ hτ.1 (k i), fun i => h.domain_eq i ▸ hτ.2.1 (k i),
    fun i l x y hx hy e => ?_⟩, (hc.isPulled h).isCompatible (hd.isPulled h) hs
      fun p hp q hq x hx y hy e hm => ?_⟩
  · rw [← hc.transition_eq i l hx hy e, ← hd.transition_eq i l hx hy e]
    exact hτ.2.2 _ _ x y (h.isRegularPoint_iff.2 hx) (h.isRegularPoint_iff.2 hy)
      ((h.chart_eq_iff hx.1 hy.1).2 e)
  · have hx' := ((c'.spin.isOpen_piece p hp).2 x hx).1
    have hy' := ((d'.spin.isOpen_piece q hq).2 y hy).1
    refine ⟨(h.chart_eq_iff hx'.1 hy'.1).2 e, ?_, ?_⟩
    · rw [id, h.chart_eq _ hx'.1]
      exact ⟨hm.1, fun h1 => hm.2 (h1.imp_left fun h2 => h.preimage_eq.le h2)⟩
    · rw [id, id, hd.transition_eq _ _ hx' hy' e]

end Part

namespace Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)
  {c₁ d₁ : MarkedConnection X.atlas U₁ w₁} {β δ : MarkedConnection A' U' w'}
  {c₂ d₂ : MarkedConnection Y.atlas U₂ w₂} {c d : MarkedConnection Z.atlas U₃ w₃}

/-- **Isomorphisms of joined bundles** give isomorphisms of the parts which have the same slice on
the neck. -/
theorem exists_isBundleIso_parts [CompactSpace M] [T2Space M] (hc : h.IsJoined c₁ β c₂ c)
    (hd : h.IsJoined d₁ δ d₂ d) (hcd : c.SameBundle d) :
    ∃ (τ₁ : FrameZeroForm X.atlas) (τ₂ : FrameZeroForm Y.atlas) (σ : FrameZeroForm A') (r : ℝ),
      (c₁.bundle.IsBundleIso d₁.bundle τ₁ ∧ c₁.spin.IsCompatible d₁.spin (U₁ \ (S₁ ∪ w₁)) τ₁) ∧
      (c₂.bundle.IsBundleIso d₂.bundle τ₂ ∧ c₂.spin.IsCompatible d₂.spin (U₂ \ (S₂ ∪ w₂)) τ₂) ∧
      β.bundle.IsBundleIso δ.bundle σ ∧
      (∀ i, ∀ t > r, ∀ x ∈ A'.domain i, τ₁ (X.right.index i) (timeCons t x) = σ i x) ∧
      ∀ i, ∀ t < -r, ∀ x ∈ A'.domain i, τ₂ (Y.left.index i) (timeCons t x) = σ i x := by
  obtain ⟨τ, hτ, hs⟩ := hcd
  obtain ⟨q, σ, hq, hσ, hq'⟩ := h.isPiece_middle.exists_static hc.isMarkedPullBack.1
    hd.isMarkedPullBack.1 hτ (t₀ := 0) (by simp)
  have h1 := isBundleIso_trans hq.isBundleIso hτ
  have h2 := isCompatible_trans hτ subset_rfl (hq.isCompatible c.spin _) hs
  obtain ⟨h3, h4⟩ := h.isPart_early.isBundleIso hc.isMarkedPart_early hd.isMarkedPart_early
    h.isStacked_marking.1 h.isStacked_dual.1 h1 h2
  obtain ⟨h5, h6⟩ := h.isPart_late.isBundleIso hc.isMarkedPart_late hd.isMarkedPart_late
    h.isStacked_marking.2.1 h.isStacked_dual.2.1 h1 h2
  obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff_ball.1 hq'
  -- the slices on the neck, in charts whose frames are those on the neck
  have h8 {i : A'.Index} {l : Z.atlas.Index} {s t : ℝ} (hs : s ∈ Ioo (-1) 1) (hε : |s| < ε)
      (hl : ∀ x ∈ A'.domain i, timeCons t x ∈ Z.atlas.domain l ∧
        Z.atlas.chart l (timeCons t x) = (h.middle s, A'.chart i x))
      (hl' : ∀ x, A'.IsRegularPoint i x →
        c.bundle.transition (h.index (.inr (.inr i))) l (timeCons s x) (timeCons t x) = 1 ∧
          d.bundle.transition (h.index (.inr (.inr i))) l (timeCons s x) (timeCons t x) = 1) :
      ∀ x ∈ A'.domain i, τ l (timeCons t x) * conjTurn (q l (timeCons t x)) = σ i x := by
    refine Orbifold.Official.eqOn_of_isFree (T := A'.axes i) (A'.isOpen_domain i)
      ((h1.1 l).continuousOn.comp (Continuous.continuousOn ?_) fun x hx => (hl x hx).1)
      (hσ.1 i).continuousOn fun x hx hf => ?_
    · exact Orbifold.Official.timeEquiv.continuous.comp (continuous_const.prodMk continuous_id)
    · have h9 : Z.atlas.IsRegularPoint (h.index (.inr (.inr i))) (timeCons s x) :=
        ⟨h.isPiece_middle.timeCons_mem hs hx, h.isPiece_middle.isFree_iff.2 hf⟩
      have h10 := h.isPiece_middle.chart_timeCons i hs hx
      have h11 : Z.atlas.IsRegularPoint l (timeCons t x) := by
        refine ⟨(hl x hx).1, not_not.1 fun h11 => ?_⟩
        rw [← Z.atlas.chart_mem_iff l _ (hl x hx).1, (hl x hx).2] at h11
        exact (Z.atlas.chart_mem_iff _ _ h9.1).1 (h10 ▸ h11) h9.2
      have h12 := h1.2.2 _ _ _ _ h9 h11 (h10.trans (hl x hx).2.symm)
      rw [(hl' x ⟨hx, hf⟩).1, (hl' x ⟨hx, hf⟩).2, one_mul, mul_one] at h12
      exact h12.symm.trans (h7 s (by simpa using hε) i x hx)
  have h9 {r : ℝ} (hr : max 1 ε⁻¹ < r) : 0 < r⁻¹ ∧ r⁻¹ < 1 ∧ r⁻¹ < ε := by
    have hr' := max_lt_iff.1 hr
    have hr0 := one_pos.trans hr'.1
    exact ⟨inv_pos.2 hr0, inv_lt_one_of_one_lt₀ hr'.1, (inv_lt_comm₀ hε hr0).1 hr'.2⟩
  refine ⟨_, _, σ, 1 + max 1 ε⁻¹, ⟨h3, h4⟩, ⟨h5, h6⟩, hσ, fun i t ht => ?_, fun i t ht => ?_⟩
  · obtain ⟨h10, h11, h12⟩ := h9 (lt_sub_iff_add_lt'.2 ht)
    have hs : -(t - 1)⁻¹ ∈ Ioo (-1) 0 := ⟨neg_lt_neg h11, neg_neg_iff_pos.2 h10⟩
    have hst : 1 - (-(t - 1)⁻¹)⁻¹ = t := by simp
    refine h8 ⟨hs.1, hs.2.trans one_pos⟩ (by rwa [abs_neg, abs_of_pos h10]) (fun x hx => ?_)
      fun x hx => ?_
    · simpa only [hst] using h.chart_early i hs hx
    · exact ⟨by simpa only [hst] using hc.transition_early i hs hx,
        by simpa only [hst] using hd.transition_early i hs hx⟩
  · obtain ⟨h10, h11, h12⟩ := h9 (r := -t) (by linarith)
    have hst : -((-t)⁻¹)⁻¹ = t := by simp
    refine h8 ⟨neg_one_lt_zero.trans h10, h11⟩ (by rwa [abs_of_pos h10]) (fun x hx => ?_)
      fun x hx => ?_
    · simpa only [hst] using h.chart_late i ⟨h10, h11⟩ hx
    · exact ⟨by simpa only [hst] using hc.transition_late i ⟨h10, h11⟩ hx,
        by simpa only [hst] using hd.transition_late i ⟨h10, h11⟩ hx⟩

end Composite

end FurtherProofs.FoamMaps

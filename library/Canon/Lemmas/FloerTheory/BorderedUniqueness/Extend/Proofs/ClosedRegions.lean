/-
The regions of the diagram closed by the peripheral circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedCrossings
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Side
import Canon.Lemmas.FloerAnalysis.HAT.CodeCells

/-!
# The regions of the closed diagram

Shifted along the radii, the regions of the bordered diagram are the regions of the closed one on
the side of the diagram.  One that misses the direction of the basepoint also misses the small
disc, so it stays as it is.  All others, and everything on the side of the cap, lie in the region
of the basepoint of the closed diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.outerMap`: the punctured diagram on its side of the closed
  surface.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.regionOf_outerMap`: a region away from the
  basepoint.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.exists_outerMap_of_notMem`: there are no other
  regions away from it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle outer capSide sideMap)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {ι : OpenPartialHomeomorph (GluedSurface cap H) Y}

theorem sideRadius_mem : (5 / 8 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num

/-- The punctured diagram, shifted along the radii, in the closed surface. -/
def outerMap (ι : OpenPartialHomeomorph (GluedSurface cap H) Y) :
    OpenPartialHomeomorph H.Surface Y :=
  (sideMap H sideRadius_mem).trans ι

/-- From the radius `5/8` on it is the piece of the diagram. -/
theorem outerMap_of_notMem {y : H.Surface} (hy : y ∉ H.endChart.symm '' closedBall 0 (5 / 8)) :
    outerMap ι y = closingMap ι y :=
  congrArg (fun x => ι (right cap H x))
    (Nice.shift_of_notMem H (by norm_num) fun h => hy (image_mono ball_subset_closedBall h))

/-- There the two maps have the same source. -/
theorem mem_outerMap_source_iff {y : H.Surface}
    (hy : y ∉ H.endChart.symm '' closedBall 0 (5 / 8)) :
    y ∈ (outerMap ι).source ↔ y ∈ (closingMap ι).source := by
  have hd : y ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := fun h =>
    hy (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have he : sideMap H sideRadius_mem y = right cap H y :=
    congrArg (right cap H) (Nice.shift_of_notMem H (by norm_num)
      fun h => hy (image_mono ball_subset_closedBall h))
  refine ⟨fun h => ⟨Nice.outside_subset_source H hd, ?_⟩, fun h => ⟨fun e => hd ?_, ?_⟩⟩
  · show right cap H y ∈ ι.source
    rw [← he]
    exact h.2
  · exact mem_singleton_iff.1 e ▸ ⟨0, mem_closedBall_self (by norm_num), by
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩
  · show sideMap H sideRadius_mem y ∈ ι.source
    rw [he]
    exact h.2

/-- The upper curves pulled back to the punctured diagram. -/
theorem sideMap_mem_upper_iff {y : H.Surface} (hy : y ≠ H.puncture) :
    sideMap H sideRadius_mem y ∈ right cap H '' H.betaSet ∪ range (collar H) ↔ y ∈ H.betaSet := by
  have hm := Nice.shift_mem H sideRadius_mem hy
  have hr := Nice.shift_mem_iff H sideRadius_mem (betaSet_radial H) hy
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨u, hu⟩)
    · rw [← hr, ← (right cap H).injOn (Nice.outside_subset_source H (notMem_disc H
        (notMem_source_of_mem_betaSet H hx) (closedBall_subset_ball (by norm_num))))
        (Nice.outside_subset_source H hm) he]
      exact hx
    · exact absurd ⟨_, hm, rfl⟩ (hu ▸ Nice.collar_notMem_outer H u :
        right cap H (Nice.shift H (5 / 8) y) ∉ outer H)
  · exact fun h => .inl ⟨_, hr.2 h, rfl⟩

variable (H) in
/-- The direction of the basepoint is off the curves and connected, and has the centre of the
small disc. -/
theorem baseRay_spec : H.baseRay ⊆ (H.alphaSet ∪ H.betaSet)ᶜ ∧ IsPreconnected H.baseRay ∧
    H.endChart.symm (3 / 4) ∈ H.baseRay := by
  refine ⟨fun y hy h => ?_, isPreconnected_Ioo.image _ (H.endChart.continuousOn_symm.comp
    Complex.continuous_ofReal.continuousOn fun r hr => mem_endChart_target H (by
      simpa [abs_of_pos hr.1] using hr.2)), ⟨3 / 4, by norm_num, by norm_num⟩⟩
  obtain ⟨hs, ha⟩ := DomainFiniteness.baseRay_subset H hy
  exact h.elim ha fun hb => notMem_source_of_mem_betaSet H hb hs

variable {ε : ℝ} {w : Y} (h : IsClosing H ε ι w)
include h

/-- The small disc is in the region of the direction of the basepoint. -/
theorem IsClosing.disc_subset {y : H.Surface}
    (hd : ¬ Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay) :
    H.endChart.symm '' closedBall (3 / 4) (2 * ε) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
  obtain ⟨a, ha, hab⟩ := not_disjoint_iff.1 hd
  obtain ⟨hsub, hpre, h34⟩ := baseRay_spec H
  rw [connectedComponentIn_eq ha]
  refine IsPreconnected.subset_connectedComponentIn (s := H.endChart.symm ''
    closedBall (3 / 4) (2 * ε) ∪ H.baseRay) ?_ (.inr hab) (union_subset ?_ hsub) |>.trans'
      subset_union_left
  · refine IsPreconnected.union _ ⟨3 / 4, mem_closedBall_self (by linarith [h.radius_mem.1]), rfl⟩
      h34 ((convex_closedBall _ _).isPreconnected.image _ (H.endChart.continuousOn_symm.mono
        fun z hz => mem_endChart_target H
          ((norm_mem_of_mem_closedBall h.radius_mem hz).2.trans (by norm_num)))) hpre
  · exact fun z hz hc => disjoint_left.1 h.disjoint_curves hz hc

/-- A region away from the direction of the basepoint goes into the part that is kept. -/
theorem IsClosing.sideMap_mem_keptSet {y z : H.Surface}
    (hd : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay)
    (hz : z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) :
    sideMap H sideRadius_mem z ∈ keptSet H ε := by
  have hne : z ≠ H.puncture := fun e =>
    connectedComponentIn_subset _ _ hz (.inl (.inl (.inl e)))
  have hm := Nice.shift_mem H sideRadius_mem hne
  rintro (hcap | ⟨x, ⟨v, hv, rfl⟩, he⟩)
  · exact hcap.1 (.inl ⟨_, hm, rfl⟩)
  have hv' := ball_subset_closedBall_two h.radius_mem hv
  obtain ⟨hlo, hhi⟩ := norm_mem_of_mem_closedBall h.radius_mem hv'
  have hvt := mem_endChart_target H (hhi.trans (by norm_num))
  have hvs := H.endChart.map_target hvt
  have he' := (right cap H).injOn (Nice.outside_subset_source H
    (disc_notMem h.radius_mem hv')) (Nice.outside_subset_source H hm) he
  have hfix : Nice.shift H (5 / 8) (H.endChart.symm v) = H.endChart.symm v := by
    refine Nice.shift_of_notMem H (by norm_num) fun hb => ?_
    have hn := (Nice.mem_disc_iff H hvs (by norm_num : (5 / 8 : ℝ) < 1)).1
      (image_mono ball_subset_closedBall hb)
    rw [H.endChart.right_inv hvt] at hn
    linarith
  have hvne : H.endChart.symm v ≠ H.puncture := fun e =>
    disc_notMem h.radius_mem hv' <| e.symm ▸ (⟨0, mem_closedBall_self (by norm_num), by
      rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩ :
        H.puncture ∈ H.endChart.symm '' closedBall 0 (1 / 2))
  obtain rfl : z = H.endChart.symm v :=
    (sideMap H sideRadius_mem).injOn hne hvne (congrArg (right cap H) (he'.symm.trans hfix.symm))
  have hoff : H.endChart.symm v ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hz
  obtain ⟨a, ha⟩ : H.baseRay.Nonempty := ⟨_, (baseRay_spec H).2.2⟩
  have hdisc : H.endChart.symm '' closedBall (3 / 4) (2 * ε) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a :=
    h.disc_subset (not_disjoint_iff.2
      ⟨a, mem_connectedComponentIn ((baseRay_spec H).1 ha), ha⟩)
  refine disjoint_left.1 hd ?_ ha
  rw [connectedComponentIn_eq hz, ← connectedComponentIn_eq (hdisc ⟨v, hv', rfl⟩)]
  exact mem_connectedComponentIn ((baseRay_spec H).1 ha)

variable [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y]

/-- The points off the curves. -/
theorem IsClosing.off_cellPair :
    (FarFloer.Based.Cells.cellPair (closedDiagram h)).off =
      (ι '' (circleSet (lowerCircle cap H) ∪
        (right cap H '' H.betaSet ∪ range (collar H))))ᶜ := by
  ext q
  rw [(FarFloer.Based.Cells.cellPair (closedDiagram h)).mem_off_iff, Bool.forall_bool,
    h.union_cellPair.1, h.union_cellPair.2, image_union _ (circleSet _)]
  exact not_or.symm

/-- A point of the punctured diagram is off the curves exactly when its image is. -/
theorem IsClosing.outerMap_mem_off_iff {y : H.Surface} (hy : y ∈ (outerMap ι).source) :
    outerMap ι y ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).off ↔
      y ∉ H.alphaSet ∪ H.betaSet := by
  rw [h.off_cellPair]
  show ¬ι (sideMap H sideRadius_mem y) ∈ ι '' _ ↔ _
  refine not_congr ⟨?_, fun hm => ⟨_, hm.imp (Nice.sideMap_mem_lower_iff H sideRadius_mem hy.1).2
    (sideMap_mem_upper_iff hy.1).2, rfl⟩⟩
  rintro ⟨g, hg, he⟩
  rw [ι.injOn (h.curves_subset hg) hy.2 he] at hg
  exact hg.imp (Nice.sideMap_mem_lower_iff H sideRadius_mem hy.1).1 (sideMap_mem_upper_iff hy.1).1

/-- **A region away from the basepoint.** -/
theorem IsClosing.regionOf_outerMap {y : H.Surface} (hy : y ∉ H.alphaSet ∪ H.betaSet)
    (hd : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay) :
    connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y ⊆ (outerMap ι).source ∧
      (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf (outerMap ι y) =
        outerMap ι '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y ∧
      w ∉ outerMap ι '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
  have : CompactSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).compactSpace
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  set Q := FarFloer.Based.Cells.cellPair (closedDiagram h)
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y
  have hne : ∀ z ∈ R, z ≠ H.puncture := fun z hz e =>
    connectedComponentIn_subset _ _ hz (.inl (.inl (.inl e)))
  have hkept : sideMap H sideRadius_mem '' R ⊆ keptSet H ε :=
    image_subset_iff.2 fun z hz => h.sideMap_mem_keptSet hd hz
  have hsrc : R ⊆ (outerMap ι).source := fun z hz =>
    ⟨hne z hz, h.isCapOff.subset_source (hkept ⟨z, hz, rfl⟩)⟩
  have hoff : ∀ z ∈ R, outerMap ι z ∈ Q.off := fun z hz =>
    (h.outerMap_mem_off_iff (hsrc hz)).2 (connectedComponentIn_subset _ _ hz)
  have hRo : IsOpen R := ((DomainFiniteness.isClosed_alphaSet H).union
    (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn
  refine ⟨hsrc, subset_antisymm ?_ ((isPreconnected_connectedComponentIn.image _
    ((outerMap ι).continuousOn.mono hsrc)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy)) (image_subset_iff.2 hoff)), ?_⟩
  · have hK : closure (sideMap H sideRadius_mem '' R) ⊆ keptSet H ε :=
      closure_minimal hkept (isClosed_keptSet h.radius_mem)
    have hKc : IsClosed (ι '' closure (sideMap H sideRadius_mem '' R)) :=
      (isClosed_closure.isCompact.image_of_continuousOn
        (ι.continuousOn.mono (hK.trans h.isCapOff.subset_source))).isClosed
    -- the closure adds only curves
    have hadd : ι '' closure (sideMap H sideRadius_mem '' R) ∩ Q.off ⊆ outerMap ι '' R := by
      rintro _ ⟨⟨g, hg, rfl⟩, hgo⟩
      rw [h.off_cellPair] at hgo
      have hgc : g ∉ circleSet (lowerCircle cap H) ∪
          (right cap H '' H.betaSet ∪ range (collar H)) := fun hm => hgo ⟨g, hm, rfl⟩
      have hgo' : g ∈ outer H := by
        refine ((closure_mono ?_).trans (Nice.closure_outer_subset H) hg).resolve_right
          fun hc => hgc (.inr (.inr hc))
        exact image_subset_iff.2 fun z hz => ⟨_, Nice.shift_mem H sideRadius_mem (hne z hz), rfl⟩
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (sideMap H sideRadius_mem).source,
          sideMap H sideRadius_mem z = g :=
        ⟨_, (sideMap H sideRadius_mem).map_target hgo', (sideMap H sideRadius_mem).right_inv hgo'⟩
      have hzc : z ∈ (H.alphaSet ∪ H.betaSet)ᶜ := fun hm => hgc
        (hm.imp (Nice.sideMap_mem_lower_iff H sideRadius_mem hz).2 (sideMap_mem_upper_iff hz).2)
      refine ⟨z, ?_, rfl⟩
      have hcl : z ∈ closure R := by
        refine mem_closure_iff.2 fun O hO hzO => ?_
        obtain ⟨_, ⟨z', ⟨hz'O, hz's⟩, rfl⟩, z'', hz'', he⟩ := mem_closure_iff.1 hg _
          ((sideMap H sideRadius_mem).isOpen_image_of_subset_source (hO.inter
            (sideMap H sideRadius_mem).open_source) inter_subset_right)
          ⟨z, ⟨hzO, hz⟩, rfl⟩
        exact ⟨z', hz'O, (sideMap H sideRadius_mem).injOn (hne z'' hz'') hz's he ▸ hz''⟩
      obtain ⟨z', hz', hz'R⟩ := mem_closure_iff.1 hcl _
        (((DomainFiniteness.isClosed_alphaSet H).union
          (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.connectedComponentIn (x := z))
        (mem_connectedComponentIn hzc)
      show z ∈ connectedComponentIn _ y
      rw [connectedComponentIn_eq hz'R, ← connectedComponentIn_eq hz']
      exact mem_connectedComponentIn hzc
    have hy' : y ∈ R := mem_connectedComponentIn hy
    refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      ((outerMap ι).isOpen_image_of_subset_source hRo hsrc) hKc.isOpen_compl ?_ ?_
      ⟨outerMap ι y, mem_connectedComponentIn (hoff y hy'), ⟨y, hy', rfl⟩⟩)
    · exact disjoint_left.2 fun q ⟨z, hz, hq⟩ hn =>
        hn (hq ▸ ⟨_, subset_closure ⟨z, hz, rfl⟩, rfl⟩)
    · intro q hq
      by_cases hc : q ∈ ι '' closure (sideMap H sideRadius_mem '' R)
      exacts [.inl (hadd ⟨hc, connectedComponentIn_subset _ _ hq⟩), .inr hc]
  · rintro ⟨z, hz, rfl⟩
    exact h.notMem_target (ι.map_source (hsrc hz).2)

/-- A point whose component in the capped surface holds one of the two points at which it is
capped off is in the region of the basepoint. -/
theorem IsClosing.mem_regionOf {g : GluedSurface cap H} (hg : g ∈ ι.source)
    (hgc : g ∉ circleSet (lowerCircle cap H) ∪ (right cap H '' H.betaSet ∪ range (collar H)))
    {z : GluedSurface cap H} (hz : z ∉ ι.source)
    (hzg : z ∈ connectedComponentIn (circleSet (lowerCircle cap H) ∪
      (right cap H '' H.betaSet ∪ range (collar H)))ᶜ g) :
    w ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf (ι g) := by
  have : CompactSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).compactSpace
  have hT : IsClosed (circleSet (lowerCircle cap H) ∪
      (right cap H '' H.betaSet ∪ range (collar H))) := by
    rw [← iUnion_closedLower, ← iUnion_closedUpper]
    exact (isClosed_iUnion_of_finite fun i => (isCompact_range
      ((closedLower_spec H).1 i).isEmbedding.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range
        ((closedUpper_spec H).1 j).isEmbedding.continuous).isClosed)
  have := h.isCapOff.subset_connectedComponentIn hT.isCompact h.curves_subset hg hgc
    (fun hs => hz (hs hzg)) h.notMem_target
  rwa [← h.off_cellPair] at this

/-- The region of a point in a region at the direction of the basepoint holds the basepoint. -/
theorem IsClosing.mem_regionOf_outerMap {y : H.Surface} (hys : y ∈ (outerMap ι).source)
    (hy : y ∉ H.alphaSet ∪ H.betaSet)
    (hd : ¬ Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay) :
    w ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf (outerMap ι y) := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y
  have hne : ∀ z ∈ R, z ≠ H.puncture := fun z hz e =>
    connectedComponentIn_subset _ _ hz (.inl (.inl (.inl e)))
  refine h.mem_regionOf hys.2 (fun hm => hy (hm.imp
    (Nice.sideMap_mem_lower_iff H sideRadius_mem hys.1).1 (sideMap_mem_upper_iff hys.1).1))
    h.sidePoint_notMem ((isPreconnected_connectedComponentIn.image _
      ((sideMap H sideRadius_mem).continuousOn.mono fun z hz =>
        (hne z hz : z ∈ (sideMap H sideRadius_mem).source))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy)) ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩ hm
    exact connectedComponentIn_subset _ _ hz (hm.imp
      (Nice.sideMap_mem_lower_iff H sideRadius_mem (hne z hz)).1
      (sideMap_mem_upper_iff (hne z hz)).1)
  · refine ⟨_, h.disc_subset hd ⟨3 / 4, mem_closedBall_self (by linarith [h.radius_mem.1]), rfl⟩,
      congrArg (right cap H) (Nice.shift_of_notMem H (by norm_num) fun hb => ?_)⟩
    have ht := mem_endChart_target H (z := (3 / 4 : ℂ)) (by norm_num)
    have hn := (Nice.mem_disc_iff H (H.endChart.map_target ht) (by norm_num : (5 / 8 : ℝ) < 1)).1
      (image_mono ball_subset_closedBall hb)
    rw [H.endChart.right_inv ht] at hn
    norm_num at hn

/-- The side of the cap is in the region of the basepoint. -/
theorem IsClosing.mem_regionOf_capSide {g : GluedSurface cap H} (hg : g ∈ ι.source)
    (hgc : g ∈ capSide H \ circleSet (lowerCircle cap H)) :
    w ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf (ι g) := by
  have hsub : capSide H \ circleSet (lowerCircle cap H) ⊆ (circleSet (lowerCircle cap H) ∪
      (right cap H '' H.betaSet ∪ range (collar H)))ᶜ := by
    rintro z ⟨hz, hl⟩ (hm | ⟨x, hx, rfl⟩ | hm)
    exacts [hl hm, hz (.inl (right_mem_outer_of_notMem H (notMem_source_of_mem_betaSet H hx))),
      hz (.inr hm)]
  exact h.mem_regionOf hg (hsub hgc) h.gluedBasepoint_notMem
    ((Nice.isPreconnected_capSide_diff H).subset_connectedComponentIn hgc hsub
      (Nice.gluedBasepoint_mem H))

/-- **There are no other regions away from the basepoint.** -/
theorem IsClosing.exists_outerMap_of_notMem {q : Y}
    (hq : q ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).off)
    (hw : w ∉ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf q) :
    ∃ y, y ∉ H.alphaSet ∪ H.betaSet ∧
      Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay ∧
      outerMap ι y = q := by
  have hqt : q ∈ ι.target := by
    by_contra hn
    refine hw (h.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn hn ?_
      h.notMem_target)
    rw [h.off_cellPair]
    rintro z hz ⟨x, hx, rfl⟩
    exact hz (ι.map_source (h.curves_subset hx))
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ ι.source, ι g = q := ⟨_, ι.map_target hqt, ι.right_inv hqt⟩
  rw [h.off_cellPair] at hq
  have hgc : g ∉ circleSet (lowerCircle cap H) ∪
      (right cap H '' H.betaSet ∪ range (collar H)) := fun hm => hq ⟨g, hm, rfl⟩
  have hgo : g ∈ outer H := by
    by_contra hn
    exact hw (h.mem_regionOf_capSide hg
      ⟨fun hm => hm.elim hn fun hc => hgc (.inr (.inr hc)), fun hl => hgc (.inl hl)⟩)
  obtain ⟨y, hys, rfl⟩ : ∃ y ∈ (sideMap H sideRadius_mem).source,
      sideMap H sideRadius_mem y = g :=
    ⟨_, (sideMap H sideRadius_mem).map_target hgo, (sideMap H sideRadius_mem).right_inv hgo⟩
  have hyc : y ∉ H.alphaSet ∪ H.betaSet := fun hm => hgc
    (hm.imp (Nice.sideMap_mem_lower_iff H sideRadius_mem hys).2 (sideMap_mem_upper_iff hys).2)
  exact ⟨y, hyc, by_contra fun hd => hw (h.mem_regionOf_outerMap ⟨hys, hg⟩ hyc hd), rfl⟩

end FloerTheory.BorderedUniqueness.Extend

end

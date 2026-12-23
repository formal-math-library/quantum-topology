/-
The based diagram closed by the peripheral circle.
-/
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.Capping
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.Components
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The closed diagram

The capped surface of a bordered diagram is capped off at the point on the side of the diagram
and at the basepoint of the glued diagram, with one basepoint in the new cap.  The α-circles with
the glued arcs and the β-circles with the collar then are the families of a based diagram with
one basepoint.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.closedDiagram`: the diagram.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_closing`: the surface exists.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.mem_component`: components hold the basepoint.
-/

open scoped Manifold ContDiff
open Set Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing FarFloer.Based
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable (H : AnalyticBorderedDiagram torusCircle) (ε : ℝ)

/-- A small radius and a capped surface with a basepoint in the new cap. -/
structure IsClosing {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    (ι : OpenPartialHomeomorph (GluedSurface cap H) Y) (w : Y) : Prop where
  /-- The radius is small. -/
  radius_mem : ε ∈ Ioo (0 : ℝ) (1 / 16)
  /-- The disc misses the curves. -/
  disjoint_curves :
    Disjoint (H.endChart.symm '' closedBall (3 / 4) (2 * ε)) (H.alphaSet ∪ H.betaSet)
  /-- The surface is capped off around what is kept. -/
  isCapOff : Surface.CapOff.IsCapOff (keptSet H ε) ι
  /-- The point on the side of the diagram is cut away. -/
  sidePoint_notMem : sidePoint H ∉ ι.source
  /-- So is the basepoint of the glued diagram. -/
  gluedBasepoint_notMem : gluedBasepoint cap H ∉ ι.source
  /-- The basepoint is in the new cap. -/
  notMem_target : w ∉ ι.target

/-- **The surface exists.** -/
theorem exists_closing : ∃ (ε : ℝ) (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
    (_ : RiemannSurface Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
    (ι : OpenPartialHomeomorph (GluedSurface cap H) Y) (w : Y), IsClosing H ε ι w := by
  have : CompactSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).compactSpace
  have : ConnectedSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).connectedSpace
  obtain ⟨ε, hε, hd⟩ := exists_radius H
  have hkept : Disjoint (keptSet H ε) {sidePoint H, gluedBasepoint cap H} := by
    refine disjoint_right.2 ?_
    rintro _ (rfl | rfl)
    exacts [sidePoint_notMem_keptSet hε, gluedBasepoint_notMem_keptSet]
  obtain ⟨Y, _, _, _, _, _, ι, hι, hdis⟩ := exists_capping (toFinite _)
    (insert_nonempty _ _) (isClosed_keptSet (H := H) hε) hkept
  obtain ⟨w, hw⟩ := hι.isConnected_compl.nonempty
  exact ⟨ε, Y, _, _, ‹_›, ‹_›, ‹_›, ι, w, hε, hd, hι,
    disjoint_right.1 hdis (mem_insert _ _), disjoint_right.1 hdis (Or.inr rfl), hw⟩

variable {H ε} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  [CompactSpace Y] {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {w : Y}

namespace IsClosing

variable (h : IsClosing H ε ι w)
include h

omit [RiemannSurface Y] [CompactSpace Y] in
/-- The lower circles are kept. -/
theorem range_closedLower_subset (i : Fin (H.alphaCount + 2)) :
    range (closedLower H i) ⊆ keptSet H ε :=
  ((subset_iUnion (fun i => range (closedLower H i)) i).trans (iUnion_closedLower H).subset).trans
    (range_subset_keptSet h.radius_mem h.disjoint_curves).1

omit [RiemannSurface Y] [CompactSpace Y] in
/-- The upper circles are kept. -/
theorem range_closedUpper_subset (j : Fin (H.alphaCount + 2)) :
    range (closedUpper H j) ⊆ keptSet H ε :=
  ((subset_iUnion (fun j => range (closedUpper H j)) j).trans (iUnion_closedUpper H).subset).trans
    (range_subset_keptSet h.radius_mem h.disjoint_curves).2

/-- **Components hold the basepoint** when in the capped surface they hold one of the two
points. -/
theorem mem_component {T : Set (GluedSurface cap H)} (hT : IsClosed T) (hTK : T ⊆ keptSet H ε)
    (hreach : ∀ x ∉ T, sidePoint H ∈ connectedComponentIn Tᶜ x ∨
      gluedBasepoint cap H ∈ connectedComponentIn Tᶜ x) {p : Y} (hp : p ∉ ι '' T) :
    w ∈ connectedComponentIn (ι '' T)ᶜ p := by
  have : CompactSpace (GluedSurface cap H) := (isOfType_gluedSurface cap H).compactSpace
  refine mem_connectedComponentIn_capping h.isCapOff hT (hTK.trans h.isCapOff.subset_source)
    (fun x _ hx => ?_) h.notMem_target hp
  rcases hreach x hx with h' | h'
  exacts [⟨_, h', h.sidePoint_notMem⟩, ⟨_, h', h.gluedBasepoint_notMem⟩]

omit [RiemannSurface Y] [CompactSpace Y] in
/-- The basepoint is off the images of kept sets. -/
theorem notMem_image {T : Set (GluedSurface cap H)} (hTK : T ⊆ keptSet H ε) : w ∉ ι '' T := by
  rintro ⟨x, hx, rfl⟩
  exact h.notMem_target (ι.map_source (h.isCapOff.subset_source (hTK hx)))

end IsClosing

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] in
/-- The union of the images is the image of the union. -/
theorem iUnion_range_comp {n : ℕ} (f : GluedSurface cap H → Y)
    (c : Fin n → Circle → GluedSurface cap H) :
    (⋃ i, range (f ∘ c i)) = f '' ⋃ i, range (c i) := by
  simp only [range_comp, image_iUnion]

/-- **The diagram closed by the peripheral circle.** -/
def closedDiagram [ConnectedSpace Y] (h : IsClosing H ε ι w) : BasedDiagram where
  genus := (StableMappingClass.Moduli.exists_isOfType Y).choose
  k := 1
  d := H.alphaCount + 2
  d_pos := Nat.succ_pos _
  Surface := Y
  isOfType := (StableMappingClass.Moduli.exists_isOfType Y).choose_spec
  lower i := ι ∘ closedLower H i
  upper j := ι ∘ closedUpper H j
  w _ := w
  lower_isSmoothEmbedding i := isSmoothEmbedding_capping h.isCapOff ((closedLower_spec H).1 i)
    (h.range_closedLower_subset i)
  upper_isSmoothEmbedding j := isSmoothEmbedding_capping h.isCapOff ((closedUpper_spec H).1 j)
    (h.range_closedUpper_subset j)
  lower_disjoint i i' hii := by
    show Disjoint (range (ι ∘ closedLower H i)) (range (ι ∘ closedLower H i'))
    rw [range_comp, range_comp]
    exact ((closedLower_spec H).2 hii).image ι.injOn
      ((h.range_closedLower_subset i).trans h.isCapOff.subset_source)
      ((h.range_closedLower_subset i').trans h.isCapOff.subset_source)
  upper_disjoint j j' hjj := by
    show Disjoint (range (ι ∘ closedUpper H j)) (range (ι ∘ closedUpper H j'))
    rw [range_comp, range_comp]
    exact ((closedUpper_spec H).2 hjj).image ι.injOn
      ((h.range_closedUpper_subset j).trans h.isCapOff.subset_source)
      ((h.range_closedUpper_subset j').trans h.isCapOff.subset_source)
  transverse i j s t he := transverse_capping h.isCapOff ((closedLower_spec H).1 i)
    ((closedUpper_spec H).1 j) (h.range_closedLower_subset i) (h.range_closedUpper_subset j) he
    (closed_crosses H i j s t)
  w_injective := injective_of_subsingleton _
  w_notMem _ := by
    rw [iUnion_range_comp, iUnion_range_comp]
    exact fun hm => hm.elim (h.notMem_image (iUnion_subset h.range_closedLower_subset))
      (h.notMem_image (iUnion_subset h.range_closedUpper_subset))
  lower_component p hp := by
    rw [iUnion_range_comp] at hp ⊢
    exact ⟨0, h.mem_component (isClosed_iUnion_of_finite fun i => (isCompact_range
        ((closedLower_spec H).1 i).isEmbedding.continuous).isClosed)
      (iUnion_subset h.range_closedLower_subset) (fun x hx => .inr (reach_closedLower hx)) hp,
      fun _ _ => Subsingleton.elim _ _⟩
  upper_component p hp := by
    rw [iUnion_range_comp] at hp ⊢
    exact ⟨0, h.mem_component (isClosed_iUnion_of_finite fun j => (isCompact_range
        ((closedUpper_spec H).1 j).isEmbedding.continuous).isClosed)
      (iUnion_subset h.range_closedUpper_subset)
      (fun x hx => reach_closedUpper h.radius_mem h.disjoint_curves hx) hp,
      fun _ _ => Subsingleton.elim _ _⟩

/-- The only basepoint. -/
theorem range_w_closedDiagram [ConnectedSpace Y] (h : IsClosing H ε ι w) :
    range (closedDiagram h).w = {w} :=
  have : Nonempty (Fin (closedDiagram h).k) := ⟨⟨0, one_pos⟩⟩
  range_const

end FloerTheory.BorderedUniqueness.Extend

end

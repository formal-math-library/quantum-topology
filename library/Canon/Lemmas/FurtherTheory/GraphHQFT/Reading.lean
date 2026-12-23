/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingImage

/-!
# Readings of coloured graphs

A coloured graph that fills a surface is read along a system of tracks as a filling in the sense of
`FieldTheoryResults.SurgeryHQFT.Filling`.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Reading`: a system of tracks with the colours and
  morphisms of the graph along it.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Reading.toFilling`: the filling that is read.

## Main results

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.IsComposite.exists_reading`,
  `FurtherTheory.GraphHQFT.ColouredMappedGraph.IsUnion.exists_reading`: readings of composites and
  of disjoint unions.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredMappedGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A **reading** of a coloured graph: a system of tracks in the target, given by paths to the
starts of the arcs and to the coupons, with the colours and morphisms of the graph along it. -/
structure Reading (P : ColouredMappedGraph S φ) where
  /-- The tracks of the arcs. -/
  arcTrack (r : Fin P.graph.arcs) : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))
  /-- The tracks of the coupons. -/
  couponTrack (c : Fin P.graph.coupons) :
    Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))
  /-- The paths to the starts of the arcs. -/
  arcPath (r : Fin P.graph.arcs) :
    Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))
  mk_arcPath (r : Fin P.graph.arcs) :
    .mk (arcPath r) = (arcTrack r).trans (.mk (MappedGraph.startPath r))
  /-- The paths to the coupons. -/
  couponPath (c : Fin P.graph.coupons) : Path x (P.map (P.graph.copy (.inr c)))
  mk_couponPath (c : Fin P.graph.coupons) : .mk (couponPath c) = couponTrack c
  /-- The colours of the arcs. -/
  colour : Fin P.graph.arcs → C
  colour_mem (r : Fin P.graph.arcs) :
    S.grading.component (MappedGraph.imageDegree φ (arcTrack r)) (colour r)
  /-- The morphisms of the coupons. -/
  hom (c : Fin P.graph.coupons) : systemObj φ S arcTrack colour (couponTrack c) false ⟶
    systemObj φ S arcTrack colour (couponTrack c) true
  /-- The colours and morphisms are those of the graph. -/
  frame : P.colouring.Frame arcTrack colour couponTrack hom

section Tracks

variable {P : ColouredMappedGraph S φ} (t : P.TrackSystem)

theorem colour_track_mem (r : Fin P.graph.arcs) :
    S.grading.component (MappedGraph.imageDegree φ (MappedGraph.image (t (.inl r)).2))
      (P.colouring.colour (t (.inl r)).2) := by
  rw [MappedGraph.imageDegree_image]
  exact P.colouring.colour_mem _

variable {t}
  {A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (MappedGraph.image (t (.inl r)).2).trans (.mk (MappedGraph.startPath r)))
  {T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = MappedGraph.image (t (.inr c)).2)

/-- The reading along a system of tracks in the manifold. -/
def Reading.ofTracks : P.Reading where
  arcTrack r := MappedGraph.image (t (.inl r)).2
  couponTrack c := MappedGraph.image (t (.inr c)).2
  arcPath := A
  mk_arcPath := hA
  couponPath := T
  mk_couponPath := hT
  colour r := P.colouring.colour (t (.inl r)).2
  colour_mem := colour_track_mem t
  hom := P.colouring.homOfTracks fun e => (t e).2
  frame := P.colouring.frameOfTracks fun e => (t e).2

end Tracks

/-- Every coloured graph has a reading. -/
instance (P : ColouredMappedGraph S φ) : Nonempty P.Reading := by
  choose p t using fun e => P.exists_track e
  obtain ⟨⟨_, hA⟩, _, hT⟩ := MappedGraph.exists_paths (P := P.toMappedGraph)
    (fun r => MappedGraph.image (t (.inl r)).some) (fun c => MappedGraph.image (t (.inr c)).some)
  exact ⟨.ofTracks (t := fun e => ⟨p e, (t e).some⟩) hA hT⟩

/-- The filling that is read. -/
def Reading.toFilling {P : ColouredMappedGraph S φ} (r : P.Reading) (hP : P.IsFilling) :
    FieldTheoryResults.SurgeryHQFT.Filling S φ :=
  MappedGraph.toFilling r.mk_arcPath r.mk_couponPath φ r.colour_mem r.hom hP

/-- An embedded graph is read along the tracks of the large one. -/
theorem Embedding.exists_reading {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
    (E : P.Embedding Q j) (hP : P.IsFilling) (hQ : Q.IsFilling) (r' : Q.Reading) : ∃ (r : P.Reading)
    (F : (r.toFilling hP).GraphImage (r'.toFilling hQ) j),
      F.index = E.coupon := by
  obtain ⟨τ, σ, A, hA, T, hT, U, hU, m, f, F, h⟩ := E.exists_graphImage hP hQ r'.mk_arcPath
    r'.mk_couponPath r'.colour_mem r'.hom r'.frame
  exact ⟨⟨τ, σ, A, hA, T, hT, U, hU, m, f⟩, F, h⟩

end FurtherTheory.GraphHQFT.ColouredMappedGraph

/-
Fillings are readings of coloured graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading

/-!
# Fillings as readings of coloured graphs

## Main results

* `FurtherTheory.GraphHQFT.ColouredMappedGraph.exists_reading_ofFilling`: a filling is read from its
  coloured graph along a system of tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.ColouredMappedGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Fillings are readings of coloured graphs.**  A filling whose graph misses the closed
components of the manifold is read from a coloured graph that fills the surface: along some system
of tracks this graph has the coupons, arcs, colours and morphisms of the filling. -/
theorem exists_reading_ofFilling (P : FieldTheoryResults.SurgeryHQFT.Filling S φ)
    (hP : ∀ w ∈ P.graph.support,
      ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W)) :
    ∃ (r : (ofFilling P hP).Reading)
      (F : (r.toFilling (MappedGraph.isFilling_ofFilling P hP)).GraphImage P id),
      Function.Bijective F.index :=
  ⟨⟨_, _, _, MappedGraph.mk_startTrack P hP, _, fun _ => rfl, _, MappedGraph.arcColour_mem P hP,
    MappedGraph.couponHom P hP, Colouring.frameOfSystem _ _ _ _ _⟩,
    MappedGraph.graphImageOfFilling P hP, Function.bijective_id⟩

end FurtherTheory.GraphHQFT.ColouredMappedGraph

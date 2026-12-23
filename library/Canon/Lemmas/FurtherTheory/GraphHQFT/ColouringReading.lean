/-
Colourings along systems of tracks are readings of coloured graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingReading

/-!
# Colourings along systems of tracks

## Main results

* `FieldTheoryResults.SurgeryHQFT.Colouring.exists_reading`: a colouring given along a system of tracks comes
  from a colouring along all tracks.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Colourings along a system of tracks come from colourings along all tracks.**  A colouring `c`
of the graph of `P` is read, along some system of tracks, from the coloured graph `ofFilling`, which
has colours and morphisms along all its tracks. -/
theorem Colouring.exists_reading (P : Filling S φ) (c : Colouring S φ P.graph P.map)
    (hP : ∀ w ∈ P.graph.support,
      ¬ Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary P.bare.W)) :
    ∃ (r : (ColouredMappedGraph.ofFilling { P with colouring := c } hP).Reading)
      (F : (r.toFilling (MappedGraph.isFilling_ofFilling { P with colouring := c } hP)).GraphImage
        { P with colouring := c } id), Function.Bijective F.index :=
  ColouredMappedGraph.exists_reading_ofFilling { P with colouring := c } hP

end FieldTheoryResults.SurgeryHQFT

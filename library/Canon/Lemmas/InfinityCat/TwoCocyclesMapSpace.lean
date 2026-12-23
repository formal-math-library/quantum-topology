import Canon.AlgebraicTopology.Quasicategory.MapSpace
import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Mapping spaces of the simplicial set of two-cocycles

The simplicial set of two-cocycles has one vertex and one edge, so each of its mapping spaces
has one vertex: it is connected, although it is not contractible.

## Main results

* `InfinityCat.TwoCocyclesMapSpace.subsingleton_vertex`: a mapping space has one vertex.
* `InfinityCat.TwoCocyclesMapSpace.subsingleton_π₀`: a mapping space has one component at most.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Limits HigherCat

namespace InfinityCat

namespace TwoCocyclesMapSpace

/-- A mapping space of the simplicial set of two-cocycles has at most one vertex. -/
theorem subsingleton_vertex (a b : (twoCocycles : SSet.{0}) _⦋0⦌) :
    Subsingleton ((SSet.mapSpace (twoCocycles : SSet.{0}) a b) _⦋0⦌) := by
  refine ⟨fun p q => SSet.yonedaEquiv.symm.injective ?_⟩
  have : ((Δ[1] : SSet.{0}) ⊗ Δ[0]).HasDimensionLE (1 + 0) := inferInstance
  exact pullback.hom_ext
    (MonoidalClosed.uncurry_injective (twoCocycles_hom_ext_of_hasDimensionLT _ _))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A mapping space of the simplicial set of two-cocycles has at most one component. -/
theorem subsingleton_π₀ (a b : (twoCocycles : SSet.{0}) _⦋0⦌) :
    Subsingleton (π₀ (SSet.mapSpace (twoCocycles : SSet.{0}) a b)) := by
  have := subsingleton_vertex a b
  exact π₀.mk_surjective.subsingleton

end TwoCocyclesMapSpace

end InfinityCat

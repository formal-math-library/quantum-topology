import Canon.InfinityCat.CoherentNerve

/-!
# Edges of homotopy coherent nerves along simplicial functors

* `FurtherNotions.comp_edge`: a simplicial functor carries the edge of a morphism to the edge of its
  image, also between categories of different sizes.
-/

universe u w v

open CategoryTheory Simplicial Opposite

namespace FurtherNotions

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- A simplicial functor carries the edge of a morphism to the edge of its image. -/
theorem comp_edge (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    EnrichedFunctor.comp SSet ((CoherentNerve.ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) F =
      (CoherentNerve.ofNerve D).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CoherentNerve.underlying F).map f)) := by
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun g => CoherentNerve.ofOrderFunctor (C := D)
    (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ g)) ?_
  refine (CoherentNerve.underlying_comp_map _ _ _).trans ?_
  exact congrArg (CoherentNerve.underlying F).map
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)

end FurtherNotions

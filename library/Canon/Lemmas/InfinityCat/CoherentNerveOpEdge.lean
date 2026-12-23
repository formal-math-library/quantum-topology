import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentNerveOp

/-!
# Edges of the coherent nerve of an opposite category

The coherent nerve of the opposite of a simplicial category is the opposite of its coherent nerve,
and the edge of a morphism corresponds to that of the opposite morphism.

## Main results

* `CoherentNerve.opNerveIso_inv_app_nerveEdge`
* `CoherentNerve.opNerveIso_inv_mapOfEnriched_nerveEdge`
* `CoherentNerve.opFunctor_map_nerveEdge`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The edge of a morphism, read in the nerve of the opposite category, is that of the opposite
morphism. -/
theorem opNerveIso_inv_app_nerveEdge {X Y : C} (f : X ⟶ Y) :
    (opNerveIso C).inv.app (op ⦋1⦌) (opObjEquiv.symm (nerveEdge f).edge) =
      (nerveEdge f.op).edge := by
  let σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    ofOrderFunctor (down.{v} 1 ⋙ ComposableArrows.mk₁ f)
  refine (eq_ofOrderFunctor_mk₁ (reverseFunctor σ)).trans
    (congrArg ((ofNerve Cᵒᵖ).app (op ⦋1⦌)) (congrArg ComposableArrows.mk₁ (Eq.trans ?_
      (congrArg Quiver.Hom.op (underlying_ofOrderFunctor_map_edgePath
        (down.{v} 1 ⋙ ComposableArrows.mk₁ f) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))))
  rw [underlying_map, underlying_map]
  exact (homEquiv' (op Y) (op X)).symm_apply_eq.2 ((homEquiv' X Y).apply_symm_apply _).symm

/-- A simplicial functor from the opposite category, as a functor of the opposite infinity-category,
on the edge of a morphism. -/
theorem opNerveIso_inv_mapOfEnriched_nerveEdge (G : EnrichedFunctor SSet.{v} Cᵒᵖ D) {X Y : C}
    (f : X ⟶ Y) :
    ((opNerveIso C).inv ≫ mapOfEnriched G).app (op ⦋1⦌) (opObjEquiv.symm (nerveEdge f).edge) =
      (nerveEdge ((underlying G).map f.op)).edge :=
  (congrArg ((mapOfEnriched G).app _) (opNerveIso_inv_app_nerveEdge f)).trans
    (nerveEdge_map G f.op)

/-- The opposite of the functor of a simplicial functor, on the edge of a morphism. -/
theorem opFunctor_map_nerveEdge (R : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    (opFunctor.map (mapOfEnriched R)).app (op ⦋1⦌) (opObjEquiv.symm (nerveEdge f).edge) =
      opObjEquiv.symm (nerveEdge ((underlying R).map f)).edge :=
  congrArg opObjEquiv.symm (nerveEdge_map R f)

end CoherentNerve

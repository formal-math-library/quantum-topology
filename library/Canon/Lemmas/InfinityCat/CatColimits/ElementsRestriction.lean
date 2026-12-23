import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Elements of a restricted diagram

For a map of shapes the elements of the restricted diagram map to the elements of the diagram, by
the same diagrams over the image simplices.  This map is compatible with the cocones into
elements and keeps transport edges.

## Main definitions and results

* `InfinityCat.elementsPull`: the map of elements, with `InfinityCat.elementsPull_coconeElement`
  and `InfinityCat.isTransportEdge_elementsPull`.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet
  CartesianMonoidalCategory CoherentNerve

namespace InfinityCat

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K K' : SSet.{v}} (r : K' ⟶ K)
  (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- The elements of a restricted diagram map to those of the diagram. -/
noncomputable def elementsPull :
    elements F (SSet.uliftFunctor.{u, v}.map r ≫ p) ⟶ elements F p where
  app d := ↾fun x => (⟨r.app d x.1, x.2⟩ : elements.Simplex F p d)
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => elements.Simplex.ext F p
      (NatTrans.naturality_apply r θ x.1) ?_
    exact (eqRec_heq _ _).trans (eqRec_heq _ _).symm

/-- Simplices of elements over equal values with equal diagrams go to one simplex. -/
theorem elementsPull_coconeElement {e d : SimplexCategoryᵒᵖ} (σ : K'.obj e)
    (j : ULift.{v} (Fin (e.unop.len + 1)))
    (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : (F.obj ((coconeValue (SSet.uliftFunctor.{u, v}.map r ≫ p) σ).obj ⟨j⟩)).obj d) :
    (elementsPull F r p).app d (coconeElement F (SSet.uliftFunctor.{u, v}.map r ≫ p) σ j s x) =
      coconeElement F p (r.app e σ) j s x :=
  elements.Simplex.ext F p
    (show r.app d (K'.map (lastOperator s) σ) = K.map (lastOperator s) (r.app e σ) from
      NatTrans.naturality_apply r (lastOperator s) σ)
    ((elements.mkSimplex_heq F (SSet.uliftFunctor.{u, v}.map r ≫ p) σ (lastOperator s) _).trans
      (elements.mkSimplex_heq F p (r.app e σ) (lastOperator s) _).symm)

/-- The map of elements keeps and reflects transport edges. -/
theorem isTransportEdge_elementsPull (c : (elements F (SSet.uliftFunctor.{u, v}.map r ≫ p)) _⦋1⦌) :
    IsTransportEdge F p ((elementsPull F r p).app _ c) ↔
      IsTransportEdge F (SSet.uliftFunctor.{u, v}.map r ≫ p) c :=
  Iff.rfl

end General

end InfinityCat

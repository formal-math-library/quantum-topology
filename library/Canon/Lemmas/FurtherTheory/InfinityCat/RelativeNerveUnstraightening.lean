import Canon.Lemmas.InfinityCat.CatElements.StrictDiagrams
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# The unstraightening of a strict diagram is its relative nerve

For a functor `G` from a small category `I` to infinity-categories, the nerve of `I` relative to
`G` is classified by the diagram of `G`: the elements of that diagram are equivalent over the
nerve of `I` to the relative nerve (Lurie, *Higher topos theory*, Proposition 3.2.5.21).

## Main definitions and results

* `FurtherTheory.InfinityCat.underPush G i`: the objects of `G i`, pushed along the maps out
  of `i`.
* `FurtherTheory.InfinityCat.exists_isClassifyingEquivalence_relativeNerve`: the classification.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.Monadicity
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace FurtherTheory.InfinityCat

variable {I : Type} [SmallCategory I] (G : I ⥤ CatObj.{0})

/-- The simplicial sets underlying the values of a functor to infinity-categories. -/
def values : I ⥤ SSet.{0} where
  obj i := (G.obj i).carrier
  map f := G.map f
  map_id i := G.map_id i
  map_comp f g := G.map_comp f g

/-- The values are infinity-categories. -/
theorem quasicategory_values (i : I) : Quasicategory ((values G).obj i) :=
  (G.obj i).toQCat.property

/-- The objects of the value at `i` act on the maps out of `i`, by pushing forward into the
relative nerve. -/
def underPush (i : I) : (G.obj i).carrier ⊗ nerve (Under i) ⟶ relativeNerve (values G) where
  app n := ↾fun p =>
    ({ chain := (p.2 : ComposableArrows (Under i) n.unop.len) ⋙ Under.forget i
       family := fun k θ => ((values G).map
        ((p.2 : ComposableArrows (Under i) n.unop.len).obj
          (θ.toOrderHom (Fin.last k.len))).hom).app (op k) ((G.obj i).carrier.map θ.op p.1)
       compat := fun k l ψ θ => by
        refine Eq.trans ?_ (NatTrans.naturality_apply ((values G).map _) ψ.op _)
        refine ((Functor.map_comp_apply ((values G) ⋙ (evaluation _ _).obj (op l))
          _ _ _).symm).trans ?_
        refine congrArg₂ (fun g x => ((values G).map g).app (op l) x)
          (Under.w _) ?_
        exact Functor.map_comp_apply (G.obj i).carrier θ.op ψ.op p.1 } :
      RelativeNerveSimplex (values G) n.unop)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => RelativeNerveSimplex.ext ?_ ?_
    · rfl
    · refine heq_of_eq (funext fun k => funext fun θ => ?_)
      exact congrArg (((values G).map _).app (op k))
        (Functor.map_comp_apply (G.obj i).carrier φ θ.op p.1).symm

/-- The pushed objects lie over the maps. -/
theorem underPush_proj (i : I) :
    underPush G i ≫ relativeNerve.proj (values G) = snd _ _ ≫ nerveMap (Under.forget i) :=
  rfl

/-- Pushing forward is natural in the starting object. -/
theorem underPush_natural {i j : I} (f : i ⟶ j) :
    (show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f) ▷ nerve (Under j) ≫ underPush G j =
      (G.obj i).carrier ◁ nerveMap (Under.map f) ≫ underPush G i := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine RelativeNerveSimplex.ext ?_ ?_
  · rfl
  · refine heq_of_eq (funext fun k => funext fun θ => ?_)
    refine (congrArg (((values G).map _).app (op k))
      (NatTrans.naturality_apply ((values G).map f) θ.op p.1).symm).trans ?_
    exact (Functor.map_comp_apply ((values G) ⋙ (evaluation _ _).obj (op k)) _ _ _).symm

/-- **The relative nerve of a diagram of infinity-categories is classified by the diagram**: the
elements of the diagram are equivalent to it over the nerve of the indices. -/
theorem exists_isClassifyingEquivalence_relativeNerve :
    ∃ f : elements CatObj.forget (strictDiagram G) ⟶ relativeNerve (values G),
      IsClassifyingEquivalence (strictDiagram G) (relativeNerve.proj (values G)) f := by
  have hG := quasicategory_values G
  have hc : ∀ (i : I) (x : (G.obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌),
      (G.obj i).carrier.IsInvertibleEdge x →
        IsCoCartesianEdge (relativeNerve.proj (values G)) ((underPush G i).app _ (x, v)) := by
    intro i x v hx
    have := hG i
    refine isCoCartesianEdge_proj hG _ ?_
    obtain ⟨J⟩ := hx
    refine SSet.JoyalHorn.nonempty_invStruct_of_edge_eq ?_
      ⟨J.map ((values G).map ((v : ComposableArrows (Under i) 1).obj (Fin.last 1)).hom)⟩
    change _ = ((values G).map (𝟙 _)).app _
      (((values G).map _).app _ ((G.obj i).carrier.map (𝟙 _) x))
    rw [(values G).map_id, Functor.map_id_apply]
    rfl
  have hi : ∀ i : I, ∃ J : (G.obj i).carrier ⟶
      (fibre (relativeNerve.proj (values G))
        (nerveEquiv.symm i : (nerve I : SSet.{0}) _⦋0⦌) : SSet.{0}),
      IsEquivalence J ∧ J ≫ (fibre (relativeNerve.proj (values G))
        (nerveEquiv.symm i : (nerve I : SSet.{0}) _⦋0⦌)).ι =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ underPush G i := by
    intro i
    refine ⟨(valueToFibre (values G) (𝟙 _) i :), ?_, ?_⟩
    · exact @isEquivalence_of_isIso _ _ _ (fibreValueIso (values G) (𝟙 _) i).isIso_hom (hG i)
    · rfl
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram
    (Category.comp_id (relativeNerve.proj (values G)) ▸ isCoCartesianFibration_proj_comp hG (𝟙 _))
    (underPush G) (underPush_proj G) (underPush_natural G) hc hi
  exact ⟨f, hf⟩

end FurtherTheory.InfinityCat

end

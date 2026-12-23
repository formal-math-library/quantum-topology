import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# The double dual of an infinity-category

For a fixed quasicategory `V` the assignment `C ↦ Fun(Fun(C, V), V)` is a simplicial functor from
the simplicial category of infinity-categories to itself, covariant as it is precomposition with a
precomposition, and evaluation `C ⟶ Fun(Fun(C, V), V)` commutes with all simplices of the mapping
spaces.  So it gives an endomorphism of `Cat_∞` and a homotopy to it from the identity.  With `V`
the infinity-category of spaces, the closure of the values of evaluation under filtered colimits
is the Ind-completion, and it is functorial without a choice of extensions.

## Main definitions and results

* `InfinityCat.CatObj.doubleDual V`: the simplicial functor.
* `InfinityCat.toDoubleDual C E`: evaluation.
* `InfinityCat.CatObj.evaluation V`: evaluation as a morphism, with `InfinityCat.CatObj.isNatural_evaluation`.
* `InfinityCat.CatInfty.doubleDual V` and `InfinityCat.CatInfty.evaluation V`: the endomorphism of
  `CatInfty` and the homotopy from the identity.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- Evaluation: `c` goes to the functor of evaluation at `c`. -/
def toDoubleDual (C E : SSet.{u}) : C ⟶ (ihom ((ihom C).obj E)).obj E :=
  MonoidalClosed.curry ((β_ ((ihom C).obj E) C).hom ≫ (ihom.ev C).app E)

namespace CatObj

open CoherentNerve

/-- Composition with a simplex of maps `A ⟶ B`, as a simplex of maps `Fun(B, V) ⟶ Fun(A, V)`. -/
def preSimplex (A B V : SSet.{u}) :
    sHom A B ⟶ sHom ((ihom B).obj V) ((ihom A).obj V) where
  app d := ↾fun x =>
    { app := fun c f => ↾fun g => sComp ((sHom A B).map f x) (show (sHom B V).obj c from g)
      naturality := fun {c c'} h f => by
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        exact (congrArg (sComp · _) (Functor.map_comp_apply (sHom A B) f h x)).trans
          (sComp_map h ((sHom A B).map f x) (show (sHom B V).obj c from g)).symm }
  naturality d d' θ := by
    ext x
    refine Functor.functorHom_ext fun c f => ?_
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    exact (congrArg (sComp · _) (Functor.map_comp_apply (sHom A B) θ f x)).symm

/-- Composition with an identity is the identity. -/
theorem preSimplex_sId (A V : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (preSimplex A A V).app d (sId A d) = sId ((ihom A).obj V) d := by
  refine Functor.functorHom_ext fun c f => ?_
  rfl

/-- Composition with a composite is the composite of the compositions in the reverse order. -/
theorem preSimplex_sComp (A B C V : SSet.{u}) {d : SimplexCategoryᵒᵖ} (x : (sHom A B).obj d)
    (y : (sHom B C).obj d) :
    (preSimplex A C V).app d (sComp x y) =
      sComp ((preSimplex B C V).app d y) ((preSimplex A B V).app d x) := by
  refine Functor.functorHom_ext fun c f => ?_
  rfl

variable (V : CatObj.{u})

/-- The infinity-category of functors from the functors `C ⟶ V` to `V`. -/
def doubleDualObj (C : CatObj.{u}) : CatObj.{u} :=
  (⟨(ihom ((ihom C.carrier).obj V.carrier)).obj V.carrier, inferInstance⟩ : SSet.QCat.{u})

/-- The action of the double dual on the simplices of maps. -/
def doubleDualSimplex (A B : CatObj.{u}) :
    sHom A.carrier B.carrier ⟶ sHom (doubleDualObj V A).carrier (doubleDualObj V B).carrier :=
  preSimplex A.carrier B.carrier V.carrier ≫
    preSimplex ((ihom B.carrier).obj V.carrier) ((ihom A.carrier).obj V.carrier) V.carrier

/-- The double dual as a simplicial functor. -/
def doubleDual : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u} where
  obj := doubleDualObj V
  map A B :=
    coreMap (doubleDualSimplex V A B)
  map_id A := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl
  map_comp A B C := by
    ext d ⟨s, t⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl

/-- The restriction along a map, simplex by simplex, is the composition with that map. -/
theorem pre_app_eq_preSimplex {A B : SSet.{u}} (W : SSet.{u}) (f : A ⟶ B) :
    (MonoidalClosed.pre f).app W =
      (homEquiv' ((ihom B).obj W) ((ihom A).obj W)).symm
        ((preSimplex A B W).app _ (homEquiv' A B f)) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre]
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => ?_)
  obtain ⟨a, g⟩ := q
  rfl

/-- The morphism that the double dual assigns to a map is restriction along restriction along
the map. -/
theorem underlying_doubleDual_map {A B : CatObj.{u}} (f : A ⟶ B) :
    (CoherentNerve.underlying (doubleDual V)).map f =
      (MonoidalClosed.pre ((MonoidalClosed.pre (show A.carrier ⟶ B.carrier from f)).app
        V.carrier)).app V.carrier := by
  rw [CoherentNerve.underlying_map, pre_app_eq_preSimplex, pre_app_eq_preSimplex,
    Equiv.apply_symm_apply]
  rfl

/-- Evaluation as a morphism of infinity-categories from `C` to its double dual. -/
def evaluation (C : CatObj.{u}) :
    (EnrichedFunctor.id SSet.{u} CatObj.{u}).obj C ⟶ (doubleDual V).obj C :=
  toDoubleDual C.carrier V.carrier

/-- Evaluation commutes with all simplices of the mapping spaces. -/
theorem isNatural_evaluation :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} CatObj.{u}) (F₁ := doubleDual V)
      (evaluation V) := by
  intro A B d x
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  refine Functor.functorHom_ext fun c' h => ?_
  refine ConcreteCategory.hom_ext _ _ fun g => ?_
  let g' : (sHom B.carrier V.carrier).obj c' := g
  let x' : (sHom A.carrier B.carrier).obj d := x.1
  change g'.app c' (𝟙 _) (x'.app c' ((f ≫ h) ≫ 𝟙 _) (A.carrier.map h a)) =
    g'.app c' (𝟙 _) (B.carrier.map h (x'.app c f a))
  rw [Category.comp_id]
  exact congrArg (g'.app c' (𝟙 _)) (ConcreteCategory.congr_hom (x'.naturality h f) a)

end CatObj

namespace CatInfty

/-- The endomorphism of `CatInfty` given by the double dual. -/
def doubleDual (V : CatObj.{u}) : CatInfty.{u} ⟶ CatInfty.{u} :=
  CoherentNerve.mapOfEnriched (CatObj.doubleDual V)

/-- The homotopy from the identity of `CatInfty` to the double dual given by evaluation. -/
def evaluation (V : CatObj.{u}) : CatInfty.{u} ⊗ Δ[1] ⟶ CatInfty.{u} :=
  CoherentNerve.transformation (CatObj.evaluation V) (CatObj.isNatural_evaluation V)

/-- The infinity-category at a vertex of the double dual is that of functors of functors. -/
theorem obj_doubleDual (V : CatObj.{u}) (v : CatInfty.{u} _⦋0⦌) :
    (obj ((doubleDual V).app _ v)).obj =
      (ihom ((ihom (obj v).obj).obj V.carrier)).obj V.carrier :=
  rfl

/-- The functor at an edge of the double dual is restriction along the restriction along the
functor of the edge. -/
theorem mapOf_doubleDual (V : CatObj.{u}) (e : CatInfty.{u} _⦋1⦌) :
    (mapOf ((doubleDual V).app _ e)).hom =
      (MonoidalClosed.pre ((MonoidalClosed.pre (mapOf e).hom).app V.carrier)).app V.carrier := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) CatObj.{u} := e
  let p := CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  have h : (CoherentNerve.underlying (S.comp SSet (CatObj.doubleDual V))).map p =
      (CoherentNerve.underlying (CatObj.doubleDual V)).map ((CoherentNerve.underlying S).map p) := by
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    refine congrArg (homEquiv' _ _).symm ?_
    exact (congrArg (((CatObj.doubleDual V).map _ _).app _) (Equiv.apply_symm_apply _ _)).symm
  exact h.trans (CatObj.underlying_doubleDual_map V ((CoherentNerve.underlying S).map p))

/-- The homotopy starts at the identity. -/
theorem ι₀_comp_evaluation (V : CatObj.{u}) : ι₀ ≫ evaluation V = 𝟙 CatInfty.{u} :=
  (CoherentNerve.ι₀_comp_transformation _ _).trans CoherentNerve.mapOfEnriched_id

/-- The homotopy ends at the double dual. -/
theorem ι₁_comp_evaluation (V : CatObj.{u}) : ι₁ ≫ evaluation V = doubleDual V :=
  CoherentNerve.ι₁_comp_transformation _ _

/-- The edge of the homotopy at a vertex is that of evaluation. -/
theorem evaluation_app_edge (V : CatObj.{u}) (v : CatInfty.{u} _⦋0⦌) :
    (evaluation V).app (op ⦋1⦌) (CatInfty.{u}.σ 0 v, stdSimplex.objMk₁ 1) =
      (CoherentNerve.ofNerve CatObj.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (CatObj.evaluation V (EnrichedFunctor.obj v ⟨⟨0⟩⟩))) :=
  CoherentNerve.transformation_app_edge _ _ _

end CatInfty

end InfinityCat

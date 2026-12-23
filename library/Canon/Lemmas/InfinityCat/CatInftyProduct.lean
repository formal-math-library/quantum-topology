import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Tupled
import Canon.Lemmas.FurtherNotions.SpacesInCat

/-!
# The product on the infinity-category of infinity-categories

The product of infinity-categories is a simplicial functor of pairs.  That with a fixed second
factor is left adjoint to the functors out of this factor, so it preserves colimits.

## Main definitions and results

* `InfinityCat.CatProduct.product`: the product of a pair.
* `InfinityCat.CatProduct.tensorRight A`: the product with `A`.
* `InfinityCat.CatProduct.homFrom A`: the functors out of `A`.
* `InfinityCat.CatProduct.isColimitCocone_tensorRight`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
  FurtherNotions

noncomputable section

namespace InfinityCat.CatProduct

variable (A : CatObj.{u}) {X Y Z : CatObj.{u}} {d : SimplexCategoryᵒᵖ}

/-- The product of two infinity-categories. -/
def tensor (X Y : CatObj.{u}) : CatObj.{u} :=
  (⟨X.carrier ⊗ Y.carrier, quasicategory_tensorObj _ _⟩ : SSet.QCat.{u})

/-- The infinity-category of functors between two infinity-categories. -/
def hom (X Y : CatObj.{u}) : CatObj.{u} :=
  (⟨(ihom X.carrier).obj Y.carrier, inferInstance⟩ : SSet.QCat.{u})

/-- The products of simplices of functors. -/
def tensorMap (X Y X' Y' : CatObj.{u}) :
    (sHom X.carrier X'.carrier ⊗ sHom Y.carrier Y'.carrier : SSet.{u}) ⟶
      sHom (tensor X Y).carrier (tensor X' Y').carrier where
  app d := ↾fun s =>
    { app := fun c f => ↾fun p =>
        (CatFamily.evalSimplex s.1 c f p.1, CatFamily.evalSimplex s.2 c f p.2)
      naturality := fun φ f => by
        ext p
        refine Prod.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (Functor.HomObj.naturality s.1 φ f) p.1
        · exact ConcreteCategory.congr_hom (Functor.HomObj.naturality s.2 φ f) p.2 }
  naturality _ _ _ := rfl

/-- Products of equivalences are equivalences. -/
theorem tensorMap_mem_core {X Y X' Y' : CatObj.{u}} (s : (sHom X X').obj d)
    (t : (sHom Y Y').obj d) :
    (tensorMap X Y X' Y').app d (s.1, t.1) ∈ (core (sHom _ _)).obj d := fun e => by
  refine isInvertibleEdge_of_edge_eq ?_ ((IsInvertibleEdge.of_prod
    (e := Edge.mk' (X := (sHom X.carrier X'.carrier ⊗ sHom Y.carrier Y'.carrier : SSet.{u}))
      ((sHom _ _).map e.op s.1, (sHom _ _).map e.op t.1))
    (isInvertibleEdge_of_edge_eq rfl (s.2 e)) (isInvertibleEdge_of_edge_eq rfl (t.2 e))).map
      (tensorMap X Y X' Y'))
  rfl

/-- The product of two infinity-categories, as a functor of pairs. -/
def product : EnrichedFunctor SSet.{u} (ObjectTuple 2 CatObj.{u}) CatObj.{u} where
  obj X := tensor (X.mem 0) (X.mem 1)
  map X Y :=
    { app := fun d => ↾fun f => ⟨_, tensorMap_mem_core
        ((show (ObjectTuple.homSpace X Y).obj d from f) 0)
        ((show (ObjectTuple.homSpace X Y).obj d from f) 1)⟩
      naturality := fun _ _ _ => rfl }
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl

/-- The constant functor at an infinity-category. -/
def constant : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u} where
  obj _ := A
  map _ _ :=
    { app := fun d => ↾fun _ => sId A d
      naturality := fun d d' θ => by
        ext x
        exact NatTrans.naturality_apply (eId SSet.{u} A) θ PUnit.unit }
  map_id _ := rfl
  map_comp _ _ _ := by
    ext d p
    exact (sId_comp _).symm

/-- The map of the constant functor is constant. -/
theorem mapOfEnriched_constant :
    mapOfEnriched (constant A) = SSet.const (CoherentNerve.vertexOf A) := by
  ext d S
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : CatObj.{u}, (sHom P Q).obj e)) ?_
  exact (constSimplex_id A e).symm

/-- The pairs with a fixed second member. -/
def pairWith : EnrichedFunctor SSet.{u} CatObj.{u} (ObjectTuple 2 CatObj.{u}) :=
  ObjectTuple.lift ![EnrichedFunctor.id SSet.{u} CatObj.{u}, constant A]

/-- The product with a fixed second factor. -/
def tensorRight : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u} :=
  (pairWith A).comp SSet.{u} product

/-- Composition of functors out of `A` with a simplex of functors. -/
def postcomp (X Y : CatObj.{u}) :
    sHom X.carrier Y.carrier ⟶ sHom (hom A X).carrier (hom A Y).carrier where
  app d := ↾fun x =>
    { app := fun c f => ↾fun g => sComp (show (sHom A.carrier X.carrier).obj c from g)
        ((sHom X.carrier Y.carrier).map f x)
      naturality := fun {c c'} h f => by
        refine ConcreteCategory.hom_ext _ _ fun g => ?_
        exact (congrArg (sComp _ ·) (Functor.map_comp_apply (sHom X.carrier Y.carrier) f h x)).trans
          (sComp_map h (show (sHom A.carrier X.carrier).obj c from g)
            ((sHom X.carrier Y.carrier).map f x)).symm }
  naturality d d' θ := by
    ext x
    refine Functor.functorHom_ext fun c f => ?_
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    exact (congrArg (sComp _ ·) (Functor.map_comp_apply (sHom X.carrier Y.carrier) θ f x)).symm

/-- The functors out of a fixed infinity-category. -/
def homFrom : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u} where
  obj X := hom A X
  map X Y := coreMap (postcomp A X Y)
  map_id X := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl
  map_comp X Y Z := by
    ext d ⟨s, t⟩
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    rfl

/-- The unit: an object `x` goes to `a ↦ (x, a)`. -/
def unit (X : CatObj.{u}) : (EnrichedFunctor.id SSet.{u} CatObj.{u}).obj X ⟶
    ((tensorRight A).comp SSet (homFrom A)).obj X :=
  MonoidalClosed.curry (β_ A.carrier X.carrier).hom

/-- The counit: evaluation. -/
def counit (Y : CatObj.{u}) : ((homFrom A).comp SSet (tensorRight A)).obj Y ⟶
    (EnrichedFunctor.id SSet.{u} CatObj.{u}).obj Y :=
  show (tensor (hom A Y) A).carrier ⟶ Y.carrier from
    (β_ ((ihom A.carrier).obj Y.carrier) A.carrier).hom ≫ (ihom.ev A.carrier).app Y.carrier

/-- The unit is natural. -/
theorem isNatural_unit : IsNatural (F₀ := EnrichedFunctor.id SSet.{u} CatObj.{u})
    (F₁ := (tensorRight A).comp SSet (homFrom A)) (unit A) := by
  intro X Y d x
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  refine Functor.functorHom_ext fun c' g => ?_
  refine ConcreteCategory.hom_ext _ _ fun a => ?_
  let x' : (sHom X.carrier Y.carrier).obj d := x.1
  have h := ConcreteCategory.congr_hom (x'.naturality g f) p
  exact Prod.ext h rfl

/-- The counit is natural. -/
theorem isNatural_counit : IsNatural (F₀ := (homFrom A).comp SSet (tensorRight A))
    (F₁ := EnrichedFunctor.id SSet.{u} CatObj.{u}) (counit A) := by
  intro X Y d x
  refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  obtain ⟨φ, a⟩ := p
  let x' : (sHom X.carrier Y.carrier).obj d := x.1
  let φ' : (sHom A.carrier X.carrier).obj c := φ
  exact congrArg (fun h => x'.app c h (φ'.app c (𝟙 c) a)) (Category.comp_id f).symm

/-- The morphism of a simplicial functor at a map is read off its vertex. -/
theorem underlying_map_eq (F : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u}) {f : X ⟶ Y}
    {g : F.obj X ⟶ F.obj Y}
    (h : (F.map X Y).app _ (homEquiv' X Y f) = homEquiv' (F.obj X) (F.obj Y) g) :
    (CoherentNerve.underlying F).map f = g := by
  rw [underlying_map]
  exact (congrArg _ h).trans (Equiv.symm_apply_apply _ _)

/-- The product with a fixed second factor is left adjoint to the functors out of it. -/
theorem exists_adjunction_tensorRight :
    Nonempty (InfinityCat.Adjunction (C := qcat CatObj.{u}) (D := qcat CatObj.{u})
      (ObjectProperty.homMk (mapOfEnriched (tensorRight A)))
      (ObjectProperty.homMk (mapOfEnriched (homFrom A)))) := by
  refine exists_adjunction _ _ (unit A) (isNatural_unit A) (counit A) (isNatural_counit A)
    (fun X => ?_) fun Y => ?_
  · refine (congrArg (fun z => z ≫ counit A ((tensorRight A).obj X))
      (underlying_map_eq (tensorRight A) (g := show (tensor X A).carrier ⟶
        (tensor (hom A (tensor X A)) A).carrier from
          (MonoidalClosed.curry (β_ A.carrier X.carrier).hom) ▷ A.carrier) rfl)).trans ?_
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨x, a⟩ := p
    have h := ConcreteCategory.congr_hom (X.carrier.map_id n) x
    exact Prod.ext h rfl
  · refine (congrArg (fun z => unit A ((homFrom A).obj Y) ≫ z)
      (underlying_map_eq (homFrom A) (g := (ihom A.carrier).map (counit A Y)) rfl)).trans ?_
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun φ => ?_
    refine Functor.functorHom_ext fun e g => ?_
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    let φ' : (sHom A.carrier Y.carrier).obj n := φ
    exact congrArg (fun h => φ'.app e h a) (Category.comp_id g)

/-- The product with a fixed second factor preserves colimit cocones. -/
theorem isColimitCocone_tensorRight {K : SSet.{u + 1}} {h : K ⊗ Δ[1] ⟶ CatInfty.{u}}
    {x : CatInfty.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ mapOfEnriched (tensorRight A))
      ((mapOfEnriched (tensorRight A)).app _ x) := by
  obtain ⟨adj⟩ := exists_adjunction_tensorRight A
  exact adj.isColimitCocone_comp hh

end InfinityCat.CatProduct

end

import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# The product on the infinity-category of spaces

The product of Kan complexes is functorial for all simplices of the mapping objects, so it gives
a product map on the infinity-category of spaces. In each variable it is left adjoint to the
functor of maps out of the fixed factor, so it preserves colimits in each variable. The diagonal
is natural for all simplices of the mapping objects.

## Main definitions and results

* `InfinityCat.SpacesProduct.map`: the product map.
* `InfinityCat.SpacesProduct.isColimitCocone_tensorLeft`,
  `InfinityCat.SpacesProduct.isColimitCocone_tensorRight`.
* `InfinityCat.SpacesProduct.diagonal`: the homotopy from the identity to the square.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.SpacesProduct

/-- The category of Kan complexes. -/
abbrev Kan : Type (u + 1) := ObjectProperty.FullSubcategory fun Y : SSet.{u} => SSet.KanComplex Y

variable (A : Kan.{u}) {X Y Z : Kan.{u}} {d : SimplexCategoryᵒᵖ}

/-- The product of two Kan complexes. -/
def tensor (X Y : Kan.{u}) : Kan.{u} :=
  ⟨X.obj ⊗ Y.obj, by
    have := X.property
    have := Y.property
    exact HigherCat.kanComplex_tensor X.obj Y.obj⟩

/-- The space of maps between two Kan complexes. -/
def hom (X Y : Kan.{u}) : Kan.{u} :=
  ⟨(X.obj).functorHom Y.obj, KanNerveConstColimit.kanComplex_sHom X Y⟩

/-- The product of two simplices of mapping objects. -/
def tensorSimplex {X X' Y Y' : Kan.{u}} (x : (sHom X X').obj d) (y : (sHom Y Y').obj d) :
    (sHom (tensor X Y) (tensor X' Y')).obj d where
  app e f := ↾fun p => (x.app e f p.1, y.app e f p.2)
  naturality φ f := by
    ext ⟨p, q⟩
    have hp := ConcreteCategory.congr_hom (x.naturality φ f) p
    have hq := ConcreteCategory.congr_hom (y.naturality φ f) q
    exact Prod.ext hp hq

/-- The product with a fixed first factor. -/
def tensorLeft : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
  obj X := tensor A X
  map _ _ :=
    { app := fun d => ↾fun x => tensorSimplex (sId A d) x
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The product with a fixed second factor. -/
def tensorRight : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
  obj X := tensor X A
  map _ _ :=
    { app := fun d => ↾fun x => tensorSimplex x (sId A d)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The square of a Kan complex. -/
def square : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
  obj X := tensor X X
  map _ _ :=
    { app := fun _ => ↾fun x => tensorSimplex x x
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Composition of maps out of a fixed Kan complex with a simplex of a mapping object. -/
def postcomp (x : (sHom X Y).obj d) : (sHom (hom A X) (hom A Y)).obj d where
  app e f := ↾fun φ =>
    { app := fun e' g => φ.app e' g ≫ x.app e' (f ≫ g)
      naturality := fun {e' e''} ψ g => by
        rw [← Category.assoc, φ.naturality ψ g, Category.assoc, Category.assoc]
        congr 1
        exact x.naturality ψ (f ≫ g) }
  naturality {e e'} ψ f := by
    ext φ
    refine Functor.functorHom_ext fun e'' g => ?_
    exact congrArg (φ.app e'' (ψ ≫ g) ≫ x.app e'' ·) (Category.assoc _ _ _)

/-- The maps out of a fixed Kan complex. -/
def homFrom : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
  obj X := hom A X
  map _ _ :=
    { app := fun _ => ↾fun x => postcomp A x
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Composition with a map, on the maps out of a fixed Kan complex. -/
def postcompMap (f : X ⟶ Y) : hom A X ⟶ hom A Y :=
  ObjectProperty.homMk
    { app := fun d => ↾fun φ =>
        { app := fun e g => φ.app e g ≫ f.hom.app e
          naturality := fun ψ g => by
            rw [← Category.assoc, φ.naturality ψ g, Category.assoc, Category.assoc,
              f.hom.naturality] }
      naturality := fun _ _ _ => rfl }

/-- Two maps of Kan complexes are equal if they take equal values. -/
theorem hom_ext_app {X Y : Kan.{u}} {f g : X ⟶ Y}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (x : X.obj.obj n), f.hom.app n x = g.hom.app n x) : f = g :=
  ObjectProperty.hom_ext _ (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ (h n))

/-- The morphism of a simplicial functor at a map is read off its vertex. -/
theorem underlying_map_eq (F : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u}) {f : X ⟶ Y}
    {g : F.obj X ⟶ F.obj Y}
    (h : (F.map X Y).app _ (homEquiv' X Y f) = homEquiv' (F.obj X) (F.obj Y) g) :
    (CoherentNerve.underlying F).map f = g := by
  rw [underlying_map]
  exact (congrArg _ h).trans (Equiv.symm_apply_apply _ _)

/-- The unit: a point `x` goes to `a ↦ (a, x)`. -/
def unitLeft (X : Kan.{u}) : X ⟶ hom A (tensor A X) :=
  ObjectProperty.homMk
    { app := fun d => ↾fun x =>
        { app := fun e g => ↾fun a => (a, X.obj.map g x)
          naturality := fun φ g => by
            ext a
            have h := ConcreteCategory.congr_hom (X.obj.map_comp g φ) x
            exact Prod.ext rfl h }
      naturality := fun d d' θ => by
        ext x
        refine Functor.functorHom_ext fun e g => ?_
        ext a
        have h := ConcreteCategory.congr_hom (X.obj.map_comp θ g) x
        exact Prod.ext rfl h.symm }

/-- The unit: a point `x` goes to `a ↦ (x, a)`. -/
def unitRight (X : Kan.{u}) : X ⟶ hom A (tensor X A) :=
  ObjectProperty.homMk
    { app := fun d => ↾fun x =>
        { app := fun e g => ↾fun a => (X.obj.map g x, a)
          naturality := fun φ g => by
            ext a
            have h := ConcreteCategory.congr_hom (X.obj.map_comp g φ) x
            exact Prod.ext h rfl }
      naturality := fun d d' θ => by
        ext x
        refine Functor.functorHom_ext fun e g => ?_
        ext a
        have h := ConcreteCategory.congr_hom (X.obj.map_comp θ g) x
        exact Prod.ext h.symm rfl }

/-- Evaluation commutes with the simplicial operators. -/
theorem app_id_map {Y : Kan.{u}} {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (φ : (hom A Y).obj.obj d)
    (a : A.obj.obj d) :
    ((hom A Y).obj.map θ φ).app d' (𝟙 d') (A.obj.map θ a) = Y.obj.map θ (φ.app d (𝟙 d) a) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (φ.naturality θ (𝟙 d)) a)
  change φ.app d' (θ ≫ 𝟙 d') (A.obj.map θ a) = φ.app d' (𝟙 d ≫ θ) (A.obj.map θ a)
  rw [Category.comp_id, Category.id_comp]

/-- The counit: evaluation. -/
def evalLeft (Y : Kan.{u}) : tensor A (hom A Y) ⟶ Y :=
  ObjectProperty.homMk
    { app := fun d => ↾fun p => p.2.app d (𝟙 d) p.1
      naturality := fun d d' θ => by
        ext ⟨a, φ⟩
        exact app_id_map A θ φ a }

/-- The counit: evaluation. -/
def evalRight (Y : Kan.{u}) : tensor (hom A Y) A ⟶ Y :=
  ObjectProperty.homMk
    { app := fun d => ↾fun p => p.1.app d (𝟙 d) p.2
      naturality := fun d d' θ => by
        ext ⟨φ, a⟩
        exact app_id_map A θ φ a }

theorem isNatural_unitLeft :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
      (F₁ := (tensorLeft A).comp SSet (homFrom A)) (unitLeft A) := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  refine Functor.functorHom_ext fun e' g => ?_
  ext a
  have h := ConcreteCategory.congr_hom (x.naturality g f) p
  exact Prod.ext rfl h

theorem isNatural_unitRight :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
      (F₁ := (tensorRight A).comp SSet (homFrom A)) (unitRight A) := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  refine Functor.functorHom_ext fun e' g => ?_
  ext a
  have h := ConcreteCategory.congr_hom (x.naturality g f) p
  exact Prod.ext h rfl

theorem isNatural_evalLeft :
    IsNatural (F₀ := (homFrom A).comp SSet (tensorLeft A))
      (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u}) (evalLeft A) := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext ⟨a, φ⟩
  exact congrArg (fun h => x.app e h (φ.app e (𝟙 e) a)) (Category.comp_id f).symm

theorem isNatural_evalRight :
    IsNatural (F₀ := (homFrom A).comp SSet (tensorRight A))
      (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u}) (evalRight A) := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext ⟨φ, a⟩
  exact congrArg (fun h => x.app e h (φ.app e (𝟙 e) a)) (Category.comp_id f).symm

/-- The product with a fixed first factor is left adjoint to the maps out of it. -/
theorem exists_adjunction_tensorLeft :
    Nonempty (InfinityCat.Adjunction (C := qcat Kan.{u}) (D := qcat Kan.{u})
      (ObjectProperty.homMk (mapOfEnriched (tensorLeft A)))
      (ObjectProperty.homMk (mapOfEnriched (homFrom A)))) := by
  refine exists_adjunction _ _ (unitLeft A) (isNatural_unitLeft A) (evalLeft A)
    (isNatural_evalLeft A) (fun X => ?_) fun Y => ?_
  · refine Eq.trans (congrArg (fun z => z ≫ evalLeft A ((tensorLeft A).obj X))
      (underlying_map_eq (tensorLeft A)
        (g := ObjectProperty.homMk (A.obj ◁ (unitLeft A X).hom)) rfl)) ?_
    refine hom_ext_app fun n p => ?_
    obtain ⟨a, x⟩ := p
    have h := ConcreteCategory.congr_hom (X.obj.map_id n) x
    exact Prod.ext rfl h
  · refine Eq.trans (congrArg (fun z => unitLeft A ((homFrom A).obj Y) ≫ z)
      (underlying_map_eq (homFrom A) (g := postcompMap A (evalLeft A Y)) rfl)) ?_
    refine hom_ext_app fun n φ => ?_
    refine Functor.functorHom_ext fun e g => ?_
    ext a
    exact congrArg (fun h => φ.app e h a) (Category.comp_id g)

/-- The product with a fixed second factor is left adjoint to the maps out of it. -/
theorem exists_adjunction_tensorRight :
    Nonempty (InfinityCat.Adjunction (C := qcat Kan.{u}) (D := qcat Kan.{u})
      (ObjectProperty.homMk (mapOfEnriched (tensorRight A)))
      (ObjectProperty.homMk (mapOfEnriched (homFrom A)))) := by
  refine exists_adjunction _ _ (unitRight A) (isNatural_unitRight A) (evalRight A)
    (isNatural_evalRight A) (fun X => ?_) fun Y => ?_
  · refine Eq.trans (congrArg (fun z => z ≫ evalRight A ((tensorRight A).obj X))
      (underlying_map_eq (tensorRight A)
        (g := ObjectProperty.homMk ((unitRight A X).hom ▷ A.obj)) rfl)) ?_
    refine hom_ext_app fun n p => ?_
    obtain ⟨x, a⟩ := p
    have h := ConcreteCategory.congr_hom (X.obj.map_id n) x
    exact Prod.ext h rfl
  · refine Eq.trans (congrArg (fun z => unitRight A ((homFrom A).obj Y) ≫ z)
      (underlying_map_eq (homFrom A) (g := postcompMap A (evalRight A Y)) rfl)) ?_
    refine hom_ext_app fun n φ => ?_
    refine Functor.functorHom_ext fun e g => ?_
    ext a
    exact congrArg (fun h => φ.app e h a) (Category.comp_id g)

/-- The product with a fixed first factor preserves colimit cocones. -/
theorem isColimitCocone_tensorLeft {K : SSet.{u + 1}} {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    {x : kanComplexNerve.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ mapOfEnriched (tensorLeft A))
      ((mapOfEnriched (tensorLeft A)).app _ x) := by
  obtain ⟨adj⟩ := exists_adjunction_tensorLeft A
  exact adj.isColimitCocone_comp hh

/-- The product with a fixed second factor preserves colimit cocones. -/
theorem isColimitCocone_tensorRight {K : SSet.{u + 1}} {h : K ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    {x : kanComplexNerve.{u} _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ mapOfEnriched (tensorRight A))
      ((mapOfEnriched (tensorRight A)).app _ x) := by
  obtain ⟨adj⟩ := exists_adjunction_tensorRight A
  exact adj.isColimitCocone_comp hh

/-- The simplex of the coherent nerve which is the product of two. -/
def tensorDiagram {m : ℕ}
    (S T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1)))) Kan.{u}) :
    Diagram fun i : ULift.{u} (Fin (m + 1)) => tensor (S.obj ⟨i⟩) (T.obj ⟨i⟩) where
  app i j d s := tensorSimplex ((S.map ⟨i⟩ ⟨j⟩).app d s) ((T.map ⟨i⟩ ⟨j⟩).app d s)
  app_map i j d d' θ s := by
    rw [NatTrans.naturality_apply (S.map ⟨i⟩ ⟨j⟩) θ s,
      NatTrans.naturality_apply (T.map ⟨i⟩ ⟨j⟩) θ s]
    rfl
  app_id i d := by
    rw [map_app_chainsId S i d, map_app_chainsId T i d]
    rfl
  app_comp i j k d s t := by
    rw [map_app_chainsComp S s t, map_app_chainsComp T s t]
    rfl

/-- The product map on the infinity-category of spaces. -/
def map : kanComplexNerve.{u} ⊗ kanComplexNerve.{u} ⟶ kanComplexNerve.{u} where
  app d := ↾fun q => (tensorDiagram q.1 q.2).toFunctor
  naturality d d' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The product of the map with itself is the square. -/
theorem lift_id_id_comp_map : lift (𝟙 _) (𝟙 _) ≫ map.{u} = mapOfEnriched square.{u} := by
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- On a vertex in the second variable the product map is the product with its space. -/
theorem lift_id_const_comp_map (z : kanComplexNerve.{u} _⦋0⦌) :
    lift (𝟙 _) (SSet.const z) ≫ map.{u} = mapOfEnriched (tensorRight (z.obj ⟨⟨0⟩⟩)) := by
  obtain ⟨Z, rfl⟩ : ∃ Z, z = CoherentNerve.vertexOf Z := ⟨_, KanNerveConstColimit.eq_vertexOf z⟩
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- On a vertex in the first variable the product map is the product with its space. -/
theorem lift_const_id_comp_map (z : kanComplexNerve.{u} _⦋0⦌) :
    lift (SSet.const z) (𝟙 _) ≫ map.{u} = mapOfEnriched (tensorLeft (z.obj ⟨⟨0⟩⟩)) := by
  obtain ⟨Z, rfl⟩ : ∃ Z, z = CoherentNerve.vertexOf Z := ⟨_, KanNerveConstColimit.eq_vertexOf z⟩
  ext d S
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

/-- The diagonal of a Kan complex. -/
def diag (X : Kan.{u}) : X ⟶ tensor X X := ObjectProperty.homMk (lift (𝟙 _) (𝟙 _))

theorem isNatural_diag :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := square) diag := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  rfl

/-- The homotopy from the identity of spaces to the square. -/
def diagonal : kanComplexNerve.{u} ⊗ Δ[1] ⟶ kanComplexNerve.{u} :=
  transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := square) diag isNatural_diag

/-- The constant functor at a Kan complex. -/
def constant (A : Kan.{u}) : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u} where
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
theorem mapOfEnriched_constant (A : Kan.{u}) :
    mapOfEnriched (constant A) = SSet.const (CoherentNerve.vertexOf A) := by
  ext d S
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine congrArg (fun q => (⟨_, _, q⟩ : Σ P Q : Kan.{u}, (sHom P Q).obj e)) ?_
  exact (constSimplex_id A e).symm

end InfinityCat.SpacesProduct

end

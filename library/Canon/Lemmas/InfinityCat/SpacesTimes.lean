import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian
import Canon.Lemmas.InfinityCat.SpacesProduct
import Canon.Lemmas.FurtherNotions.SpacesInCat

/-!
# Spaces under product

The finite families of Kan complexes are a part of the Cartesian operad of infinity-categories, and
a symmetric monoidal infinity-category: spaces with their products.

## Main definitions and results

* `InfinityCat.SpaceFamily`: the simplicial category of finite families of Kan complexes, with
  tuples `InfinityCat.SpaceFamily.tupled` as its parts over pointed finite sets.
* `InfinityCat.SpacesTimes`, with its projection `InfinityCat.SpacesTimes.proj`
* `InfinityCat.SpacesTimes.isSymmetricMonoidal_proj`
* `InfinityCat.SpacesTimes.underlyingIso`: the underlying infinity-category is that of spaces.
* `InfinityCat.SpacesTimes.isAssociatedFunctor_product`: the tensor product is the product.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite SimplicialCategory

noncomputable section

namespace InfinityCat

/-- The finite families of Kan complexes. -/
abbrev SpaceFamily : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : CatFamily.{u} => ∀ i, KanComplex (X.member i)

namespace SpaceFamily

open CoherentNerve FurtherNotions

/-- A family goes to the pointed set of its indices. -/
def indexFunctor : SpaceFamily.{u} ⥤ FinPtd.{u + 1} :=
  ObjectProperty.ι _ ⋙ CatFamily.indexFunctor

theorem isConstantOnEdges_indexFunctor : IsConstantOnEdges indexFunctor.{u} :=
  fun _ _ _ => rfl

instance (X Y : SpaceFamily.{u}) : KanComplex (sHom X Y) :=
  CatFamily.kanComplex_sHom X.obj Y.obj

variable {m : ℕ}

/-- A tuple of spaces as a tuple of infinity-categories. -/
abbrev catTuple (X : ObjectTuple m Kan.{u}) : ObjectTuple m CatObj.{u} :=
  ⟨fun i => SpacesInCat.kanToCat.obj (X.mem i)⟩

/-- The simplices of morphisms of tuples, as simplices of morphisms of families. -/
def famMap (X Y : ObjectTuple m Kan.{u}) : sHom X Y ⟶
    sHom (CartesianTuples.famObj (catTuple X)) (CartesianTuples.famObj (catTuple Y)) where
  app d := ↾fun f => (CartesianTuples.famMap (catTuple X) (catTuple Y)).app d fun i =>
    (SpacesInCat.kanToCat.map (X.mem i) (Y.mem i)).app d
      ((show (ObjectTuple.homSpace X Y).obj d from f) i)
  naturality _ _ _ := rfl

variable (m) in
/-- The functor from tuples of spaces to families. -/
def fam : EnrichedFunctor SSet.{u} (ObjectTuple m Kan.{u}) SpaceFamily.{u} where
  obj X := ⟨CartesianTuples.famObj (catTuple X), fun i => (X.mem i).property⟩
  map X Y := famMap X Y
  map_id X := by
    ext d ⟨⟩
    exact CatFamily.mapObj_ext rfl fun j c f x => rfl
  map_comp X Y Z := by
    ext d ⟨f, g⟩
    exact CatFamily.mapObj_ext rfl fun j c h x => rfl

/-- A morphism that is strictly coCartesian among all families is so among families of spaces. -/
theorem isStrictlyCoCartesian_homMk {X Y : SpaceFamily.{u}} {e : X.obj ⟶ Y.obj}
    (he : IsStrictlyCoCartesian CatFamily.indexFunctor e) :
    IsStrictlyCoCartesian indexFunctor (ObjectProperty.homMk e : X ⟶ Y) :=
  fun Z β d x hx => he Z.obj β d x hx

/-- The morphism from a tuple to its member of index `i`. -/
def evalHom (i : Fin m) (X : ObjectTuple m Kan.{u}) :
    (fam m).obj X ⟶ (fam 1).obj ((ObjectTuple.eval i).obj X) :=
  ObjectProperty.homMk (CartesianTuples.evalHom i (catTuple X))

/-- The parts of the families of spaces over pointed finite sets are the tuples. -/
def tupled : Tupled Kan.{u} indexFunctor.{u} where
  fam := fam
  obj_fam _ := rfl
  obj_injective m := by
    rintro ⟨X⟩ ⟨Y⟩ h
    have h' := congrArg ObjectTuple.mem (CartesianTuples.tupled.obj_injective m
      (congrArg ObjectProperty.FullSubcategory.obj h))
    exact congrArg ObjectTuple.mk (funext fun i => ObjectProperty.FullSubcategory.ext
      (congrArg (fun C : CatObj => C.carrier) (congrFun h' i)))
  exists_obj {m A} h := by
    obtain ⟨X, hX⟩ := CartesianTuples.tupled.exists_obj h
    obtain ⟨A, hA⟩ := A
    subst hX
    exact ⟨⟨fun i => ⟨(X.mem i).carrier, hA i⟩⟩, rfl⟩
  over_map f := fun _ => rfl
  map_injective X Y d f g h := funext fun i => congrArg Subtype.val
    (congrFun (CartesianTuples.tupled.map_injective (catTuple X) (catTuple Y) d h) i)
  exists_map {m X Y d f} h := by
    obtain ⟨g, hg⟩ := CartesianTuples.tupled.exists_map (X := catTuple X) (Y := catTuple Y)
      (f := f) h
    exact ⟨fun i => (g i).1, hg⟩
  eval := evalHom
  isNatural_eval i _ _ _ _ := CatFamily.mapObj_ext (funext fun k => Option.bind_fun_some _)
    fun _ _ _ _ => rfl
  map_eval i X := funext fun k => (Option.bind_fun_some _).symm
  isStrictlyCoCartesian_eval i X :=
    isStrictlyCoCartesian_homMk (CartesianTuples.isStrictlyCoCartesian_evalHom i (catTuple X))

/-- The family of the products of the members that `α` sends to each `j`. -/
def collected (X : SpaceFamily.{u}) {n : ℕ} (α : Fin X.obj.card → Option (Fin n)) :
    SpaceFamily.{u} :=
  ⟨X.obj.collected α, fun j =>
    have := X.property
    kanComplex_piObject fun i : {i : Fin X.obj.card // α i = some j} => X.obj.member i⟩

/-- The product of two spaces. -/
def product : EnrichedFunctor SSet.{u} (ObjectTuple 2 Kan.{u}) Kan.{u} where
  obj X := SpacesProduct.tensor (X.mem 0) (X.mem 1)
  map X Y :=
    { app := fun d => ↾fun f => SpacesProduct.tensorSimplex
        ((show (ObjectTuple.homSpace X Y).obj d from f) 0)
        ((show (ObjectTuple.homSpace X Y).obj d from f) 1)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The product of the members of a pair. -/
def ofFold (X : ObjectTuple 2 Kan.{u}) (j : Fin 1) :
    (CartesianTuples.famObj (catTuple X)).inputs (FinPtd.fold.{u + 1} 2) j ⟶
      (X.mem 0).obj ⊗ (X.mem 1).obj :=
  let p (i : Fin 2) := piSSetProj (X := fun i : {i : Fin 2 // FinPtd.fold.{u + 1} 2 i = some j} =>
    (X.mem i.1).obj) ⟨i, congrArg some (Subsingleton.elim _ _)⟩
  CartesianMonoidalCategory.lift (p 0) (p 1)

/-- It is the product of the two spaces. -/
theorem isIso_ofFold (X : ObjectTuple 2 Kan.{u}) (j : Fin 1) : IsIso (ofFold X j) := by
  refine ⟨piSSetLift fun i => match i with
    | ⟨0, _⟩ => CartesianMonoidalCategory.fst _ _
    | ⟨1, _⟩ => CartesianMonoidalCategory.snd _ _, piSSet_hom_ext fun i => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := i
    fin_cases i <;> rfl
  · ext d ⟨x, y⟩ <;> rfl

/-- A pair of spaces goes to its product. -/
def foldHom (X : ObjectTuple 2 Kan.{u}) :
    (fam 2).obj X ⟶ (fam 1).obj ((product.comp SSet.{u} ObjectTuple.ofObject).obj X) :=
  ObjectProperty.homMk (CatFamily.homMk _ _ (FinPtd.fold.{u + 1} 2) (ofFold X))

theorem isNatural_foldHom : IsNatural (F₀ := fam.{u} 2)
    (F₁ := (product.comp SSet.{u} ObjectTuple.ofObject).comp SSet.{u} (fam 1)) foldHom :=
  fun _ _ _ _ => CatFamily.mapObj_ext rfl fun _ _ _ _ => rfl

end SpaceFamily

open CoherentNerve FurtherNotions

/-- Spaces with their products: the coherent nerve of the finite families of Kan complexes. -/
abbrev SpacesTimes : SSet.{u + 1} :=
  SimplicialNerve SpaceFamily.{u}

namespace SpacesTimes

/-- The projection to pointed finite sets. -/
abbrev proj : SpacesTimes.{u} ⟶ NFin.{u + 1} :=
  indexNerve SpaceFamily.isConstantOnEdges_indexFunctor

/-- Spaces with their products are a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration proj.{u} := by
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _, fun x f hf => ?_⟩
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf x
  have hf' : NFin.δ 1 f = NFin.pt X.obj.card := hf.trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  let e : X ⟶ X.collected α := ObjectProperty.homMk (X.obj.collect α)
  refine ⟨(ofNerve SpaceFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ e), ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (ofNerve SpaceFamily.{u}) (n := 0) 1 _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))
  · exact toNerveApp_ofNerve_mk₁ SpaceFamily.isConstantOnEdges_indexFunctor e
  · exact isCoCartesianEdge_ofNerve_app_mk₁ _ SpaceFamily.isConstantOnEdges_indexFunctor proj
      (fun _ _ => rfl) e
        (SpaceFamily.isStrictlyCoCartesian_homMk (X.obj.isStrictlyCoCartesian_collect α))

/-- **Spaces with their products are a symmetric monoidal infinity-category.** -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj.{u} :=
  SpaceFamily.tupled.isSymmetricMonoidal _ isCoCartesianFibration_proj

/-- The underlying infinity-category is that of spaces. -/
def underlyingIso : SimplicialNerve Kan.{u} ≅ (underlying proj.{u} : SSet.{u + 1}) :=
  SpaceFamily.tupled.underlyingIso SpaceFamily.isConstantOnEdges_indexFunctor

/-- A space goes to the family with one member. -/
theorem underlyingIso_hom_ι : underlyingIso.{u}.hom ≫ (underlying proj.{u}).ι =
    mapOfEnriched (ObjectTuple.ofObject.comp SSet.{u} (SpaceFamily.fam 1)) :=
  SpaceFamily.tupled.underlyingIso_hom_ι SpaceFamily.isConstantOnEdges_indexFunctor

/-- The families of `m` spaces are the fibre over `⟨m⟩`. -/
abbrev ofTuples (m : ℕ) :
    SimplicialNerve (ObjectTuple m Kan.{u}) ⟶ (fibre proj.{u} (NFin.pt m) : SSet.{u + 1}) :=
  SpaceFamily.tupled.toFibre SpaceFamily.isConstantOnEdges_indexFunctor m

/-- **The tensor product of spaces is their product**: this is the functor associated to the fold
map. -/
theorem isAssociatedFunctor_product : IsAssociatedFunctor proj.{u} (NFin.fold 2)
    (inv (ofTuples 2) ≫ mapOfEnriched (SpaceFamily.product.comp SSet.{u} ObjectTuple.ofObject) ≫
      ofTuples 1) :=
  SpaceFamily.tupled.isAssociatedFunctor SpaceFamily.isConstantOnEdges_indexFunctor
    SpaceFamily.foldHom SpaceFamily.isNatural_foldHom (f := FinPtd.fold.{u + 1} 2)
    (fun _ => funext fun _ => rfl) (fun X => SpaceFamily.isStrictlyCoCartesian_homMk
      (CartesianTuples.isStrictlyCoCartesian_homMk _ _ (SpaceFamily.isIso_ofFold X))) rfl

end SpacesTimes

end InfinityCat

end

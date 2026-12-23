import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Two model structures on types

In `FoundationalLemmas.KLocal.TrivialModel` the weak equivalences are the bijections and every map
is a cofibration and a fibration, so the homotopy category is the category of types itself. In
`FoundationalLemmas.KLocal.IndiscreteModel` every map is a weak equivalence and a cofibration and
the fibrations are the bijections, so the homotopy category is a point.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

/-- The category of types, as the carrier of the model structure in which the weak equivalences
are the bijections and every map is both a cofibration and a fibration. -/
def TrivialModel : Type 1 := Type

/-- The category of types. -/
instance TrivialModel.category : LargeCategory TrivialModel := inferInstanceAs (LargeCategory Type)

/-- Types have finite limits. -/
instance TrivialModel.hasFiniteLimits : HasFiniteLimits TrivialModel :=
  inferInstanceAs (HasFiniteLimits Type)

/-- Types have finite colimits. -/
instance TrivialModel.hasFiniteColimits : HasFiniteColimits TrivialModel :=
  inferInstanceAs (HasFiniteColimits Type)

/-- The fibrations. -/
instance TrivialModel.fibrations : CategoryWithFibrations TrivialModel := ⟨⊤⟩

/-- The cofibrations. -/
instance TrivialModel.cofibrations : CategoryWithCofibrations TrivialModel := ⟨⊤⟩

/-- The weak equivalences. -/
instance TrivialModel.weakEquivalences : CategoryWithWeakEquivalences TrivialModel :=
  ⟨MorphismProperty.isomorphisms TrivialModel⟩

/-- Every map of `TrivialModel` is a cofibration. -/
theorem TrivialModel.cofibrations_apply {X Y : TrivialModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.cofibrations TrivialModel f :=
  show (⊤ : MorphismProperty TrivialModel) f from trivial

/-- Every map of `TrivialModel` is a fibration. -/
theorem TrivialModel.fibrations_apply {X Y : TrivialModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.fibrations TrivialModel f :=
  show (⊤ : MorphismProperty TrivialModel) f from trivial

/-- The weak equivalences of `TrivialModel` are the bijections. -/
theorem TrivialModel.weakEquivalences_iff {X Y : TrivialModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.weakEquivalences TrivialModel f ↔ IsIso f :=
  Iff.rfl

/-- The model category. -/
instance TrivialModel.modelCategory : ModelCategory TrivialModel where
  cm2 := by
    change (MorphismProperty.isomorphisms TrivialModel).HasTwoOutOfThreeProperty
    infer_instance
  cm3a := by
    change (MorphismProperty.isomorphisms TrivialModel).IsStableUnderRetracts
    infer_instance
  cm3b := ⟨fun _ _ => TrivialModel.fibrations_apply _⟩
  cm3c := ⟨fun _ _ => TrivialModel.cofibrations_apply _⟩
  cm4a i p _ hi _ := by
    have : IsIso i := (weakEquivalence_iff i).1 hi
    infer_instance
  cm4b i p _ _ hp := by
    have : IsIso p := (weakEquivalence_iff p).1 hp
    infer_instance
  cm5a := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk X (𝟙 X) f
    (Category.id_comp f) ⟨TrivialModel.cofibrations_apply _,
      (TrivialModel.weakEquivalences_iff _).2 inferInstance⟩ (TrivialModel.fibrations_apply f)⟩⟩
  cm5b := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk Y f (𝟙 Y)
    (Category.comp_id f) (TrivialModel.cofibrations_apply f) ⟨TrivialModel.fibrations_apply _,
      (TrivialModel.weakEquivalences_iff _).2 inferInstance⟩⟩⟩

/-- The weak equivalences of `TrivialModel` being the isomorphisms, the identity functor presents
its homotopy category. -/
instance TrivialModel.isLocalization_id :
    (𝟭 TrivialModel).IsLocalization (HomotopicalAlgebra.weakEquivalences TrivialModel) :=
  Functor.IsLocalization.for_id _ (fun _ _ _ h => h)

/-- A type, as an object of `TrivialModel`. -/
def TrivialModel.of (X : Type) : TrivialModel := X

/-- A function, as a map of `TrivialModel`. -/
def TrivialModel.ofHom {X Y : Type} (f : X → Y) : TrivialModel.of X ⟶ TrivialModel.of Y :=
  TypeCat.ofHom f

/-- The function underlying a map of `TrivialModel`. -/
def TrivialModel.toFun {X Y : Type} (g : TrivialModel.of X ⟶ TrivialModel.of Y) : X → Y :=
  TypeCat.homEquiv g

/-- A map of `TrivialModel` is determined by its function. -/
theorem TrivialModel.toFun_injective {X Y : Type} :
    Function.Injective (TrivialModel.toFun (X := X) (Y := Y)) :=
  TypeCat.homEquiv.injective

/-- The class of maps of `TrivialModel` that consists of the one map `∅ ⟶ *`. -/
def TrivialModel.emptyToPoint : MorphismProperty TrivialModel :=
  MorphismProperty.ofHoms fun _ : Unit =>
    TrivialModel.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})

/-- The category of types, as the carrier of the model structure in which every map is a weak
equivalence and a cofibration, and the fibrations are the bijections. -/
def IndiscreteModel : Type 1 := Type

/-- The category of types. -/
instance IndiscreteModel.category : LargeCategory IndiscreteModel :=
  inferInstanceAs (LargeCategory Type)

/-- Types have finite limits. -/
instance IndiscreteModel.hasFiniteLimits : HasFiniteLimits IndiscreteModel :=
  inferInstanceAs (HasFiniteLimits Type)

/-- Types have finite colimits. -/
instance IndiscreteModel.hasFiniteColimits : HasFiniteColimits IndiscreteModel :=
  inferInstanceAs (HasFiniteColimits Type)

/-- The functor from `IndiscreteModel` to the category with one object and one map. -/
def IndiscreteModel.toPoint : IndiscreteModel ⥤ Discrete PUnit.{1} :=
  Functor.star IndiscreteModel

/-- The fibrations. -/
instance IndiscreteModel.fibrations : CategoryWithFibrations IndiscreteModel :=
  ⟨MorphismProperty.isomorphisms IndiscreteModel⟩

/-- The cofibrations. -/
instance IndiscreteModel.cofibrations : CategoryWithCofibrations IndiscreteModel := ⟨⊤⟩

/-- The weak equivalences. -/
instance IndiscreteModel.weakEquivalences : CategoryWithWeakEquivalences IndiscreteModel :=
  ⟨(MorphismProperty.isomorphisms (Discrete PUnit.{1})).inverseImage IndiscreteModel.toPoint⟩

/-- Every map of `IndiscreteModel` is a cofibration. -/
theorem IndiscreteModel.cofibrations_apply {X Y : IndiscreteModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.cofibrations IndiscreteModel f :=
  show (⊤ : MorphismProperty IndiscreteModel) f from trivial

/-- The fibrations of `IndiscreteModel` are the bijections. -/
theorem IndiscreteModel.fibrations_iff {X Y : IndiscreteModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.fibrations IndiscreteModel f ↔ IsIso f :=
  Iff.rfl

/-- Every map of `IndiscreteModel` is a weak equivalence. -/
theorem IndiscreteModel.weakEquivalences_apply {X Y : IndiscreteModel} (f : X ⟶ Y) :
    HomotopicalAlgebra.weakEquivalences IndiscreteModel f :=
  show IsIso (IndiscreteModel.toPoint.map f) from inferInstance

/-- The model category. -/
instance IndiscreteModel.modelCategory : ModelCategory IndiscreteModel where
  cm2 :=
    { comp_mem := fun _ _ _ _ => IndiscreteModel.weakEquivalences_apply _
      of_postcomp := fun _ _ _ _ => IndiscreteModel.weakEquivalences_apply _
      of_precomp := fun _ _ _ _ => IndiscreteModel.weakEquivalences_apply _ }
  cm3a := ⟨fun _ _ => IndiscreteModel.weakEquivalences_apply _⟩
  cm3b := by
    change (MorphismProperty.isomorphisms IndiscreteModel).IsStableUnderRetracts
    infer_instance
  cm3c := ⟨fun _ _ => IndiscreteModel.cofibrations_apply _⟩
  cm4a i p _ _ hp := by
    have : IsIso p := (IndiscreteModel.fibrations_iff p).1 ((fibration_iff p).1 hp)
    infer_instance
  cm4b i p _ hp _ := by
    have : IsIso p := (IndiscreteModel.fibrations_iff p).1 ((fibration_iff p).1 hp)
    infer_instance
  cm5a := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk Y f (𝟙 Y)
    (Category.comp_id f) ⟨IndiscreteModel.cofibrations_apply f,
      IndiscreteModel.weakEquivalences_apply f⟩
    ((IndiscreteModel.fibrations_iff _).2 inferInstance)⟩⟩
  cm5b := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk Y f (𝟙 Y)
    (Category.comp_id f) (IndiscreteModel.cofibrations_apply f)
    ⟨(IndiscreteModel.fibrations_iff _).2 inferInstance,
      IndiscreteModel.weakEquivalences_apply _⟩⟩⟩

/-- The one-point type is a right adjoint of `IndiscreteModel.toPoint`. -/
def IndiscreteModel.toPointAdj :
    IndiscreteModel.toPoint ⊣ Functor.fromPUnit.{0} (show IndiscreteModel from PUnit.{1}) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X d =>
        { toFun := fun _ => TypeCat.ofHom (X := X) (Y := PUnit.{1}) fun _ => PUnit.unit
          invFun := fun _ => eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => rfl } }

/-- The functor to the one-point category presents the homotopy category of `IndiscreteModel`,
in which every map is a weak equivalence. -/
instance IndiscreteModel.isLocalization_toPoint :
    IndiscreteModel.toPoint.IsLocalization (HomotopicalAlgebra.weakEquivalences IndiscreteModel) :=
  have : (Functor.fromPUnit.{0} (show IndiscreteModel from PUnit.{1})).Full :=
    ⟨fun _ => ⟨eqToHom (Subsingleton.elim _ _), rfl⟩⟩
  have : (Functor.fromPUnit.{0} (show IndiscreteModel from PUnit.{1})).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  IndiscreteModel.toPointAdj.isLocalization

/-- A type, as an object of `IndiscreteModel`. -/
def IndiscreteModel.of (X : Type) : IndiscreteModel := X

end FoundationalLemmas.KLocal

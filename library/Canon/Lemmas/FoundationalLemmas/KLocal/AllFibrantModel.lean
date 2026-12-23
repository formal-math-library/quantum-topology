import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# A model category in which every map is a weak equivalence

On types take every map as a weak equivalence and as a fibration, and the bijections as the
cofibrations. Every object is fibrant and every set of homotopy classes of maps is a point, while
precomposition with `∅ → *` is not bijective on the maps of types into a two-point type.

## Main results

* `FoundationalLemmas.KLocal.AllFibrant.not_bijective_precomp`: a two-point type is not orthogonal
  to `∅ → *`.
-/

open CategoryTheory Limits HomotopicalAlgebra

namespace FoundationalLemmas.KLocal

/-- The category of types, as the carrier of the model structure in which every map is a weak
equivalence and a fibration. -/
def AllFibrant : Type 1 := Type

namespace AllFibrant

/-- The category of types. -/
instance category : LargeCategory AllFibrant := inferInstanceAs (LargeCategory Type)

/-- Finite limits are those of types. -/
instance hasFiniteLimits : HasFiniteLimits AllFibrant :=
  inferInstanceAs (HasFiniteLimits Type)

/-- Finite colimits are those of types. -/
instance hasFiniteColimits : HasFiniteColimits AllFibrant :=
  inferInstanceAs (HasFiniteColimits Type)

/-- The functor to the category with one object and one map. -/
def toPoint : AllFibrant ⥤ Discrete PUnit.{1} := Functor.star AllFibrant

/-- Every map is a fibration. -/
instance fibrations : CategoryWithFibrations AllFibrant := ⟨⊤⟩

/-- The cofibrations are the isomorphisms. -/
instance cofibrations : CategoryWithCofibrations AllFibrant :=
  ⟨MorphismProperty.isomorphisms AllFibrant⟩

/-- Every map is a weak equivalence. -/
instance weakEquivalences : CategoryWithWeakEquivalences AllFibrant :=
  ⟨(MorphismProperty.isomorphisms (Discrete PUnit.{1})).inverseImage toPoint⟩

/-- Every map is a fibration, read on a map. -/
theorem fibrations_apply {X Y : AllFibrant} (f : X ⟶ Y) :
    HomotopicalAlgebra.fibrations AllFibrant f :=
  show (⊤ : MorphismProperty AllFibrant) f from trivial

/-- Every map is a weak equivalence, read on a map. -/
theorem weakEquivalences_apply {X Y : AllFibrant} (f : X ⟶ Y) :
    HomotopicalAlgebra.weakEquivalences AllFibrant f :=
  show IsIso (toPoint.map f) from inferInstance

/-- A cofibration is an isomorphism. -/
theorem cofibrations_iff {X Y : AllFibrant} (f : X ⟶ Y) :
    HomotopicalAlgebra.cofibrations AllFibrant f ↔ IsIso f :=
  Iff.rfl

/-- The model structure with every object fibrant and every map a weak equivalence. -/
instance modelCategory : ModelCategory AllFibrant where
  cm2 :=
    { comp_mem := fun _ _ _ _ => weakEquivalences_apply _
      of_postcomp := fun _ _ _ _ => weakEquivalences_apply _
      of_precomp := fun _ _ _ _ => weakEquivalences_apply _ }
  cm3a := ⟨fun _ _ => weakEquivalences_apply _⟩
  cm3b := ⟨fun _ _ => fibrations_apply _⟩
  cm3c := by
    change (MorphismProperty.isomorphisms AllFibrant).IsStableUnderRetracts
    infer_instance
  cm4a i p hi _ _ := by
    have : IsIso i := (cofibrations_iff i).1 ((cofibration_iff i).1 hi)
    infer_instance
  cm4b i p hi _ _ := by
    have : IsIso i := (cofibrations_iff i).1 ((cofibration_iff i).1 hi)
    infer_instance
  cm5a := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk X (𝟙 X) f
    (Category.id_comp f) ⟨(cofibrations_iff _).2 inferInstance, weakEquivalences_apply _⟩
    (fibrations_apply f)⟩⟩
  cm5b := ⟨fun {X Y} f => ⟨MorphismProperty.MapFactorizationData.mk X (𝟙 X) f
    (Category.id_comp f) ((cofibrations_iff _).2 inferInstance)
    ⟨fibrations_apply f, weakEquivalences_apply f⟩⟩⟩

/-- The empty type, viewed in the model category, is a left adjoint of the functor to the
point. -/
def toPointAdj : Functor.fromPUnit.{0} (show AllFibrant from PEmpty.{1}) ⊣ toPoint :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun d X =>
        { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
          invFun := fun _ => TypeCat.ofHom (X := PEmpty.{1}) (Y := X) PEmpty.elim
          left_inv := fun g =>
            (TypeCat.homEquiv (X := PEmpty.{1}) (Y := X)).injective (funext fun x => x.elim)
          right_inv := fun _ => Subsingleton.elim _ _ } }

/-- The functor to the point presents the homotopy category. -/
instance isLocalization_toPoint :
    toPoint.IsLocalization (HomotopicalAlgebra.weakEquivalences AllFibrant) :=
  have : (Functor.fromPUnit.{0} (show AllFibrant from PEmpty.{1})).Full :=
    ⟨fun _ => ⟨eqToHom (Subsingleton.elim _ _),
      (TypeCat.homEquiv (X := PEmpty.{1}) (Y := PEmpty.{1})).injective (funext fun x => x.elim)⟩⟩
  have : (Functor.fromPUnit.{0} (show AllFibrant from PEmpty.{1})).Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  toPointAdj.isLocalization'

/-- A type, as an object of `AllFibrant`. -/
def of (X : Type) : AllFibrant := X

/-- Precomposition with `∅ → *` is not bijective on maps into a two-point type, so that type
would not be local if maps were used in place of homotopy classes. -/
theorem not_bijective_precomp :
    ¬ Function.Bijective fun g : of PUnit.{1} ⟶ of Bool ↦
      (TypeCat.ofHom (X := PEmpty.{1}) (Y := PUnit.{1}) PEmpty.elim : of PEmpty.{1} ⟶ _) ≫ g := by
  intro h
  have := h.1 (a₁ := (TypeCat.ofHom (X := PUnit.{1}) (Y := Bool) fun _ => true : of PUnit.{1} ⟶ _))
    (a₂ := (TypeCat.ofHom (X := PUnit.{1}) (Y := Bool) fun _ => false : of PUnit.{1} ⟶ _))
    ((TypeCat.homEquiv (X := PEmpty.{1}) (Y := Bool)).injective (funext fun x => x.elim))
  exact Bool.false_ne_true
    (congrFun (congrArg (TypeCat.homEquiv (X := PUnit.{1}) (Y := Bool)) this) PUnit.unit).symm

end AllFibrant

end FoundationalLemmas.KLocal

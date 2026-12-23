import Canon.Lemmas.FurtherNotions.AccessibleNerve.FullFunctors
import Canon.Lemmas.FurtherNotions.AccessibleNerve.FunctorRecognition
import Canon.Lemmas.FurtherNotions.AccessibleNerve.FunctorValues
import Canon.Lemmas.FurtherNotions.AccessibleNerve.UniversalElements
import Canon.Lemmas.FurtherNotions.AccessibleNerve.UniversalPoint
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalGeneration
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Nerves of accessible categories are accessible

For a regular cardinal `κ`, an object of a `κ`-accessible category `C` is determined by its functor
of points on the `κ`-presentable objects.  As a functor to spaces this embeds the nerve of `C` fully
in presheaves on the nerve of the category of `κ`-presentable objects, and identifies it with the
`κ`-filtered cocompletion of that infinity-category.

See more: Lurie, *Higher topos theory*, Proposition 5.4.2.2.

## Main results

* `FurtherNotions.AccessibleNerve.exists_isEquivalence_indCategory_nerve`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SatakeTheory SatakeTheory.IndCompletion

noncomputable section

namespace FurtherNotions.AccessibleNerve

variable (C : Type 1) [Category.{0} C] (κ : Cardinal.{0}) [hκ : Fact κ.IsRegular]
  [IsCardinalAccessibleCategory C κ]

/-- The `κ`-presentable objects of an accessible category, as a small category. -/
abbrev Presentables : Type :=
  SmallModel.{0} (isCardinalPresentable C κ).FullSubcategory

/-- The inclusion of the presentable objects. -/
abbrev presentablesι : Presentables C κ ⥤ C :=
  (equivSmallModel _).inverse ⋙ (isCardinalPresentable C κ).ι

/-- The objects of an accessible category, as functors on its presentable objects. -/
abbrev restrictedYoneda : C ⥤ (Presentables C κ)ᵒᵖ ⥤ Type :=
  Presheaf.restrictedULiftYoneda.{0} (presentablesι C κ)

/-- The values of the restricted Yoneda functor preserve small `κ`-filtered colimits. -/
theorem isCardinalAccessible_restrictedYoneda (a : (Presentables C κ)ᵒᵖ) :
    (restrictedYoneda C κ ⋙ (evaluation _ _).obj a).IsCardinalAccessible κ := by
  let e : coyoneda.obj (op ((presentablesι C κ).obj a.unop)) ≅
      restrictedYoneda C κ ⋙ (evaluation _ _).obj a :=
    NatIso.ofComponents fun X ↦ Equiv.ulift.symm.toIso
  have : IsCardinalPresentable ((presentablesι C κ).obj a.unop) κ :=
    ((equivSmallModel _).inverse.obj a.unop).property
  exact Functor.isCardinalAccessible_of_natIso e κ

variable {C κ}

/-- A presentable object represents its functor on the presentable objects. -/
def corepresentableBy (a : (Presentables C κ)ᵒᵖ) :
    ((restrictedYoneda C κ).obj ((presentablesι C κ).obj a.unop)).CorepresentableBy a where
  homEquiv {Y} := (opEquiv a Y).trans
    ((Functor.FullyFaithful.ofFullyFaithful (presentablesι C κ)).homEquiv.trans Equiv.ulift.symm)
  homEquiv_comp g f := congrArg ULift.up ((presentablesι C κ).map_comp g.unop f.unop)

/-- Every presentable object is one of the small category. -/
theorem exists_iso_presentablesι {X : C} (hX : isCardinalPresentable C κ X) :
    ∃ s, Nonempty ((presentablesι C κ).obj s ≅ X) :=
  ⟨(equivSmallModel _).functor.obj (⟨X, hX⟩ : (isCardinalPresentable C κ).FullSubcategory),
    ⟨(isCardinalPresentable C κ).ι.mapIso ((equivSmallModel _).unitIso.symm.app _)⟩⟩

variable (C κ)

/-- The objects of an accessible category, as functors to spaces. -/
abbrev toSpaces : nerve C ⟶
    (ihom (FunctorNerve.smallNerve.{0} (Presentables C κ)ᵒᵖ)).obj infinityCategoryOfSpaces.{0} :=
  nerveMap (restrictedYoneda C κ) ≫ InfinityCat.valueDiscrete (Presentables C κ)ᵒᵖ

/-- The functor to spaces of an object. -/
theorem homOfVertex_toSpaces (X : C) : homOfVertex ((toSpaces C κ).app _ (nerveEquiv.symm X)) =
    FunctorNerve.mapOfFunctor ((restrictedYoneda C κ).obj X) ≫ discreteMap := by
  have h := congrArg (fun x ↦ homOfVertex ((InfinityCat.valueDiscrete (Presentables C κ)ᵒᵖ).app
    (op ⦋0⦌) x)) (nerveMap_app_mk₀ (restrictedYoneda C κ) X)
  exact h.trans (homOfVertex_valueDiscrete _)

/-- Presentable objects generate the nerve under small `κ`-filtered colimits. -/
theorem generatesUnderCardinalFilteredColimits_presentable :
    GeneratesUnderCardinalFilteredColimits κ
      {x : (nerve C) _⦋0⦌ | isCardinalPresentable C κ (nerveEquiv x)} := by
  refine (generatesUnderCardinalFilteredColimits_nerve_iff _).2 fun P hP hc ↦
    eq_top_iff.2 fun X _ ↦ ?_
  obtain ⟨J, _, _, h⟩ :=
    (isCardinalFilteredGenerator_isCardinalPresentable C κ).exists_colimitsOfShape X
  have := hc J
  exact ObjectProperty.colimitsOfShape_le P J X (ObjectProperty.colimitsOfShape_monotone _ hP _ h)

/-- The nerve of a small category is small. -/
theorem small_smallNerve_obj (A : Type) [Category.{0} A] (n : SimplexCategoryᵒᵖ) :
    Small.{0} ((FunctorNerve.smallNerve.{0} A).obj n) := by
  have : Small.{0} (AsSmall.{1} A) := inferInstanceAs (Small.{0} (ULift.{1} A))
  have : LocallySmall.{0} (AsSmall.{1} A) :=
    ⟨fun X Y ↦ inferInstanceAs (Small.{0} (ULift.{1} (AsSmall.down.obj X ⟶ AsSmall.down.obj Y)))⟩
  exact small_nerve_obj_of_locallySmall (AsSmall.{1} A) n

/-- **The nerve of an accessible category is accessible.** -/
theorem exists_isEquivalence_indCategory_nerve : ∃ D : SSet.{1}, D.Quasicategory ∧
    (∀ n, Small.{0} (D.obj n)) ∧
      ∃ F : nerve C ⟶ (indCategory D κ hκ.out : SSet.{1}), IsEquivalence F := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  let B : SSet.{1} := FunctorNerve.smallNerve.{0} (Presentables C κ)ᵒᵖ
  refine ⟨B.op, JoyalHorn.quasicategory_op, fun n ↦ small_smallNerve_obj _ _, ?_⟩
  refine exists_isEquivalence_indCategory_op hκ.out
    ((isFullEmbedding_nerveMap (restrictedYoneda C κ)).1.comp (isFullEmbedding_valueDiscrete _))
    hasCardinalFilteredColimits_nerve.{0, 0, 1} (isCardinalContinuous_comp_valueDiscrete _
      (isCardinalAccessible_restrictedYoneda C κ))
    (generatesUnderCardinalFilteredColimits_presentable C κ) (fun s hs ↦ ?_) fun G hG ↦ ?_
  · obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
    obtain ⟨s, ⟨i⟩⟩ := exists_iso_presentablesι hs
    rw [homOfVertex_toSpaces]
    exact ⟨_, exists_isUniversalArrow_discrete
      ((corepresentableBy (op s)).ofIso ((restrictedYoneda C κ).mapIso i))⟩
  · obtain ⟨b, e, he⟩ := hG
    obtain ⟨a, rfl⟩ := exists_smallVertex_eq b
    obtain ⟨e', he'⟩ := exists_isUniversalArrow_discrete (corepresentableBy a)
    have h := areNaturallyEquivalent_of_isUniversalArrow he' he fun y ↦
      ⟨_, RepresentableTwoPoints.exists_iso_const _ _⟩
    rw [← homOfVertex_toSpaces, areNaturallyEquivalent_iff_natEquiv] at h
    have h' : ((ihom B).obj infinityCategoryOfSpaces.{0}).VertexIso (diagramVertex (homOfVertex _))
      (diagramVertex (homOfVertex G)) := h
    rw [diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq] at h'
    exact ⟨_, h'⟩

end FurtherNotions.AccessibleNerve

end

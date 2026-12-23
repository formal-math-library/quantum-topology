import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The category of the objects on which a transformation vanishes

Let `τ` be a transformation from a functor `T` to the identity of an abelian category `C`. If `T`
preserves colimits, then the objects on which `τ` vanishes are closed under subobjects, quotients,
limits and colimits. If `C` is a Grothendieck abelian category, then they have enough injective
objects. The inclusion of such a full subcategory is exact.

## Main results

* `FurtherNotions.WebsterWilliamson.isClosedUnderSubobjects_of_app`,
  `FurtherNotions.WebsterWilliamson.isClosedUnderQuotients_of_app`,
  `FurtherNotions.WebsterWilliamson.isClosedUnderLimitsOfShape_of_app`,
  `FurtherNotions.WebsterWilliamson.isClosedUnderColimitsOfShape_of_app`: the closure properties.
* `FurtherNotions.WebsterWilliamson.enoughInjectives_fullSubcategory`: the injective objects.
-/

open CategoryTheory Limits

universe w v u

namespace FurtherNotions.WebsterWilliamson

variable {C : Type u} [Category.{v} C] [Abelian C] {P : ObjectProperty C}

section

variable {T : C ⥤ C} {τ : T ⟶ 𝟭 C} (hP : ∀ X, P X ↔ τ.app X = 0)
include hP

theorem isClosedUnderSubobjects_of_app : P.IsClosedUnderSubobjects where
  prop_of_mono f _ h := (hP _).2 ((cancel_mono f).1
    ((τ.naturality f).symm.trans (by rw [(hP _).1 h, comp_zero, zero_comp])))

theorem isClosedUnderQuotients_of_app [PreservesFiniteColimits T] : P.IsClosedUnderQuotients where
  prop_of_epi f _ h := (hP _).2 ((cancel_epi (T.map f)).1
    ((τ.naturality f).trans (by rw [(hP _).1 h, comp_zero, zero_comp])))

variable (J : Type*) [Category* J]

theorem isClosedUnderLimitsOfShape_of_app : P.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨c⟩
    refine (hP X).2 (c.isLimit.hom_ext fun j ↦ (τ.naturality (c.π.app j)).symm.trans ?_)
    rw [(hP _).1 (c.prop_diag_obj j), comp_zero, zero_comp]

theorem isClosedUnderColimitsOfShape_of_app [PreservesColimitsOfShape J T] :
    P.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨c⟩
    refine (hP X).2 ((isColimitOfPreserves T c.isColimit).hom_ext fun j ↦
      (τ.naturality (c.ι.app j)).trans ?_)
    rw [(hP _).1 (c.prop_diag_obj j), comp_zero, zero_comp]

end

section Exact

variable (P) [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
  [P.IsClosedUnderFiniteProducts]

instance : PreservesFiniteLimits P.ι :=
  have := P.preservesKernels_ι
  P.ι.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits P.ι :=
  have := P.preservesCokernels_ι
  P.ι.preservesFiniteColimits_of_preservesCokernels

end Exact

section Lift

variable {B : Type*} [Category* B] (P) (G : B ⥤ C) (h : ∀ X, P (G.obj X))

omit [Abelian C] in
theorem preservesFiniteLimits_lift [PreservesFiniteLimits G] :
    PreservesFiniteLimits (P.lift G h) where
  preservesFiniteLimits J _ _ :=
    have : PreservesLimitsOfShape J (P.lift G h ⋙ P.ι) :=
      inferInstanceAs (PreservesLimitsOfShape J G)
    preservesLimitsOfShape_of_reflects_of_preserves _ P.ι

omit [Abelian C] in
theorem preservesFiniteColimits_lift [PreservesFiniteColimits G] :
    PreservesFiniteColimits (P.lift G h) where
  preservesFiniteColimits J _ _ :=
    have : PreservesColimitsOfShape J (P.lift G h ⋙ P.ι) :=
      inferInstanceAs (PreservesColimitsOfShape J G)
    preservesColimitsOfShape_of_reflects_of_preserves _ P.ι

end Lift

/-- In a Grothendieck abelian category, the full subcategory of a class of objects that is closed
under subobjects, quotients and coproducts has enough injective objects. -/
theorem enoughInjectives_fullSubcategory [IsGrothendieckAbelian.{w} C] [EnoughInjectives C]
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] [P.ContainsZero]
    [∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J)] :
    EnoughInjectives P.FullSubcategory := by
  have h (X : C) : ∃ (J : C) (j : J ⟶ X), Mono j ∧ P J ∧
      ∀ {Y : C} (f : Y ⟶ X), P Y → ∃ g, g ≫ j = f := by
    let s : Set (Subobject X) := {Y | P Y}
    refine ⟨Subobject.sSup s, (Subobject.sSup s).arrow, inferInstance, ?_, fun {Y} f hY ↦ ?_⟩
    · refine P.prop_of_iso (Subobject.underlyingIso _).symm (P.prop_of_epi
        (factorThruImage (Subobject.smallCoproductDesc s)) (P.prop_colimit _ fun j ↦ ?_))
      obtain ⟨Y, hY, h⟩ := j.as.2
      change P (((equivShrink (Subobject X)).symm j.as.1 : Subobject X) : C)
      rwa [← h, Equiv.symm_apply_apply]
    · have h : imageSubobject f ≤ Subobject.sSup s :=
        Subobject.le_sSup s _ (P.prop_of_epi (factorThruImageSubobject f) hY)
      exact ⟨factorThruImageSubobject f ≫ Subobject.ofLE _ _ h, by simp⟩
  refine ⟨fun X ↦ ?_⟩
  obtain ⟨J, j, hj, hJ, h⟩ := h (Injective.under X.obj)
  obtain ⟨f, hf⟩ := h (Injective.ι X.obj) X.property
  have := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  refine ⟨⟨J, hJ⟩, ⟨fun {A B} g m hm ↦ ?_⟩, P.homMk f, ?_⟩
  · obtain ⟨r, hr⟩ := h (Injective.factorThru (g.hom ≫ j) (P.ι.map m)) B.property
    have h' : m.hom ≫ r ≫ j = g.hom ≫ j :=
      (congrArg (m.hom ≫ ·) hr).trans (Injective.comp_factorThru (g.hom ≫ j) (P.ι.map m))
    exact ⟨P.homMk r, ObjectProperty.hom_ext _ ((cancel_mono j).1 ((Category.assoc ..).trans h'))⟩
  · have : Mono f := mono_of_mono_fac hf
    exact P.ι.mono_of_mono_map this

end FurtherNotions.WebsterWilliamson

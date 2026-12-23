import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.EssentialImage

/-!
# Reflection by a functor that keeps a restriction

Let `R : Q ⥤ B` and `L : Q ⥤ Q` with `L ⋙ R = R`. Call `Z` local if `R` is bijective on the
morphisms into `Z`. If every value of `L` is local, then `L` is a reflection onto its essential
image, which consists of the local objects.

## Main results

* `FoundationalLemmas.SpectrificationBelow.exists_reflection_of_bijective`: the unit with its
  universal property and
  the adjunction.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory

namespace FoundationalLemmas.SpectrificationBelow

variable {Q : Type u₁} [Category.{v₁} Q] {B : Type u₂} [Category.{v₂} B]

/-- **Reflection.**  If `L` keeps `R` and `R` is bijective on the morphisms into every value of
`L`, there is a unit `η` over the identity of `R` with the universal property against all such
objects, these objects form the essential image of `L`, and `L` is left adjoint to the inclusion
of its essential image. -/
theorem exists_reflection_of_bijective (R : Q ⥤ B) (L : Q ⥤ Q) (e : L ⋙ R = R)
    (hL : ∀ X Y, Function.Bijective fun f : Y ⟶ L.obj X ↦ R.map f) :
    ∃ η : 𝟭 Q ⟶ L,
      (∀ X, R.map (η.app X) = eqToHom (Functor.congr_obj e X).symm) ∧
      (∀ X Z, (∀ Y, Function.Bijective fun f : Y ⟶ Z ↦ R.map f) →
        Function.Bijective fun f : L.obj X ⟶ Z ↦ η.app X ≫ f) ∧
      (∀ Z, L.essImage Z ↔ ∀ Y, Function.Bijective fun f : Y ⟶ Z ↦ R.map f) ∧
      (∀ Z, L.essImage Z ↔ IsIso (η.app Z)) ∧
      ∃ adj : L.essImage.lift L L.obj_mem_essImage ⊣ L.essImage.ι,
        ∀ X, adj.unit.app X = η.app X := by
  have ex : ∀ X, ∃ f : X ⟶ L.obj X, R.map f = eqToHom (Functor.congr_obj e X).symm :=
    fun X ↦ (hL X X).2 _
  choose η hη using ex
  have nat : ∀ {X Y : Q} (f : X ⟶ Y), f ≫ η Y = η X ≫ L.map f := fun {X Y} f ↦ by
    refine (hL Y X).1 ?_
    have he := Functor.congr_hom e f
    simp only [Functor.comp_map] at he
    simp [hη, he]
  have loc : ∀ X Z, (∀ Y, Function.Bijective fun f : Y ⟶ Z ↦ R.map f) →
      Function.Bijective fun f : L.obj X ⟶ Z ↦ η X ≫ f := by
    refine fun X Z hZ ↦ ⟨fun f f' h ↦ (hZ _).1 ?_, fun g ↦ ?_⟩
    · simpa [hη, cancel_epi] using congrArg R.map h
    · obtain ⟨f, hf⟩ := (hZ (L.obj X)).2 (eqToHom (Functor.congr_obj e X) ≫ R.map g)
      refine ⟨f, (hZ X).1 ?_⟩
      simp only at hf
      simp [hη, hf]
  have bij : ∀ Z, L.essImage Z → ∀ Y, Function.Bijective fun f : Y ⟶ Z ↦ R.map f := by
    rintro Z ⟨X, ⟨i⟩⟩ Y
    refine ⟨fun f f' h ↦ ?_, fun g ↦ ?_⟩
    · refine (cancel_mono i.inv).1 ((hL X Y).1 ?_)
      simp only at h
      simp [h]
    · obtain ⟨f, hf⟩ := (hL X Y).2 (g ≫ R.map i.inv)
      refine ⟨f ≫ i.hom, ?_⟩
      simp only at hf
      simp [hf, ← R.map_comp]
  have iso : ∀ Z, (∀ Y, Function.Bijective fun f : Y ⟶ Z ↦ R.map f) → IsIso (η Z) := by
    intro Z hZ
    obtain ⟨g, hg⟩ := (loc Z Z hZ).2 (𝟙 Z)
    refine ⟨g, hg, (loc Z (L.obj Z) (hL Z)).1 ?_⟩
    simp only at hg
    simp [reassoc_of% hg]
  have mem : ∀ Z, IsIso (η Z) → L.essImage Z := fun Z _ ↦ ⟨Z, ⟨(asIso (η Z)).symm⟩⟩
  refine ⟨{ app := η, naturality := fun X Y f ↦ nat f }, hη, loc,
    fun Z ↦ ⟨bij Z, fun h ↦ mem Z (iso Z h)⟩,
    fun Z ↦ ⟨fun h ↦ iso Z (bij Z h), mem Z⟩,
    Adjunction.mkOfHomEquiv
      { homEquiv := fun X Z ↦
          { toFun := fun f ↦ η X ≫ f.hom
            invFun := fun g ↦ ObjectProperty.homMk
              (Function.surjInv (loc X Z.obj (bij Z.obj Z.property)).2 g)
            left_inv := fun f ↦ ObjectProperty.hom_ext _
              ((loc X Z.obj (bij Z.obj Z.property)).1
                (Function.surjInv_eq (loc X Z.obj (bij Z.obj Z.property)).2 _))
            right_inv := fun g ↦ Function.surjInv_eq (loc X Z.obj (bij Z.obj Z.property)).2 g }
        homEquiv_naturality_left_symm := fun {X' X Z} f g ↦ ?_ }, fun X ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ ((loc X' Z.obj (bij Z.obj Z.property)).1 ?_)
    simp only [Equiv.coe_fn_symm_mk, ObjectProperty.homMk_hom,
      ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.lift_map, Function.surjInv_eq (loc X' Z.obj (bij Z.obj Z.property)).2]
    rw [← reassoc_of% (nat f), Function.surjInv_eq (loc X Z.obj (bij Z.obj Z.property)).2]
  · simp [Adjunction.mkOfHomEquiv_unit_app]

end FoundationalLemmas.SpectrificationBelow

/-
The foams from the identity web to a complex of webs that is moved in both gradings.
-/
import Canon.FoamCategories.Sl2.SkewHoweRepresentation
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Foams from the identity web to moved complexes

* `FurtherTheory.ShiftedHoms.translate`: the translation of the 1-morphisms of `FoamZero m`, which
  is additive and fully faithful.
* `FurtherTheory.ShiftedHoms.homologyShiftIso`, `FurtherTheory.ShiftedHoms.homologyTranslateIso`:
  the homology of the foams from the identity web to a complex of webs that is moved in one of the
  two gradings is that before the move, in moved degrees.
-/

open CategoryTheory Bicategory Opposite
open FoamCat FoamCat.Sl2

noncomputable section

universe v

namespace FurtherTheory.ShiftedHoms

section General

variable {C D : Type*} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

/-- A fully faithful additive functor is so on formal sums. -/
def mapMatFullyFaithful (h : F.FullyFaithful) : F.mapMat_.FullyFaithful where
  preimage f := fun i j => h.preimage (f i j)
  map_preimage _ := Mat_.hom_ext _ _ fun _ _ => h.map_preimage _
  preimage_map _ := Mat_.hom_ext _ _ fun _ _ => h.preimage_map _

/-- The morphisms from the image of an object under a fully faithful additive functor. -/
def coyonedaIso (h : F.FullyFaithful) (A : C) :
    preadditiveCoyoneda.obj (op A) ≅ F ⋙ preadditiveCoyoneda.obj (op (F.obj A)) :=
  NatIso.ofComponents
    (fun X => (AddEquiv.mk' h.homEquiv fun f g => F.map_add : (A ⟶ X) ≃+ (F.obj A ⟶ F.obj X)
      ).toAddCommGrpIso)
    fun f => by
      ext g
      exact F.map_comp g f

/-- Translation of formal shifts is bijective on 2-morphisms. -/
def translationFullyFaithful {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [Grading B] (a b : Shifted B) (t : ℤ) : (Shifted.translation a b t).FullyFaithful where
  preimage {X Y} f := ⟨f.1, Grading.mem_of_eq (by
    change X.2 + t - (Y.2 + t) = X.2 - Y.2
    ring) f.2⟩

end General

variable {m : ℕ}

/-- The translation `x ↦ x{t}` of the 1-morphisms of `FoamZero m`. -/
abbrev translate (a b : FoamZero m) (t : ℤ) : (a ⟶ b) ⥤ (a ⟶ b) :=
  (Shifted.translation (FormalSums.as (C := Shifted (FoamZeroDiagrams m)) a)
    (FormalSums.as (C := Shifted (FoamZeroDiagrams m)) b) t).mapMat_

/-- Translation is additive on 2-morphisms. -/
instance (a b : FoamZero m) (t : ℤ) : (translate a b t).Additive :=
  ⟨Mat_.hom_ext _ _ fun _ _ => (Shifted.translation _ _ t).map_add⟩

/-- The foams from the identity web multiplied by `q ^ k`. -/
abbrev homs (ℓ : Labels m) (k : ℤ) :
    (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ⥤ AddCommGrpCat :=
  preadditiveCoyoneda.obj (op (FoamZero.web [] (-k) rfl))

/-- The translation of a shifted identity web. -/
theorem translate_web (ℓ : Labels m) {s t s' : ℤ} (h : s + t = s') :
    (translate _ _ t).obj (FoamZero.web [] s rfl : FoamZero.obj m (some ℓ) ⟶
      FoamZero.obj m (some ℓ)) = FoamZero.web [] s' rfl := by
  subst h
  rfl

/-- The foams from a shifted identity web to a translated web. -/
def homsIso (ℓ : Labels m) {k k' t : ℤ} (h : k + t = k') :
    homs ℓ k' ≅ translate _ _ t ⋙ homs ℓ k :=
  coyonedaIso (translate _ _ t) (mapMatFullyFaithful _ (translationFullyFaithful _ _ t)) _ ≪≫
    eqToIso (congrArg (fun A => translate _ _ t ⋙ preadditiveCoyoneda.obj (op A))
      (translate_web ℓ (by omega)))

variable (ℓ : Labels m) (K : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ)

/-- The homology of the foams of degree `k` from the identity web to a complex. -/
abbrev homology (h k : ℤ) : AddCommGrpCat :=
  (((homs ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology h

/-- The homology of the foams from the identity web to a complex in other degrees. -/
def homologyShiftIso {h h' s : ℤ} (hh : h + s = h') (k : ℤ) :
    homology ℓ ((shiftFunctor _ s).obj K) h k ≅ homology ℓ K h' k :=
  (HomologicalComplex.homologyFunctor _ _ h).mapIso
      (((homs ℓ k).mapCochainComplexShiftIso s).app K) ≪≫
    ((HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) 0).shiftIso s h h'
      (by omega)).app _

/-- The homology of the foams from the identity web to a translated complex. -/
def homologyTranslateIso (h : ℤ) {k k' t : ℤ} (hk : k + t = k') :
    homology ℓ (((translate _ _ t).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) h k ≅
      homology ℓ K h k' :=
  (HomologicalComplex.homologyFunctor _ _ h).mapIso
    ((NatIso.mapHomologicalComplex (homsIso ℓ hk) (ComplexShape.up ℤ)).symm.app K)

end FurtherTheory.ShiftedHoms

end

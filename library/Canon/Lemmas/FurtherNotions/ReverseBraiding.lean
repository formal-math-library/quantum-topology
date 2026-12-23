import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate

/-!
# Reversing the braiding over super vector spaces

A braided fusion category with Müger centre `sVect` stays one when its braiding is replaced by the
inverse braiding, because the braiding of `sVect` is symmetric.

## Main definitions

* `FurtherNotions.ReverseBraiding.reverse k`: reversing the braiding, as a functor.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat HigherFusion

namespace FurtherNotions.ReverseBraiding

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {D : Type*}
  [Category* D] [MonoidalCategory D] [BraidedCategory D]

/-- A braided functor respects the inverse braidings. -/
theorem reverse_braided (F : C ⥤ D) [F.Braided] (X Y : C) :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (β_ Y X).inv =
      (β_ (F.obj Y) (F.obj X)).inv ≫ Functor.LaxMonoidal.μ F Y X := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← Functor.LaxBraided.braided, Category.assoc,
    ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

/-- Reversing the braiding does not change the transparent objects. -/
theorem mugerCenter_reverse : @mugerCenter D _ _ (reverseBraiding D) = mugerCenter D := by
  ext X
  refine forall_congr' fun Y => forall_congr' fun _ => ?_
  change (β_ Y X).inv ≫ (β_ X Y).inv = 𝟙 _ ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _
  rw [Iso.inv_comp_eq, Category.comp_id, ← Iso.eq_inv_comp, Category.comp_id]
  exact ⟨fun h => by rw [h], fun h => by rw [h]⟩

end General

variable {k : Type u} [Field k]

/-- A braided fusion category with Müger centre `sVect`, with the inverse braiding. -/
def reverseObj (A : SVectNondegenerate k) : SVectNondegenerate k where
  carrier := A.carrier
  braidedCategory := reverseBraiding A.carrier
  embedding := A.embedding
  braided := @Functor.Braided.mk _ _ _ _ _ _ _ (reverseBraiding A.carrier) A.embedding inferInstance
    fun X Y => (congrArg (_ ≫ A.embedding.map ·)
      (SymmetricCategory.braiding_swap_eq_inv_braiding Y X)).trans (reverse_braided A.embedding X Y)
  embedding_linear := A.embedding_linear
  essImage_embedding := A.essImage_embedding.trans mugerCenter_reverse.symm

/-- A compatible braided equivalence, between the categories with the inverse braidings. -/
def reverseMap {A B : SVectNondegenerate k} (f : SVectNondegenerate.Hom A B) :
    SVectNondegenerate.Hom (reverseObj A) (reverseObj B) :=
  @SVectNondegenerate.Hom.mk k _ (reverseObj A) (reverseObj B) f.functor
    (@Functor.Braided.mk _ _ _ (reverseBraiding A.carrier) _ _ _ (reverseBraiding B.carrier)
      f.functor inferInstance fun X Y => reverse_braided f.functor X Y)
    f.equivalence f.iso f.isMonoidal

variable (k) in
/-- Reversing the braiding, as a functor. -/
def reverse : SVectNondegenerate k ⥤ SVectNondegenerate k where
  obj := reverseObj
  map := reverseMap
  map_id _ := rfl
  map_comp _ _ := rfl

end FurtherNotions.ReverseBraiding

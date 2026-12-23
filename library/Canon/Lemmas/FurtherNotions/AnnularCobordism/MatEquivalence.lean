/-
Equivalences between categories of formal direct sums.
-/
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Functors between categories of formal direct sums

A fully faithful additive functor induces one between the categories of formal finite direct sums.
It is an equivalence if every object of the target is a finite direct sum of objects in the image.

## Main results

* `FurtherNotions.isEquivalence_mapMat`: the equivalence.
-/

open CategoryTheory Limits

namespace FurtherNotions

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] (F : C ⥤ D)
  [F.Additive]

instance : F.mapMat_.Additive where
  map_add := by
    intros
    exact Mat_.hom_ext _ _ fun _ _ => F.map_add

instance [F.Faithful] : F.mapMat_.Faithful where
  map_injective h := Mat_.hom_ext _ _ fun i j => F.map_injective (congr_fun (congr_fun h i) j)

instance [F.Full] : F.mapMat_.Full where
  map_surjective f := ⟨fun i j => F.preimage (f i j), Mat_.hom_ext _ _ fun _ _ => F.map_preimage _⟩

/-- If every object of `D` is a finite direct sum of objects in the image of the fully faithful
functor `F`, then `F` induces an equivalence of the categories of formal direct sums. -/
theorem isEquivalence_mapMat [F.Full] [F.Faithful]
    (h : ∀ Y : D, ∃ (M : Mat_ C) (i : ∀ a, F.obj (M.X a) ⟶ Y) (p : ∀ a, Y ⟶ F.obj (M.X a)),
      (∀ a, i a ≫ p a = 𝟙 _) ∧ (∀ a b, a ≠ b → i a ≫ p b = 0) ∧ ∑ a, p a ≫ i a = 𝟙 Y) :
    F.mapMat_.IsEquivalence where
  essSurj := ⟨fun N => by
    have key : ∀ Y : D, ∃ M : Mat_ C, Nonempty (F.mapMat_.obj M ≅ (Mat_.embedding D).obj Y) := by
      intro Y
      obtain ⟨M, i, p, h1, h2, h3⟩ := h Y
      refine ⟨M, ⟨⟨fun a _ => i a, fun _ a => p a, ?_, ?_⟩⟩⟩
      · refine Mat_.hom_ext _ _ fun a b =>
          (Fintype.sum_unique fun _ : PUnit => i a ≫ p b).trans ?_
        by_cases hab : a = b
        · subst hab
          exact (h1 a).trans (Mat_.id_apply_self (F.mapMat_.obj M) a).symm
        · exact (h2 a b hab).trans (Mat_.id_apply_of_ne _ _ _ hab).symm
      · exact Mat_.hom_ext _ _ fun a b => h3.trans (Mat_.id_apply_self _ a).symm
    choose M e using key
    exact ⟨⨁ fun j => M (N.X j), ⟨(F.mapMat_.mapBiproduct _).trans
      ((biproduct.mapIso fun j => (e (N.X j)).some).trans (N.isoBiproductEmbedding).symm)⟩⟩⟩

end FurtherNotions

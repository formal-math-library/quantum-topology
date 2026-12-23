import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.CentreLift

/-!
# The two actions of a braided category on itself

A braided monoidal category `B` acts on itself from both sides, by the braiding and by its inverse.
On transparent objects the two actions agree.  The objects of the Drinfeld centre of `B` that
centralise both actions are the transparent objects of `B`.

## Main definitions and results

* `TensorCat.selfIso`: the two functors to the Drinfeld centre from a category with transparent
  image in `B` are isomorphic; `TensorCat.isMonoidal_selfIso`: as monoidal functors.
* `TensorCat.essImage_comp_ofBraided`: the centraliser of both actions.
-/

universe v v₁ u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {E : Type u} [Category.{v} E] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
  [BraidedCategory B] {e : E ⥤ B}

/-- An object in the image of a functor onto the Müger centre is transparent. -/
theorem centralize_of_essImage_eq (h : e.essImage = mugerCenter B) (X : E) (Y : B) :
    Centralize (e.obj X) Y :=
  (congrFun h (e.obj X)).mp (e.obj_mem_essImage X) Y trivial

/-- The two functors from `E` to the Drinfeld centre of `B`, by the inverse braiding and by the
braiding, agree if the image of `E` is the Müger centre. -/
noncomputable def selfIso (h : e.essImage = mugerCenter B) :
    e ⋙ DrinfeldCenter.ofReverseBraided B ≅ e ⋙ DrinfeldCenter.ofBraided B :=
  NatIso.ofComponents (fun X => DrinfeldCenter.isoMk (Iso.refl (e.obj X)) fun U => by
    change 𝟙 (e.obj X) ▷ U ≫ (β_ (e.obj X) U).hom = (β_ U (e.obj X)).inv ≫ U ◁ 𝟙 (e.obj X)
    rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]
    exact (centralize_of_essImage_eq h X U).symm.braiding_hom_eq_inv)
    fun f => DrinfeldCenter.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism of the two functors from `E` to the Drinfeld centre is monoidal. -/
theorem isMonoidal_selfIso [MonoidalCategory E] [e.Monoidal] (h : e.essImage = mugerCenter B) :
    NatTrans.IsMonoidal (selfIso h).hom where
  unit := DrinfeldCenter.hom_ext (Category.comp_id _)
  tensor X Y := DrinfeldCenter.hom_ext <| by
    change (𝟙 _ ≫ μ e X Y) ≫ 𝟙 _ = (𝟙 (e.obj X) ⊗ₘ 𝟙 (e.obj Y)) ≫ 𝟙 _ ≫ μ e X Y
    simp

/-- **The centraliser of both actions.**  An object of the Drinfeld centre of `B` centralises the
two actions of `B` on itself exactly when it comes from the Müger centre of `B`. -/
theorem essImage_comp_ofBraided (h : e.essImage = mugerCenter B) :
    (e ⋙ DrinfeldCenter.ofBraided B).essImage =
      centralizer ((DrinfeldCenter.ofBraided B).essImage ⊔
        (DrinfeldCenter.ofReverseBraided B).essImage) := by
  have := DrinfeldCenter.faithful_ofReverseBraided (C := B)
  ext Y
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    refine fun W hW => Centralize.of_iso_left i ?_
    rcases hW with ⟨V, ⟨j⟩⟩ | ⟨V, ⟨j⟩⟩
    · exact Centralize.of_iso_right j
        (DrinfeldCenter.hom_ext (centralize_of_essImage_eq h X V))
    · exact Centralize.of_iso_right j
        (DrinfeldCenter.centralize_ofBraided_ofReverseBraided (e.obj X) V)
  · intro hY
    have h₁ : (DrinfeldCenter.ofReverseBraided B).essImage Y := by
      rw [← DrinfeldCenter.centralizer_essImage_ofBraided]
      exact fun W hW => hY W (Or.inl hW)
    obtain ⟨V, ⟨i⟩⟩ := h₁
    have h₂ : mugerCenter B V := fun W _ => by
      have h₃ : Centralize ((DrinfeldCenter.ofReverseBraided B).obj V)
          ((DrinfeldCenter.ofReverseBraided B).obj W) :=
        Centralize.of_iso_left i.symm (hY _ (Or.inr (Functor.obj_mem_essImage _ W)))
      have h₄ := congrArg (DrinfeldCenter.forget B).map h₃
      change (β_ W V).inv ≫ (β_ V W).inv = 𝟙 _ at h₄
      rw [Centralize, ← (Iso.comp_inv_eq_id _).mp h₄, Iso.inv_hom_id]
    rw [← h] at h₂
    obtain ⟨X, ⟨j⟩⟩ := h₂
    exact ⟨X, ⟨(selfIso h).symm.app X ≪≫ (DrinfeldCenter.ofReverseBraided B).mapIso j ≪≫ i⟩⟩

/-- A braided functor onto the Müger centre is also braided for the reversed braidings, if it is
faithful. -/
theorem braided_reverse_of_essImage_eq [MonoidalCategory E] [BraidedCategory E] [e.Braided]
    [e.Faithful] (h : e.essImage = mugerCenter B) (X Y : E) :
    μ e X Y ≫ e.map (β_ Y X).inv = (β_ (e.obj X) (e.obj Y)).hom ≫ μ e Y X := by
  have hs : Centralize X Y := Centralize.of_map e (centralize_of_essImage_eq h X (e.obj Y))
  rw [← hs.symm.braiding_hom_eq_inv, Functor.Braided.braided]

end TensorCat

/-
Categories and functors with identities as the only 2-morphisms.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.Basic

/-!
# Categories without proper 2-morphisms

Categories and functors form a concrete 2-category whose only 2-morphisms are the identities. It
tells 2-morphisms from natural transformations.
-/

universe u v

namespace FurtherNotions.IdentityTwoCells

open CategoryTheory FieldTheoryResults

/-- Categories, functors and the identities of functors. -/
def identities : ConcreteTwoCategory.{u, v} where
  Str _ := PUnit
  MapStr _ _ _ := PUnit
  IsTwoCell {_ _ _ _ _ _ F G} _ _ α := ∃ h : F = G, α = eqToHom h
  idStr _ := ⟨⟩
  compStr _ _ := ⟨⟩
  id_compStr _ := rfl
  compStr_id _ := rfl
  compStr_assoc _ _ _ := rfl
  twoCell_id _ := ⟨rfl, rfl⟩
  twoCell_comp := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩
  twoCell_inv := by
    rintro _ _ _ _ _ _ F G _ _ α ⟨rfl, h⟩
    exact ⟨rfl, by simpa [h] using α.hom_inv_id⟩
  twoCell_whiskerLeft := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩
    exact ⟨rfl, by simp⟩
  twoCell_whiskerRight := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl⟩ _ _
    exact ⟨rfl, by simp⟩
  pullbackStr _ _ := ⟨⟩
  fstStr _ _ := ⟨⟩
  sndStr _ _ := ⟨⟩
  square _ _ := Sigma.ext StrictPullback.π₁_comp_eq HEq.rfl
  liftStr _ _ _ := ⟨⟩
  liftStr_fst _ _ _ := rfl
  liftStr_snd _ _ _ := rfl
  mapStr_ext _ _ := rfl
  twoCell_ext := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J K _ _ α ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
    have h : J = K := CategoryTheory.Functor.ext
      (fun x => StrictPullback.ext (Functor.congr_obj h₁ x) (Functor.congr_obj h₂ x))
      fun x y f => by
        ext
        · simp only [StrictPullback.comp_fst, StrictPullback.eqToHom_fst]
          exact Functor.congr_hom h₁ f
        · simp only [StrictPullback.comp_snd, StrictPullback.eqToHom_snd]
          exact Functor.congr_hom h₂ f
    subst h
    refine ⟨rfl, NatTrans.ext (funext fun x => StrictPullback.hom_ext ?_ ?_)⟩
    · exact congrArg (fun β => β.app x) e₁
    · exact congrArg (fun β => β.app x) e₂

end FurtherNotions.IdentityTwoCells

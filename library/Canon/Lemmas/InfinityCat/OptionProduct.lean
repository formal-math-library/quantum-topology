/- Products with one more factor -/
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Equivalences to a product with one more factor

A product indexed by `Option ι` is the product of the factor at `none` and of the product of the
others.

## Main results

* `InfinityCat.isEquivalence_lift_of_option`
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A joint equivalence to a family with one more member, as one to a product. -/
theorem isEquivalence_lift_of_option {ι : Type} {X : SSet.{u}} {Z : Option ι → SSet.{u}}
    [HasProduct Z] [HasProduct fun i => Z (some i)] (F : ∀ o, X ⟶ Z o)
    (h : IsEquivalence (Pi.lift F)) :
    IsEquivalence (lift (Pi.lift fun i => F (some i)) (F none)) := by
  let e : ∏ᶜ Z ⟶ (∏ᶜ fun i => Z (some i)) ⊗ Z none :=
    lift (Pi.lift fun i => Pi.π Z (some i)) (Pi.π Z none)
  have : IsIso e := ⟨Pi.lift fun o => match o with
      | none => snd _ _
      | some i => fst _ _ ≫ Pi.π (fun i => Z (some i)) i,
    Pi.hom_ext _ _ fun o => by cases o <;> simp [e],
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => by simp [e]) (by simp [e])⟩
  have he : Pi.lift F ≫ e = lift (Pi.lift fun i => F (some i)) (F none) :=
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => by simp [e]) (by simp [e])
  obtain ⟨-, _, -⟩ := id h
  exact he ▸ h.comp (isEquivalence_of_isIso e)

end InfinityCat

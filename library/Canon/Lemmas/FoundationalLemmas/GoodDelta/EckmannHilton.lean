import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Two tensor products that commute with each other are equivalent

The argument of Eckmann and Hilton up to natural equivalence: two functors of two variables on a
quasicategory, each with a two-sided unit, that satisfy the interchange law for all families of
four objects are naturally equivalent.

## Main results

* `FoundationalLemmas.GoodDelta.areNaturallyEquivalent_of_interchange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- The functor `T` has the object `e` as a unit on either side, up to natural equivalence. -/
structure HasUnit {A : SSet.{u}} (T : A ⊗ A ⟶ A) (e : A _⦋0⦌) : Prop where
  left : AreNaturallyEquivalent (lift (SSet.const e) (𝟙 A) ≫ T) (𝟙 A)
  right : AreNaturallyEquivalent (lift (𝟙 A) (SSet.const e) ≫ T) (𝟙 A)

variable {A : SSet.{u}}

/-- The unit on the left of any family of objects. -/
theorem HasUnit.left_family {T : A ⊗ A ⟶ A} {e : A _⦋0⦌} (h : HasUnit T e) {K : SSet.{u}}
    (a : K ⟶ A) : AreNaturallyEquivalent (lift (SSet.const e) a ≫ T) a := by
  have k := h.left.comp_left a
  rwa [Category.comp_id, comp_lift_assoc, Category.comp_id, comp_const] at k

/-- The unit on the right of any family of objects. -/
theorem HasUnit.right_family {T : A ⊗ A ⟶ A} {e : A _⦋0⦌} (h : HasUnit T e) {K : SSet.{u}}
    (a : K ⟶ A) : AreNaturallyEquivalent (lift a (SSet.const e) ≫ T) a := by
  have k := h.right.comp_left a
  rwa [Category.comp_id, comp_lift_assoc, Category.comp_id, comp_const] at k

/-- **Eckmann–Hilton**: two functors of two variables with units that satisfy the interchange
law are naturally equivalent. -/
theorem areNaturallyEquivalent_of_interchange [Quasicategory A] {T₁ T₂ : A ⊗ A ⟶ A}
    {e₁ e₂ : A _⦋0⦌} (h₁ : HasUnit T₁ e₁) (h₂ : HasUnit T₂ e₂)
    (hI : ∀ a b c d : A ⊗ A ⟶ A, AreNaturallyEquivalent
      (lift (lift a b ≫ T₂) (lift c d ≫ T₂) ≫ T₁)
      (lift (lift a c ≫ T₁) (lift b d ≫ T₁) ≫ T₂)) :
    AreNaturallyEquivalent T₁ T₂ := by
  let x : A ⊗ A ⟶ A := fst A A
  let y : A ⊗ A ⟶ A := snd A A
  let u : A ⊗ A ⟶ A := SSet.const e₁
  let v : A ⊗ A ⟶ A := SSet.const e₂
  have units : AreNaturallyEquivalent u v :=
    ((h₁.left_family u).symm.trans
      (((h₂.right_family u).prod_lift (h₂.left_family u)).comp_right T₁).symm).trans
      ((hI u v v u).trans ((((h₁.left_family v).prod_lift (h₁.right_family v)).comp_right T₂).trans
        (h₂.left_family v)))
  have exchange :=
    ((((h₂.right_family x).prod_lift (h₂.left_family y)).comp_right T₁).symm.trans
      (hI x v v y)).trans
      (((((areNaturallyEquivalent_refl x).prod_lift units.symm).comp_right T₁).trans
        (h₁.right_family x)).prod_lift
        (((units.symm.prod_lift (areNaturallyEquivalent_refl y)).comp_right T₁).trans
          (h₁.left_family y)) |>.comp_right T₂)
  rwa [lift_fst_snd, Category.id_comp, Category.id_comp] at exchange

end FoundationalLemmas.GoodDelta

/-
The unit constraints of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Unit constraints

The tensor product, the unit object and the associator of a monoidal category determine its unit
constraints from the one at the unit object.

* `FurtherTheory.eq_of_unitor_unit_eq`: unit constraints that agree there agree.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory

variable {D : Type*} [Category D] {T : D → D → D}
  {W : ∀ (X : D) {Y Y' : D}, (Y ⟶ Y') → (T X Y ⟶ T X Y')}
  {W' : ∀ {X X' : D}, (X ⟶ X') → ∀ Y, (T X Y ⟶ T X' Y)}
  {H : ∀ {X X' Y Y' : D}, (X ⟶ X') → (Y ⟶ Y') → (T X Y ⟶ T X' Y')}
  {I : D} {a : ∀ X Y Z : D, T (T X Y) Z ≅ T X (T Y Z)} {l l' : ∀ X, T I X ≅ X}
  {r r' : ∀ X, T X I ≅ X}

/-- Two monoidal categories that can only differ in their unit constraints have the same ones if
these agree at the unit object. -/
theorem eq_of_unitor_unit_eq {m m' : MonoidalCategory D}
    (hm : m.toMonoidalCategoryStruct = ⟨T, W, W', H, I, a, l, r⟩)
    (hm' : m'.toMonoidalCategoryStruct = ⟨T, W, W', H, I, a, l', r'⟩)
    (h : l I = l' I) : l = l' ∧ r = r' := by
  have t (X Y : D) : (a X I Y).hom ≫ W X (l Y).hom = W' (r X).hom Y := by
    have := m.triangle X Y
    rw [hm] at this
    exact this
  have t' (X Y : D) : (a X I Y).hom ≫ W X (l' Y).hom = W' (r' X).hom Y := by
    have := m'.triangle X Y
    rw [hm'] at this
    exact this
  have u : (l I).hom = (r I).hom := by
    have := @unitors_equal D _ m
    rw [hm] at this
    exact this
  have u' : (l' I).hom = (r' I).hom := by
    have := @unitors_equal D _ m'
    rw [hm'] at this
    exact this
  refine ⟨funext fun X => Iso.ext ?_, funext fun X => Iso.ext ?_⟩
  · have f := fun h => (@whiskerLeft_iff D _ m _ _ (l X).hom (l' X).hom).1 h
    rw [hm] at f
    refine f ((cancel_epi (a I I X).hom).1 ?_)
    exact (t I X).trans ((congrArg (W' · X) (u.symm.trans ((congrArg Iso.hom h).trans u'))).trans
      (t' I X).symm)
  · have f := fun h => (@whiskerRight_iff D _ m _ _ (r X).hom (r' X).hom).1 h
    rw [hm] at f
    exact f ((t X I).symm.trans ((congrArg (fun e => (a X I I).hom ≫ W X (Iso.hom e)) h).trans
      (t' X I)))

end FurtherTheory

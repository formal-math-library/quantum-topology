/-
Ladders through the zero object of the 2-categories of sl_2 foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweInverses
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Ladders with a label out of range

A ladder that leaves the labels `0`, `1`, `2` ends at the zero object, as that object absorbs
every rung, and the identity foam of such a ladder vanishes: the ladder, each of its shifts and
each formal sum of them is a zero object.

## Main results

* `FoamCat.Sl2.isZero_of_act_eq_none`: a ladder to the zero object is zero.
* `FoamCat.Sl2.isZero_formalSum_of_act_eq_none`: so are the shifts and the formal sums of them.
-/

open CategoryTheory CategoryTheory.Limits PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)}

/-- A ladder that ends at the zero object is a zero object. -/
theorem isZero_of_act_eq_none (hR : ∀ x u v, relations x u v ⊆ R x u v)
    {a b : PresentedBicategory ℤ Rung.act Gen.reg Gen.dom Gen.cod R} (f : a ⟶ b)
    (hb : b.as = none) : IsZero f := by
  rw [IsZero.iff_id_eq_zero, id_eq_cell, cell_eq_zero_iff]
  have hact : wordAct Rung.act f.1 a.as = none := f.2.trans hb
  have h := whisk_mem_ideal (k := ℤ) (act := Rung.act) (reg := Gen.reg) (dom := Gen.dom)
    (cod := Gen.cod) (R := R) (a := a.as) [] f.1 (x := []) (y := [])
    (mem_ideal_of_mem (hR _ [] [] (Or.inr (Or.inr ⟨hact, rfl, rfl, rfl⟩)))
      (one_mem_cells _ _))
  simpa using h

/-- A formal sum of shifted ladders to the zero object is a zero object, in any 2-category of
foams in which the relations of foams hold. -/
theorem isZero_formalSum_of_act_eq_none (hR : ∀ x u v, relations x u v ⊆ R x u v)
    [Bicategory.Grading (PresentedBicategory ℤ Rung.act Gen.reg Gen.dom Gen.cod R)]
    {a b : Bicategory.Shifted (PresentedBicategory ℤ Rung.act Gen.reg Gen.dom Gen.cod R)}
    (X : Mat_ (Bicategory.Shifted.Hom a b)) (hb : b.as.as = none) : IsZero X := by
  have key : ∀ f : Bicategory.Shifted.Hom a b, IsZero f := fun f => by
    rw [IsZero.iff_id_eq_zero]
    exact Subtype.ext ((isZero_of_act_eq_none hR f.hom hb).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  ext i j
  exact (key (X.X i)).eq_of_src _ _

end FoamCat.Sl2

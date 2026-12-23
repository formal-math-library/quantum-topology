/-
Webs into the zero object of sl_n foams are zero.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory

/-!
# The zero object of `sl_n` foams

* `FoamCat.NFoamDiagrams.id_eq_zero`: the identity of a web into the zero object is zero.
* `FoamCat.NFoam.eq_zero_of_none`: all matrices between sums of such webs are zero.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The identity foam of a web into the zero object is zero. -/
theorem NFoamDiagrams.id_eq_zero {a b : NFoamDiagrams k n} (f : a ⟶ b)
    (hb : eraseObject (FoamTwoCategory.label b) = none) : 𝟙 f = 0 :=
  (Limits.IsZero.iff_id_eq_zero f).1
    (FoamTwoCategory.isZero_of_wordAct ((FoamTwoCategory.wordAct_word f).elim (·.trans hb) id))

/-- Into the zero object every matrix of foams is zero. -/
theorem NFoam.eq_zero_of_none {a b : NFoam k n}
    (hb : eraseObject (FoamTwoCategory.label (underObj b)) = none) {F G : a ⟶ b} (η : F ⟶ G)
    (p : F.ι) (q : G.ι) : η p q = 0 := by
  refine Subtype.ext ?_
  have h := NFoamDiagrams.id_eq_zero (F.X p).1 hb
  change (η p q).1 = 0
  rw [← Category.id_comp (η p q).1, h, Limits.zero_comp]

end FoamCat

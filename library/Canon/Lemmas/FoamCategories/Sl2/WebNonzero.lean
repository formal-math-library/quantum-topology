/-
Shifted webs that are not zero.
-/
import Canon.Lemmas.FoamCategories.Sl2.WebHom

/-!
# Webs that are not zero

A shifted web is not a zero object when its identity foam does not vanish with the parameter.

* `FoamCat.Sl2.not_isZero_web`: the criterion.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x y : Option (Labels m)} {u : List (Rung m)}

/-- **A web whose identity foam survives is not zero.** -/
theorem not_isZero_web {t : ℤ} {h : wordAct Rung.act u x = y}
    (hne : (1 : Cell m) ∉ zeroIdeal x u u) : ¬ IsZero (FoamZero.web u t h) := by
  intro hz
  have e : (webHom (cellsDeg_of_eq (one_mem_cellsDeg x u) (sub_self t).symm) :
      FoamZero.web u t h ⟶ FoamZero.web u t h) =
      webHom (zero_mem (cellsDeg x u u (t - t))) := hz.eq_of_src _ _
  have h' := webHom_eq_iff.1 e
  rw [sub_zero] at h'
  exact hne h'

end FoamCat.Sl2

end

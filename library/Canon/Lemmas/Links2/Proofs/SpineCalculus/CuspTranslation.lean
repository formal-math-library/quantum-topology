import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Published2.Cusp.Parabolic

/-!
# Translations at a cusp

## Main statements

* `Published2.Links.SpineCalculus.cuspTranslation_eq`: the translation by a complex number in a
  coordinate at a cusp is the official parabolic isometry.
-/

open scoped MatrixGroups

namespace Published2.Links.SpineCalculus

/-- **Translations at a cusp.** In every coordinate the translation by a complex number is the
official parabolic isometry with the same coordinate. -/
theorem cuspTranslation_eq (g : SL(2, ℂ)) (w : ℂ) :
    _root_.SpineCalculus.InfinitesimalRigidity.cuspTranslation g w =
      Published2.Parabolic.cuspTranslation g w :=
  _root_.SpineCalculus.InfinitesimalRigidity.cuspTranslation_eq_moebius g w

end Published2.Links.SpineCalculus

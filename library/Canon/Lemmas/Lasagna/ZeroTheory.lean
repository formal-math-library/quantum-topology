/-
The zero lasagna algebra.
-/
import Canon.Lasagna.Theory

/-!
# The zero lasagna algebra

For every `N` the zero modules with zero maps form a lasagna algebra.

## Main definitions

* `Lasagna.zeroTheory R N`: this lasagna algebra.
-/

noncomputable section

namespace Lasagna

/-- All modules zero. -/
def zeroTheory (R : Type) [CommRing R] (N : ℕ) : Theory.{0} R N where
  space _ _ := ModuleCat.of R PUnit
  transport _ _ _ _ _ _ := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate _ _ := 0
  evaluate_isotopic' := by intros; simp
  evaluate_natural' := by intros; simp
  evaluate_radial' D _ p x := by
    rw [show x = 0 from @Subsingleton.elim PUnit _ x 0]
    simp
  evaluate_comp' := by intros; simp

end Lasagna

end

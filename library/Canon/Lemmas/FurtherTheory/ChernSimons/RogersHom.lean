/-
The extended Rogers dilogarithm of classes of flattenings.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers
import Canon.RingTheory.KTheory.StrongFlattening

/-!
# The dilogarithm of a flattened class

The extended Rogers dilogarithm kills the lifted five-term relations, so its signed sum over the
tetrahedra depends only on the class of the flattenings.

## Main definitions and results

* `FurtherTheory.ChernSimons.rogersHom`: the homomorphism.
* `FurtherTheory.ChernSimons.rogersHom_flatteningClass`: its value on a signed sum.
-/

noncomputable section

open FlattenedBloch FiniteTypeFoundations
open scoped Real

namespace FurtherTheory.ChernSimons

/-- The extended Rogers dilogarithm on the extended pre-Bloch group. -/
def rogersHom : FlattenedBloch.PreBlochGroup →+ ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) :=
  QuotientAddGroup.lift _
    (Finsupp.liftAddHom fun F : Flattening => zmultiplesHom _ (extendedRogers F)) <|
    fiveTermRelations_le_ker _ fun F hF => by
      simpa [Finsupp.liftAddHom_apply_single] using
        FiniteTypeFoundations.extendedRogers_fiveTerm F hF

/-- The value on a symbol. -/
theorem rogersHom_symbol (F : Flattening) :
    rogersHom (PreBlochGroup.symbol F) = extendedRogers F :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

/-- The value on the class of signed flattenings. -/
theorem rogersHom_flatteningClass {N : ℕ} (ε : Fin N → ℤ) (F : Fin N → Flattening) :
    rogersHom (flatteningClass ε F) = ∑ t, ε t • extendedRogers (F t) := by
  simp only [flatteningClass, map_sum, map_zsmul, rogersHom_symbol]

end FurtherTheory.ChernSimons

end

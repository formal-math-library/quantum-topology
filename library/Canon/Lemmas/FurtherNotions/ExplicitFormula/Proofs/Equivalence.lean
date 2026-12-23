/-
The two forms of Hitchin's explicit formula are equivalent.
-/
import Canon.Lemmas.Supplements.QuantumRep.FormulaEquivalence

/-!
# The two forms of Hitchin's formula

Hitchin's explicit formula is written with the metric, the Ricci potential and squares of vector
fields, or with the curvature form of the line bundle and Hamiltonian fields.  Where the moduli
space is smooth, or has genus and rank two and degree zero, the two formulas give the same
operators.

## Main result

* `FurtherNotions.ExplicitFormula.hasExplicitFormula_iff`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open scoped MatrixGroups

namespace FurtherNotions.ExplicitFormula

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **The two forms of Hitchin's formula** are equivalent. -/
theorem hasExplicitFormula_iff (hd : HasSmoothModuli g n d) {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} :
    Q.HasExplicitFormula k u ↔ Q.IsHitchinFormula k u :=
  Supplements.hasExplicitFormula_iff_isHitchinFormula (hd.elim And.left fun h => h.2.1.ge)

end FurtherNotions.ExplicitFormula

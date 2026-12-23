/-
The constant maps to the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.ConstantMaps

/-!
# The constant maps to the resolved conifold

The invariant of degree zero of the resolved conifold is the constant term of its free energy.

## Main results

* `GromovWitten.gwInvariant_resolvedConifold_zero`
-/

namespace GromovWitten

/-- **The constant maps to the resolved conifold** have the invariant `(-1)^g ∫ λ_(g-1)³` in genus
`g ≥ 2`, an integral over the space of stable curves. -/
theorem gwInvariant_resolvedConifold_zero {g : ℕ} (hg : 2 ≤ g) :
    resolvedConifold.gwInvariant g 0 = algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ))
      ((-1) ^ g * hodgeIntegral g 0 (MvPolynomial.X (g - 1) ^ 3)) := by
  have h : (resolvedConifold.numTriangles : ℚ) / 2 = 1 := by
    rw [show resolvedConifold.numTriangles = 2 from rfl]
    norm_num
  rw [StatementNotions.GromovWitten.gwInvariant_zero_eq _ (hasHodgeNumbers g) hg, h, mul_one]

end GromovWitten

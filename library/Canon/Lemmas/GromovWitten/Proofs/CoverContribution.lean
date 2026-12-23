/-
The contribution of the multiple covers of a rational curve.
-/
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant

/-!
# The contribution of the multiple covers of a rational curve

Let `C(g, d)` be the integral of the Euler class of `R¹π_* f^* (O(-1) ⊕ O(-1))` over the virtual
class of the stable maps `f` of genus `g` and degree `d` to the line.  Faber and Pandharipande give
its value in every genus and degree.  The integral over the stable maps that a torus fixes, by which
`N_{g,d}` is defined, has the same values, so `N_{g,d} = C(g, d)` for all `g` and all `d ≥ 1`.

## Main results

* `StatementNotions.GromovWitten.conifoldInvariant_eq_one_div`: `N_{0,d} = C(0, d)`.
* `StatementNotions.GromovWitten.conifoldInvariant_eq_bernoulli`: `N_{g,d} = C(g, d)` for `g ≥ 1`.
* `StatementNotions.GromovWitten.gwInvariant_eq_conifoldInvariant`: the equivariant invariants.
* `StatementNotions.GromovWitten.virtualIntegral_eq_one_div`, `virtualIntegral_eq_bernoulli`: the same
  for every torus that fixes the volume form of the threefold.
-/

open GromovWitten
open scoped Nat

namespace StatementNotions.GromovWitten

/-- **The formula of Aspinwall and Morrison**: `1 / d³` is the integral `C(0, d)` of the Euler class
of the obstruction bundle over the virtual class of the stable maps of genus zero. -/
theorem conifoldInvariant_eq_one_div {d : ℕ} (hd : 0 < d) :
    conifoldInvariant 0 d = 1 / (d : ℚ) ^ 3 := by
  rw [conifoldInvariant_eq (hasHodgeNumbers 0) hd, GopakumarVafa.conifoldNumber_zero]

/-- **The formula of Faber and Pandharipande** for the integral `C(g, d)` of the Euler class of the
obstruction bundle over the virtual class, in every genus `g ≥ 1`. -/
theorem conifoldInvariant_eq_bernoulli {g d : ℕ} (hg : 0 < g) (hd : 0 < d) :
    conifoldInvariant g d =
      |bernoulli (2 * g)| * (d : ℚ) ^ (2 * (g : ℤ) - 3) / (2 * g * (2 * g - 2)!) := by
  rw [conifoldInvariant_eq (hasHodgeNumbers g) hd, GopakumarVafa.conifoldNumber_of_pos hg.ne']

/-- The equivariant invariant of the threefold is the constant `N_{g,d}`, the integral `C(g, d)`
over the virtual class. -/
theorem gwInvariant_eq_conifoldInvariant (g : ℕ) {d : ℕ} (hd : 0 < d) :
    resolvedConifold.gwInvariant g (conifoldClass d) = conifoldInvariant g d :=
  (ratCast_conifoldInvariant (hasHodgeNumbers g) hd).symm

/-- Every torus that fixes the volume form gives the integral `C(0, d)` over the virtual class. -/
theorem virtualIntegral_eq_one_div {d : ℕ} (hd : 0 < d) {t a b : ℂ} (h : t + a + b = 0) :
    virtualIntegral t 0 d a b = 1 / (d : ℂ) ^ 3 := by
  rw [virtualIntegral_eq_conifoldInvariant (hasHodgeNumbers 0) hd h,
    conifoldInvariant_eq_one_div hd]
  push_cast
  rfl

/-- Every torus that fixes the volume form gives the integral `C(g, d)` over the virtual class. -/
theorem virtualIntegral_eq_bernoulli {g d : ℕ} (hg : 0 < g) (hd : 0 < d) {t a b : ℂ}
    (h : t + a + b = 0) : virtualIntegral t g d a b =
      |bernoulli (2 * g)| * (d : ℂ) ^ (2 * (g : ℤ) - 3) / (2 * g * (2 * g - 2)!) := by
  rw [virtualIntegral_eq_conifoldInvariant (hasHodgeNumbers g) hd h,
    conifoldInvariant_eq_bernoulli hg hd]
  push_cast
  rfl

end StatementNotions.GromovWitten

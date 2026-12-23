/-
The invariants of the resolved conifold in all genera and degrees.
-/
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ToricInvariant
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldInvariant

/-!
# The invariants of the resolved conifold in all genera and degrees

The number `N_{g,d}` is defined by virtual localisation for one torus.  Faber and Pandharipande take
the integral over the virtual class of the stable maps to the line and compute it: the number has
their values, in all genera and degrees.  Fang and Zong define the invariants of the threefold as
integrals over the stable maps that a circle fixes: the number is theirs, for every circle.

## Main results

* `StatementNotions.GromovWitten.conifoldInvariant_eq_ite`: the values of Faber and Pandharipande.
* `StatementNotions.GromovWitten.fixedPointInvariant_eq_conifoldInvariant`: the invariants of Fang and
  Zong.
-/

open GromovWitten FurtherNotions.TorusKnotBrane

namespace StatementNotions.GromovWitten

/-- **The values that Faber and Pandharipande state** for the integral over the virtual class are
the numbers `N_{g,d}`: `1 / d³` in genus zero, and `|B_{2g}| d^(2g-3) / (2g (2g-2)!)` in genus
`g ≥ 1`, which is `1 / (12 d)` in genus one. -/
theorem conifoldInvariant_eq_ite (g : ℕ) {d : ℕ} (hd : 0 < d) :
    conifoldInvariant g d = if g = 0 then 1 / (d : ℚ) ^ 3
      else |bernoulli (2 * g)| * (d : ℚ) ^ (2 * (g : ℤ) - 3) / (2 * g * (2 * g - 2).factorial) := by
  rw [conifoldInvariant_eq (hasHodgeNumbers g) hd]
  split_ifs with h
  · rw [h, GopakumarVafa.conifoldNumber_zero]
  · exact GopakumarVafa.conifoldNumber_of_pos h d

/-- **The invariant of the threefold for every circle** of Fang and Zong, the integral over the
stable maps that the circle fixes, is the number `N_{g,d}`. -/
theorem fixedPointInvariant_eq_conifoldInvariant {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {v : ℂ}
    (hv : v ≠ 0) (g : ℕ) {d : ℕ} (hd : 0 < d) :
    TorusKnotBrane.fixedPointInvariant P Q g d v [] = conifoldInvariant g d := by
  have h1 := hasValue_descendantInvariant hP hQ hv g d (γ := []) (δ := fun _ _ => 1)
    fun i => i.elim0
  have h2 := ratCast_conifoldInvariant (hasHodgeNumbers g) hd
  refine h1.unique ((congrArg (HasValue _ · _) ?_).mp (.rational (conifoldInvariant g d)))
  exact h2.trans (congrArg (resolvedConifold.descendantInvariant g _ · _) (Subsingleton.elim _ _))

end StatementNotions.GromovWitten

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.MiddleValues
import Canon.Lemmas.FurtherTheory.Cluster.TorusPoint

/-!
# The summand of an exchange relation with principal coefficients

For the seed with one exchangeable index, one frozen index and `ε 0 1 = 1` the product of the theta
functions of `(-1, 0; s)` and `(1, 0; t)` has at the exponents `(0, 1; n)` one structure constant
that is not zero, for `n = s + t + (1, 0)`.

## Main statements

* `Cluster.frozenPair_eq_single`: the structure constants over `(0, 1)`.
-/

noncomputable section

namespace Cluster

open ScatteringDiagram

variable {𝔇 : ScatteringDiagram (principalCoefficientMatrix frozenPairDataMatrix fun _ => 1) ℚ}

/-- The structure constants over `(0, 1)` of the exchange relation: a single `1`. -/
theorem frozenPair_eq_single (h : 𝔇.IsClusterDiagram frozenPairMultipliers) (s t : Fin 2 → ℤ)
    {β : (Fin 2 → ℤ) →₀ ℚ}
    (hβ : ∀ n, 𝔇.HasStructureConstant frozenPairMultipliers
      (dualBasisPoint frozenPairMultipliers (Sum.elim ![-1, 0] s))
      (dualBasisPoint frozenPairMultipliers (Sum.elim ![1, 0] t))
      (dualBasisPoint frozenPairMultipliers (Sum.elim ![0, 1] n)) (β n)) :
    β = Finsupp.single (s + t + ![1, 0]) 1 := by
  classical
  refine Finsupp.ext fun n => ?_
  have hn := hβ n
  simp only [dualBasisPoint_frozenPair] at hn
  rw [Finsupp.single_apply]
  split_ifs with e
  · subst e
    exact hn.unique (by simpa using h.frozenPair_exchange frozenPairForm_block s t 1)
  · refine hn.unique (h.frozenPair_exchange_zero frozenPairForm_block s t fun j e' => e ?_)
    obtain ⟨e1, e2⟩ := Sum.elim_eq_iff.1 e'
    have e3 := congrFun e1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e3
    rw [e2, ← e3]

/-- The point `(2, 3)` of the torus of these data. -/
def twoThree : Representation ℚ (Multiplicative (Fin 2 → ℤ)) ℚ :=
  FurtherTheory.torusPoint ![Units.mk0 2 two_ne_zero, Units.mk0 3 three_ne_zero]

/-- The characters at the point `(2, 3)`. -/
theorem twoThree_apply (n : Fin 2 → ℤ) (b : ℚ) :
    twoThree (.ofAdd n) b = 2 ^ n 0 * 3 ^ n 1 * b := by
  simp [twoThree, FurtherTheory.torusPoint_apply]

end Cluster

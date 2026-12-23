/-
The fourteen-dimensional fundamental module of `U_q(g_2)` is a simple highest weight module.
-/
import Canon.Lemmas.ComplementaryLemmas.QuantumFundamental.Uniqueness
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The long fundamental module of `U_q(g_2)` as a highest weight module

The module `V₂` is given by matrices.  It has a highest weight vector whose weight is the
fundamental weight of the long root, so it is the simple module of this highest weight.

## Main results

* `FurtherNotions.G2Fundamental.exists_highestWeight`: the highest weight vector.
* `FurtherNotions.G2Fundamental.nonempty_linearEquiv_simpleModule`: the simple module.
-/

namespace FurtherNotions.G2Fundamental

open Matrix QuantumGroup

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The highest weight of `V₂` is the fundamental weight of the long root: a non-zero vector is
killed by both raising operators, and `K i` multiplies it by `1` for the short root and by `q ^ 3`
for the long one. -/
theorem exists_highestWeight : ∃ v : (V₂ q).V, v ≠ 0 ∧ ∀ i, (V₂ q).ρ (Uq.E K q _ i) v = 0 ∧
    (V₂ q).ρ (Uq.K K q _ (Finsupp.single i 1)) v = (![1, (q : K) ^ 3] i : K) • v := by
  refine ⟨(Pi.single 0 1 : Fin 14 → K), ?_, fun i => ⟨?_, ?_⟩⟩
  · exact fun h => one_ne_zero (α := K)
      ((Pi.single_eq_same (M := fun _ : Fin 14 => K) 0 1).symm.trans (congrFun h (0 : Fin 14)))
  · rw [E_apply]
    show _ = (0 : Fin 14 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [e]
  · rw [K_apply]
    show _ = (_ : K) • (Pi.single 0 1 : Fin 14 → K)
    funext a
    fin_cases i <;> fin_cases a <;> simp [weightTorus, weight, CartanDatum.typeG2]

/-- `V₂` is the simple module whose highest weight is the fundamental weight of the long root,
whatever the matrices by which it is given. -/
theorem nonempty_linearEquiv_simpleModule :
    Nonempty (RepModule (V₂ q).ρ ≃ₗ[Uq K q (RootDatum.rootLattice CartanDatum.typeG2)]
      SimpleModule q (RootDatum.rootLattice CartanDatum.typeG2)
        (CartanDatum.typeG2.weight ![0, 1])) := by
  obtain ⟨v, hv, h⟩ := exists_highestWeight q
  refine ComplementaryLemmas.QuantumFundamental.nonempty_equiv_simpleModule hq.out
    CartanDatum.typeG2_isFiniteType_and_isIndecomposable.1 (V₂ q) (eq_top_of_invariant q) ![0, 1] hv
    (fun i => (h i).1) fun i => (h i).2.trans ?_
  fin_cases i <;> simp [CartanDatum.typeG2]

end

end FurtherNotions.G2Fundamental

/-
The classes of the vertices of a graph satisfy the quantum Serre relations in `K₀(R)`.
-/
import Canon.KLR.GraphCartanDatum
import Canon.QuantumGroup.Basic
import Canon.Lemmas.KLR.DividedPowerFactorial
import Canon.Lemmas.KLR.K0.DivClass

/-!
# The quantum Serre relations in the Grothendieck ring of the algebras `R(ν)` of a graph

For a graph `G` the Cartan datum has `i · j = -1` for an edge and `i · j = 0` for two distinct
vertices that are not joined, so the quantum Serre relations between the generators `θ_i` of
Lusztig's algebra `f` are `θ_i θ_j = θ_j θ_i` and
`θ_i² θ_j - (q + q⁻¹) θ_i θ_j θ_i + θ_j θ_i² = 0`. The classes `[P_i]` of the vertices in
`K₀(R) = ⨁_ν K₀(R(ν))` satisfy the same relations, which is what the homomorphism `γ` from the
integral form of `f` to `K₀(R)` needs in order to exist.

## Main results

* `QuantumGroup.qSerre_one_eq`, `QuantumGroup.qSerre_two_eq`: the quantum Serre elements of
  exponents `1` and `2`.
* `KLRAlgebra.K0.qSerre_divClass_graph`: the quantum Serre relations of the classes `[P_i]`.
-/

universe u v

open scoped DirectSum

namespace QuantumGroup

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k A] (v : kˣ)

/-- The quantum Serre element of exponent `1` is the commutator `x y - y x`. -/
theorem qSerre_one_eq (x y : A) : qSerre k v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

/-- The quantum Serre element of exponent `2` is `x² y - (v + v⁻¹) x y x + y x²`. -/
theorem qSerre_two_eq (x y : A) :
    qSerre k v 2 x y = x ^ 2 * y - ((v : k) + ((v⁻¹ : kˣ) : k)) • (x * y * x) + y * x ^ 2 := by
  have h1 : qBinomial v 2 1 = (v : k) + ((v⁻¹ : kˣ) : k) := by
    simp [qBinomial, add_comm]
  have h2 : qBinomial v 2 2 = 1 := by
    simp [qBinomial]
  rw [qSerre, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h1, h2,
    sub_eq_add_neg, ← neg_smul]
  simp [qBinomial]

end QuantumGroup

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} (G : SimpleGraph I)

/-- The Serre exponent of two distinct vertices of a graph that are not joined is `1`. -/
theorem serreExp_graphCartanDatum_of_not_adj {i j : I} (hij : i ≠ j) (hadj : ¬ G.Adj i j) :
    (graphCartanDatum G).serreExp i j = 1 := by
  change (1 - graphForm G i j).toNat = 1
  rw [graphForm, if_neg hij, if_neg hadj]
  rfl

/-- The Serre exponent of two vertices of a graph joined by an edge is `2`. -/
theorem serreExp_graphCartanDatum_of_adj {i j : I} (hadj : G.Adj i j) :
    (graphCartanDatum G).serreExp i j = 2 := by
  change (1 - graphForm G i j).toNat = 2
  rw [graphForm, if_neg hadj.ne, if_pos hadj]
  rfl

variable [DecidableEq I] (k : Type v) [Field k]

/-- The classes `[P_i]` of the vertices of a graph satisfy the quantum Serre relations of the
graph in `K₀(R)`: `[P_i] [P_j] = [P_j] [P_i]` for two distinct vertices that are not joined, and
`[P_i]² [P_j] - (q + q⁻¹) [P_i] [P_j] [P_i] + [P_j] [P_i]² = 0` for an edge, because
`[P_i]² = (q + q⁻¹) [P_{i^(2)}]` and `[P_{iji}] = [P_{i^(2)j}] + [P_{ji^(2)}]`. -/
theorem K0.qSerre_divClass_graph {i j : I} (hij : i ≠ j) :
    qSerre (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T 1).unit
      ((graphCartanDatum G).serreExp i j)
      (K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, 1)])
      (K0.divClass (graphForm G) (graphDatum (k := k) G) [(j, 1)]) = 0 := by
  by_cases hadj : G.Adj i j
  · rw [serreExp_graphCartanDatum_of_adj G hadj, qSerre_two_eq, ← qFactorial_two,
      ← K0.qFactorial_smul_divClass_graph G k i 2,
      K0.divClass_single_mul_single_mul_single_graph G hadj, smul_mul_assoc, mul_smul_comm,
      smul_add]
    abel
  · rw [serreExp_graphCartanDatum_of_not_adj G hij hadj, qSerre_one_eq,
      K0.divClass_single_mul_comm_graph G hij hadj, sub_self]

end KLRAlgebra

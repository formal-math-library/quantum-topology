import Canon.Lemmas.LMOV.Families

/-!
# The generating series of the invariants of a link

Every series in the power sums of `k` families of variables is the generating series
`∑_A W_A s_A(x)` of a family of invariants, since the products of Schur functions are a basis.
-/

namespace Published2.LinkFreeEnergy

open Homfly LMOV

variable {k : ℕ}

/-- Every series in the power sums is the generating series of a family of invariants. -/
theorem exists_partitionFunction_eq (Z : MvPowerSeries (Fin k × ℕ) AQField) :
    ∃ W : (Fin k → YoungDiagram) → AQField, partitionFunction W = Z := by
  let W (A : Fin k → YoungDiagram) : AQField := ∑ n ∈ monomialsOfSize (fun i => (A i).card),
    algebraMap ℚ AQField (tupleExpansion n A) * Z n
  refine ⟨W, funext fun m => ?_⟩
  have h (A) (hA : A ∈ tuplesOfSize (familyDegree m)) :
      W A * algebraMap ℚ AQField (tupleCoeff A m) = ∑ n ∈ monomialsOfSize (familyDegree m),
        algebraMap ℚ AQField (tupleExpansion n A * tupleCoeff A m) * Z n := by
    simp only [W]
    rw [funext (mem_tuplesOfSize.1 hA), Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by rw [map_mul]; ring
  rw [partitionFunction_apply, Finset.sum_congr rfl h, Finset.sum_comm,
    Finset.sum_eq_single_of_mem m (mem_monomialsOfSize.2 rfl)]
  · rw [← Finset.sum_mul, ← map_sum, sum_expansion_mul_schurCoeff, if_pos rfl, map_one, one_mul]
  · intro n hn hnm
    rw [← Finset.sum_mul, ← map_sum, ← mem_monomialsOfSize.1 hn, sum_expansion_mul_schurCoeff,
      if_neg hnm, map_zero, zero_mul]

end Published2.LinkFreeEnergy

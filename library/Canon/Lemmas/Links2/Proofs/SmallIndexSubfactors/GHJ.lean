import Canon.Lemmas.Checks.PrincipalGraph.GoodmanHarpeJonesIndex
import Canon.Lemmas.Links2.PrincipalGraph.PerronVectorValues
import Canon.Lemmas.Links2.Proofs.ExtendedHaagerup.Graphs
import Canon.Lemmas.SmallIndexSubfactors.GHJ.Weights

/-!
# The graphs of the connection of Goodman, de la Harpe and Jones

The connection from `A₁₁` to `E₆` has a dimension whose square is the index `3 + √3`. It is the norm
of the principal graph `3311` of the subfactor that the connection gives. The weights on the two
graphs are their Perron–Frobenius vectors, on `E₆` multiplied by the dimension.

## Main statements

* `Published2.Links.SmallIndexSubfactors.graphNorm_ghj3311`: the dimension.
* `Published2.Links.SmallIndexSubfactors.μ_eq_perronVector`: the weight of a string graph is a
  multiple of the Perron–Frobenius vector.
* `Published2.Links.SmallIndexSubfactors.source_eq`,
  `Published2.Links.SmallIndexSubfactors.target_eq`: the two graphs and their weights.
* `Published2.Links.SmallIndexSubfactors.weight_source`,
  `Published2.Links.SmallIndexSubfactors.weight_target`: the weights before scaling.
-/

namespace Published2.Links.SmallIndexSubfactors

open Published2.PointedGraph ExtendedHaagerup _root_.SmallIndexSubfactors.GHJ

/-- The norm of the principal graph `3311` is the dimension of the connection. -/
theorem graphNorm_ghj3311 :
    PointedGraph.ghj3311.graphNorm = ENNReal.ofReal dimension := by
  have h : (0 : ℝ) ≤ 3 + √3 := by positivity
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [dimension]
  rw [Checks.Ghj3311.graphNorm_sq, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt]
  all_goals simp [value_apply, h]

/-- The weight of a string graph is the Perron–Frobenius vector of its pointed graph, times the
weight of the base vertex. -/
theorem μ_eq_perronVector (K : Subfactor.StringGraph) (b : K.V)
    (hK : (pointedGraph K b).IsConnected) : K.μ = K.μ b • perronVector (pointedGraph K b) hK := by
  rw [perronVector_eq (δ := K.β) hK (d := (K.μ b)⁻¹ • K.μ)
    (fun v => mul_pos (inv_pos.2 (K.μ_pos b)) (K.μ_pos v)) (inv_mul_cancel₀ (K.μ_pos b).ne')
    fun v => ?_, smul_inv_smul₀ (K.μ_pos b).ne']
  simp only [pointedGraph_adj, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← K.sum_μ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp

/-- The first graph of the connection, with its first vertex as base, is the path `A₁₁`, and its
weight is the Perron–Frobenius vector. -/
theorem source_eq :
    pointedGraph source (0 : Fin 11) = PointedGraph.dynkinTypeA 11 ∧
      source.μ = perronVector (PointedGraph.dynkinTypeA 11) (isConnected_dynkinTypeA 11) := by
  have h : pointedGraph source (0 : Fin 11) = PointedGraph.dynkinTypeA 11 := by
    refine pointedGraph_ext (V := Fin 11) (fun v w => ?_) rfl
    rw [pointedGraph_adj]
    revert v w
    decide +kernel
  refine ⟨h, ?_⟩
  have h0 : source.μ (0 : Fin 11) = 1 := by
    simp [weight, sourceStart, sourceWeight, value_apply]
  have h1 := μ_eq_perronVector source (0 : Fin 11) (h ▸ isConnected_dynkinTypeA 11)
  rw [h0, one_smul] at h1
  rw [h1]
  congr!

/-- The second graph of the connection, with its first vertex as base, is the diagram `E₆`, and its
weight is the Perron–Frobenius vector multiplied by the dimension of the connection. -/
theorem target_eq :
    pointedGraph target (0 : Fin 6) = PointedGraph.dynkinTypeE 6 ∧
      target.μ =
        dimension • perronVector (PointedGraph.dynkinTypeE 6) isConnected_dynkinTypeE_six := by
  have h : pointedGraph target (0 : Fin 6) = PointedGraph.dynkinTypeE 6 := by
    refine pointedGraph_ext (V := Fin 6) (fun v w => ?_) rfl
    rw [pointedGraph_adj]
    revert v w
    decide +kernel
  refine ⟨h, ?_⟩
  have h0 : target.μ (0 : Fin 6) = dimension := by
    simp [weight, targetStart, targetWeight, value_apply]
  have h1 := μ_eq_perronVector target (0 : Fin 6) (h ▸ isConnected_dynkinTypeE_six)
  rw [h0] at h1
  rw [h1]
  congr!

/-- The pairs `sourceWeight` give the Perron–Frobenius vector of the path `A₁₁`. -/
theorem weight_source :
    weight sourceWeight sourceStart =
      perronVector (PointedGraph.dynkinTypeA 11) (isConnected_dynkinTypeA 11) :=
  source_eq.2

/-- The pairs `targetWeight` give the Perron–Frobenius vector of the diagram `E₆`. -/
theorem weight_target :
    weight targetWeight targetStart =
      perronVector (PointedGraph.dynkinTypeE 6) isConnected_dynkinTypeE_six :=
  smul_right_injective _ dimension_pos.ne' target_eq.2

end Published2.Links.SmallIndexSubfactors

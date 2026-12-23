import Canon.Lemmas.LambdaLattice.TorusLine
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.Matrix.PathKernel

/-!
# The torus λ-lattice has infinite depth and is amenable

The projection onto the alternating configuration `1 0 1 0 ⋯` of the sites `0, …, k - 1` gives
a vertex of the principal graph of the torus lattice at every depth `k`, and consecutive ones
are joined by an edge. So the principal graph is infinite and contains a half-line, of norm `2`;
the norm of a principal graph is at most the modulus, which is `2`.

## Main results

* `LambdaLattice.torusLattice_not_hasFiniteDepth`: the torus lattice has infinite depth.
* `LambdaLattice.torusLattice_isAmenable`: the torus lattice is amenable.
-/

open TensorTower
open scoped ENNReal

namespace LambdaLattice

/-- The torus λ-lattice does not have finite depth. -/
theorem torusLattice_not_hasFiniteDepth : ¬ torusLattice.HasFiniteDepth := by
  intro h
  have h1 : Finite torusLattice.PrincipalVertex := h
  have hinj : Function.Injective fun k : ℕ => torusVertex true k :=
    fun k l hkl => (torusVertex_eq hkl).1
  have h2 : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- The norm of the principal graph of the torus λ-lattice is `2`. -/
theorem torusLattice_graphNorm : torusLattice.principalGraph.graphNorm = 2 := by
  refine le_antisymm ?_ ?_
  · have h := torusLattice.graphNorm_principalGraph_le
    rwa [torusLattice_modulus, ENNReal.ofReal_ofNat] at h
  · set A : ℕ → ℕ → ℝ := fun w v => if w + 1 = v ∨ v + 1 = w then 1 else 0 with hA
    set N : ℝ≥0∞ := ⨆ x : {x : ℕ →₀ ℝ // ∑ v ∈ x.support, x v ^ 2 ≤ 1},
      (∑' w, ENNReal.ofReal ((∑ v ∈ x.1.support, A w v * x.1 v) ^ 2)) ^ (1 / 2 : ℝ) with hN
    have h2 : N = 2 := PathKernel.halfLine_eq_two A (fun _ _ => rfl) N hN
    rw [← h2]
    refine FinsuppOpNorm.le_of_embedding A N hN
      (fun w v => ((torusLattice.principalGraph.adj w v : ℕ) : ℝ)) _ rfl
      ⟨fun k => torusVertex true k, fun k l hkl => (torusVertex_eq hkl).1⟩
      (fun i j => by simp only [hA]; split_ifs <;> norm_num) (fun i j => ?_)
    show A i j ≤
      ((torusLattice.principalGraph.adj (torusVertex true i) (torusVertex true j) : ℕ) : ℝ)
    simp only [hA]
    split_ifs with h
    · rcases h with h | h
      · subst h
        rw [principalGraph_adj_torusVertex, if_pos (Or.inl rfl), Nat.cast_one]
      · subst h
        rw [torusLattice.principalGraph.adj_comm, principalGraph_adj_torusVertex,
          if_pos (Or.inl rfl), Nat.cast_one]
    · exact Nat.cast_nonneg _

/-- The torus λ-lattice, of index `4`, is amenable: its principal graph has norm `2`. -/
theorem torusLattice_isAmenable : torusLattice.IsAmenable := by
  show torusLattice.principalGraph.graphNorm ^ 2 = ENNReal.ofReal (torusLattice.modulus ^ 2)
  rw [torusLattice_graphNorm, torusLattice_modulus, ← ENNReal.ofReal_ofNat 2,
    ENNReal.ofReal_pow (by norm_num)]

end LambdaLattice

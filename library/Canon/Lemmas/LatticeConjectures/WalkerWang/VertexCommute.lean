import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork

/-!
# The vertex projections of the Walker–Wang model

The vertex projections are diagonal in the configurations, so they are orthogonal projections
that commute with each other. A string operator keeps admissibility at every vertex, so they also
commute with the plaquette operators. None of this needs a cellulation or a nondegenerate
braiding.

## Main results

* `LatticeConjectures.PlaquetteCurves.commute_vertexProj_plaquetteOp`: `A_v` and `B_p` commute.
* `LatticeConjectures.PlaquetteCurves.vertexProj_projections`: the facts on the vertex
  projections in the statements on the Walker–Wang model.
-/

namespace LatticeConjectures.PlaquetteCurves

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (T : FusionTheory M)
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The vertex projections commute with the plaquette operators, on all configurations. -/
theorem commute_vertexProj_plaquetteOp (v : V) (p : P) :
    Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p) := by
  rw [Commute, SemiconjBy]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  simp only [plaquetteOp, map_mul, map_smul, map_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  rw [← map_mul, ← map_mul, (commute_vertexProj_loopOp L.trivalent v p s).eq]

/-- The vertex projections are orthogonal projections that commute with each other and with the
plaquette operators. -/
theorem vertexProj_projections :
    (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
      (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
      ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p) := by
  refine ⟨fun v => ⟨?_, ?_⟩,
    fun v w => (Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ)),
    L.commute_vertexProj_plaquetteOp T B b⟩
  · simp [IsIdempotentElem, vertexProj, ← map_mul, Matrix.diagonal_mul_diagonal]
  · rw [isSelfAdjoint_iff, vertexProj, ← map_star]
    refine congrArg _ ((Matrix.diagonal_conjTranspose _).trans ?_)
    simp [Pi.star_def, apply_ite]

end LatticeConjectures.PlaquetteCurves

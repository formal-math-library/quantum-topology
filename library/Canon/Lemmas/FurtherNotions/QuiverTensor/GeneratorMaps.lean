/-
The generators of a quiver algebra as morphisms of Rep_q.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixMorphism
import Canon.Lemmas.FurtherNotions.QuiverTensor.QuiverAction
import Canon.Lemmas.FurtherNotions.QuiverTensor.TwoFactors
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexBasis

/-!
# The generators of `D_q(Mat(Q, d))` as morphisms of `Rep_q`

The matrix of an arrow from `r` to `c` is a morphism from the vector representation at `r` to the
product of the algebra and the vector representation at `c`.

* `FurtherNotions.QuiverTensor.exists_hasGenerators`: this statement.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius
open SourceTargetQuiver FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra QuantumQuiver

variable {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₀] [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **The generators are morphisms** into every algebra of `Rep_q` on which the quantum group acts
as on `D_q(Mat(Q, d))`. -/
theorem exists_hasGenerators {X : LocallyFiniteLusztigRep (vertexDatum d) ℂ q} [MonObj X]
    (e : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] Carrier X)
    (he : ∀ u a, e ((quiverAction q Q d).act u a) = (moduleAlgebraOfMonObj X).act u (e a))
    (hw : ∀ x i j, e (QuantumQuiverAlgebra.gen q Q d x i j) ∈
      X.obj.weight (Pi.single (slot d _ i) 1 - Pi.single (slot d _ j) 1)) :
    ∃ T : ∀ x, vertexVec d q (Q.doubledSource x) ⟶ X ⊗ vertexVec d q (Q.doubledTarget x),
      HasGenerators (vecBasis d q) e T := by
  refine Classical.skolem.1 fun x => exists_hasEntryMatrix (rho_vecBasis d q _)
    (rho_vecBasis d q _) ((isExchangeFamily_rowRep d q (Carrier X)).inv_mul _) ?_
    (vecBasis_mem_weight d q _) (vecBasis_mem_weight d q _) (hw x)
  refine Matrix.ext fun i j => WithConv.ext (LinearMap.ext fun u => ?_)
  have h := coeff_conj_apply (rowRep d q _) (colRep d q _)
    ((QuantumQuiverAlgebra.gen q Q d x).map e) i j u
  rw [h, Matrix.map_apply, actionHom_apply, Matrix.map_apply, ← he, quiverAction_gen, map_sum]
  simp only [map_smul, Matrix.map_apply]

end FurtherNotions.QuiverTensor

end

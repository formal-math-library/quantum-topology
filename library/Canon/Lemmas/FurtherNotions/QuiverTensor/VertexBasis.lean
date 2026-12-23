/-
The standard bases of the vector representations of a product of general linear groups.
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixCoordinates
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexBraiding
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexCoefficients

/-!
# The standard bases of the vector representations of `∏ GL_(d v)`

* `FurtherNotions.QuiverTensor.vecBasis d q v`: the standard basis.
* `FurtherNotions.QuiverTensor.rho_vecBasis`: the quantum group acts on it by its matrices.
* `FurtherNotions.QuiverTensor.isVertexBraiding_vecBasis`: the braiding in these bases is that of the
  quiver algebras.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra

variable {V : Type*} [DecidableEq V] [Fintype V] (d : V → ℕ) (q : ℂˣ) (v : V)

/-- The standard basis of a vector representation. -/
def vecBasis : Module.Basis (Fin (d v)) ℂ (vertexVec d q v).obj.V :=
  (Pi.basisFun ℂ (Fin (d v)) : Module.Basis (Fin (d v)) ℂ (Fin (d v) → ℂ))

theorem vecBasis_apply (a : Fin (d v)) : vecBasis d q v a = vertexBasis q a :=
  Pi.basisFun_apply ℂ (Fin (d v)) a

/-- The weight of a vector of the standard basis. -/
theorem vecBasis_mem_weight (a : Fin (d v)) :
    vecBasis d q v a ∈ (vertexVec d q v).obj.weight (Pi.single (slot d v a) 1) :=
  (vecBasis_apply d q v a).symm ▸ vertexBasis_mem_weight q a

/-- The quantum group acts on the standard basis by the matrices of the representation. -/
theorem rho_vecBasis (u : ProductUq d q) (i : Fin (d v)) :
    (vertexVec d q v).obj.ρ u (vecBasis d q v i) = ∑ a, rowRep d q v u a i • vecBasis d q v a := by
  have h : (rowRep d q v u).mulVec (Pi.single i 1) =
      ∑ a, rowRep d q v u a i • (Pi.single a 1 : Fin (d v) → ℂ) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [vecBasis_apply]
  exact h

/-- **The braiding of the vector representations** in the standard bases. -/
theorem isVertexBraiding_vecBasis :
    letI := braided (vertexData d q)
    IsVertexBraiding (vecBasis d q) := fun v w i => by
  simp only [tmulFamily, vecBasis_apply]
  exact braiding_vertexVec q i.1 i.2

end FurtherNotions.QuiverTensor

end

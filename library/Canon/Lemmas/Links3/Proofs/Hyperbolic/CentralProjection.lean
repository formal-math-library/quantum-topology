import Canon.Lemmas.Hyperbolic.SiteCells.Horoballs
import Canon.Lemmas.Links3.Proofs.Hyperbolic.RayPoint

/-!
# The point of the hyperboloid on a ray

In the proofs about systems of sites the future vectors of Minkowski space are positive definite
Hermitian matrices.  The point of the hyperboloid on the ray of such a matrix is the official
central projection of its vector.
-/

noncomputable section

open Hyperbolic.SiteCells

namespace Published3.Links.RayPoint

/-- **The point of the hyperboloid on a ray.**  A positive definite matrix divided by the root of
its determinant has as its vector the central projection of the vector of the matrix. -/
theorem centralProjection_vector {ι G : Type*} [Group G] [MulAction G ι] {S : Sites ι}
    (ρ : S.Action G) {x : Space} (hx : x ∈ future) :
    (Hyperbolic.centralProjection ⟨vector x, vector_mem_futureCone.2 hx⟩ : Fin 4 → ℝ) =
      vector (ρ.normalise x hx).vec := by
  rw [Sites.Action.vec_normalise, map_smul]
  change (√(-Hyperboloid.lorentzForm 3 (vector x)))⁻¹ • vector x = _
  rw [lorentzForm_vector, neg_neg]

end Published3.Links.RayPoint

end

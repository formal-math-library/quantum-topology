import Canon.Lemmas.Manifold.Pontryagin.PlaneTensor
import Canon.Published2.TangentProjector

/-!
# The projector onto the tangent space of the projective plane

At an idempotent `p` of the complex `3 × 3` matrices the proofs use the operator `X ↦ (1 - p) X p`
on arrays of complex numbers. It is the official projector onto the tangent space of a
Grassmannian.

## Main result

* `Published2.Links.Manifold.tangentProjector_of_symm`
-/

namespace Published2.Links.Manifold

/-- **The projectors onto the tangent space agree** for all complex `3 × 3` matrices `p`, with
matrices read as arrays. -/
theorem tangentProjector_of_symm (p X : Matrix (Fin 3) (Fin 3) ℂ) :
    _root_.Manifold.PlaneProjection.tangentProjector p (Matrix.of.symm X) =
      Matrix.of.symm (Published2.Grassmannian.tangentProjector ℝ p X) :=
  rfl

end Published2.Links.Manifold

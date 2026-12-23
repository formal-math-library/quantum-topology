/-
Two definitions of the presenting map of tensors.
-/
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.TangleTensor
import Canon.Lemmas.PlanarAlgebra.TensorOperations

/-!
# The presenting map of tensors

The tensors of the labelled planar tangles on `k` strings form a homomorphism of monoids, and its
linear extension is a homomorphism of algebras on the formal combinations of tangles. The two ways
in which the library writes these homomorphisms agree.

## Main results

* `Published.Links.TensorHom.evalHom_apply`, `Published.Links.TensorHom.lift_evalHom`: the
  homomorphism of monoids.
* `Published.Links.TensorHom.toFun_eq`: the homomorphism of algebras.
-/

universe u v w

namespace Published.Links.TensorHom

open PlanarAlgebraB Published.PlanarAlgebra

variable {L : ℕ → Type u} {K : Type v} {I : Type w} [CommRing K] [Fintype I] [DecidableEq I]
  (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The homomorphism of monoids `PlanarAlgebraB.Tensor.evalHom` sends a tangle, of either shading,
to its tensor `Published.PlanarAlgebra.tangleTensor`. -/
theorem evalHom_apply {s : Bool} {k : ℕ} (T : TangleB L s k k) :
    Tensor.evalHom τ s k T = tangleTensor τ T :=
  TangleTensor.eval_eq τ T

/-- Under the correspondence between homomorphisms of monoids on the tangles and homomorphisms of
algebras on their formal combinations, `PlanarAlgebraB.Tensor.evalHom` for the tangles that are
unshaded on the left belongs to `Published.PlanarAlgebra.tensorHom`. For the other shading see
`evalHom_apply`. -/
theorem lift_evalHom (k : ℕ) :
    MonoidAlgebra.lift K (Matrix (Fin k → I) (Fin k → I) K) _ (Tensor.evalHom τ false k) =
      tensorHom τ k :=
  congrArg (MonoidAlgebra.lift K _ _) (MonoidHom.ext (evalHom_apply τ))

/-- The presenting map `PlanarAlgebraB.Tensor.toFun` of tensors on the formal combinations of
tangles is the homomorphism of algebras `Published.PlanarAlgebra.tensorHom`. -/
theorem toFun_eq (k : ℕ) : Tensor.toFun τ k = tensorHom τ k :=
  lift_evalHom τ k

end Published.Links.TensorHom

/-
Series of Jacobi diagrams that the splittings send to their square are semigroup-like.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Published2.JacobiGroupLike

/-!
# Series that the splittings send to their square

The map `Jacobi.TangleSpace.splitMap`, for the bilinear map to the tensor square, is the coproduct
`Published3.tangleCoproduct` of Jacobi diagrams.  So a sequence of combinations of diagrams on
intervals, the `d`-th one homogeneous of degree `d`, satisfies the condition
`SkeinStructure.LoopExpansion.IsSplitSquare` exactly when the series is semigroup-like.  The former
condition is also defined for sequences that are not homogeneous.

## Main results

* `Published2.Links.JacobiGroupLike.splitMap_eq`: the coproducts agree.
* `Published2.Links.JacobiGroupLike.isSplitSquare_iff`: the conditions agree.
-/

noncomputable section

open _root_.Jacobi

namespace Published2.Links.JacobiGroupLike

open Published2.JacobiGroupLike SkeinStructure.LoopExpansion

/-- The splittings of a diagram, as tensors, add up to its coproduct. -/
theorem splitMap_eq {R : Type*} [CommRing R] {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) :
    TangleSpace.splitMap hκ (TensorProduct.mk R (TangleSpace R κ) (TangleSpace R κ)) =
      Published3.tangleCoproduct R κ hκ :=
  rfl

/-- For a series of diagrams on intervals, given by terms `y d` of degree `d`, the splittings send
the series to its square exactly when it is semigroup-like. -/
theorem isSplitSquare_iff {k : Type*} [Field k] {ι : Type}
    {y : ℕ → TangleSpace k fun _ : ι => SiteKind.interval}
    (hy : ∀ d, y d ∈ TangleSpace.degreePart k (fun _ : ι => SiteKind.interval) d) :
    IsSplitSquare k y ↔ IsSemigroupLike (fun _ => by simp) ⟨y, hy⟩ :=
  Iff.rfl

end Published2.Links.JacobiGroupLike

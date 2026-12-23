import Canon.Lemmas.Bordism.TwoClosed
import Canon.Published3.Bordism.ClosedTwoBordism

/-!
# Closed manifolds as bordisms between bordisms

`BordismB.TwoBordism.ofClosed` reads a closed oriented manifold as a bordism between two bordisms
without points.  The bordisms equivalent to it are those that are this closed manifold in the sense
of the official `Published3.IsClosedTwoBordism`.

## Main result

* `Published3.Links.ClosedTwoBordism.equiv_ofClosed_iff`
-/

open BordismB
open scoped Manifold ContDiff

namespace Published3.Links.ClosedTwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} [IsEmpty M.carrier] [IsEmpty N.carrier]
  {S T : BordismB M N} [IsEmpty S.carrier] [IsEmpty T.carrier] {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X)

/-- **Closed manifolds as bordisms between bordisms without points**: the bordisms equivalent to the
one of the proofs are those that are the closed manifold officially. -/
theorem equiv_ofClosed_iff (W : TwoBordism S T) :
    W.Equiv (TwoBordism.ofClosed S T X o) ↔ IsClosedTwoBordism W o := by
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  exact ⟨fun ⟨ψ, hψ, _⟩ => ⟨inferInstance, inferInstance, ψ, hψ⟩, fun ⟨_, _, ψ, hψ⟩ => ⟨ψ, hψ, 1,
    one_pos, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
    fun p => isEmptyElim p.2⟩⟩

end Published3.Links.ClosedTwoBordism

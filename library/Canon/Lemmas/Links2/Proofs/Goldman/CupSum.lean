import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Symplectic.CupSum
import Canon.Goldman.CupPairing

/-!
# The pairing of cochains read in the chart of the Lie group

`Goldman.cupSum` is the cup product of two cochains of a group in the Lie algebra of a Lie group,
contracted by a continuous form and evaluated on a chain, with the adjoint action read in the chart
at the identity.  It is the official `Goldman.cupPairing`, which uses the adjoint representation.

## Main results

* `Published2.Links.Goldman.cupPairing_eq_cupSum`: the two values agree.
-/

open Goldman
open scoped ContDiff Manifold

namespace Published2.Links.Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type*} [Group π]

/-- **The cup sum is the official pairing.**  For every continuous form on the Lie algebra, every
representation, every chain and all cochains `Goldman.cupPairing` and `Goldman.cupSum` have the same
value. -/
theorem cupPairing_eq_cupSum (B : E →L[𝕜] E →L[𝕜] 𝕜) (φ : π →* G) (c : π × π →₀ ℤ) (u v : π → E) :
    cupPairing 𝓘(𝕜, E) (G := G) (ContinuousLinearMap.toLinearMap₁₂ B) φ c u v =
      cupSum B φ c u v := by
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [zsmul_eq_mul]
  exact congrArg (fun z : E => (c p : 𝕜) * B (u p.1) z) (adRepresentation_apply (φ p.1) (v p.2))

end Published2.Links.Goldman

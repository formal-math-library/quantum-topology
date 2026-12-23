import Canon.Kirby.TwoHandlebody
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace

/-!
# The ball with rounded handles is a 2-handlebody

For a tube of a link with at least one component the proofs glue rounded handles to a ball by open
subsets, so that the result is a smooth manifold with boundary. It is the official 2-handlebody of
the link, framed by the linking numbers of the parallels of the tube.

## Main results

* `Published2.Links.Kirby.exists_isTwoHandlebody_roundedGluing`: the glued manifold is a
  2-handlebody of the framed link.
-/

open scoped Manifold ContDiff
open Metric _root_.Kirby

namespace Published2.Links.Kirby

/-- **The ball with rounded handles is a 2-handlebody.** Let `T` be a tube of a framed link `L`
with at least one component, such that each component has its framing as linking number with its
parallel in `T`. Then the manifold that `Kirby.roundedGluing T` glues is the official 2-handlebody
of `L`, for an orientation that extends the standard one of the open ball. -/
theorem exists_isTwoHandlebody_roundedGluing {n : ℕ} [NeZero n]
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L.toLink)
    (hT : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    ∃ o : Manifold.Orientation (𝓡∂ 4) (roundedGluing T).Space,
      IsTwoHandlebody L (roundedGluing T).Space o := by
  obtain ⟨o, ho⟩ := exists_orientation_roundedBall T
  refine ⟨o, inferInstance, T, hT, roundedTraceHomeomorph T, roundedBall T, roundedHandle T,
    fun _ => rfl, fun _ _ => rfl,
    fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2, fun i q hq => ?_, ho⟩
  exact isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
    ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩

end Published2.Links.Kirby

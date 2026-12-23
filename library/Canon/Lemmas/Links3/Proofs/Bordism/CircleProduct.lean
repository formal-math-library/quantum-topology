import Canon.Bordism.CircleReduction
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Published3.Bordism.CircleProduct

/-!
# The product of a bordism with the circle

Some proofs construct the product of a bordism with the circle, `BordismB.prodCircleBordism`. The
official notion `Published3.IsCircleProduct` describes it by its properties, which determine it up
to equivalence of bordisms.  The products of extended bordisms with the circle are those of weight
zero.
-/

open BordismB
open scoped Manifold ContDiff

namespace Published3.Links.CircleProduct

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' : ClosedOrientedManifold (m + 1)}

/-- **The product with the circle.** A bordism is an official product of `Y` with the circle exactly
when it is equivalent to the bordism that the proofs construct. -/
theorem isCircleProduct_iff (W : BordismB S S') (Y : BordismB M N)
    {e : S.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ M.carrier × Circle}
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    {e' : S'.carrier ≃ₘ^∞⟮𝓡 (m + 1), (𝓡 m).prod (𝓡 1)⟯ N.carrier × Circle}
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    IsCircleProduct W Y e e' ↔ W.Equiv (prodCircleBordism Y e he e' he') := by
  have hin := toProd_inCollar_prodCircleBordism Y e he e' he'
  have hout := toProd_outCollar_prodCircleBordism Y e he e' he'
  let φ := CircleBordism.toProd Y
  have hφ := CircleBordism.preserves_toProd Y
  constructor
  · rintro ⟨ψ, hψ, ⟨ε, hε, h⟩, δ, hδ, h'⟩
    exact ⟨ψ.trans φ.symm, hψ.diffeomorph_trans hφ.diffeomorph_symm,
      ⟨ε, hε, fun p hp => φ.symm_apply_eq.2 ((h _ _ hp).trans (hin _ _).symm)⟩,
      ⟨δ, hδ, fun p hp => φ.symm_apply_eq.2 ((h' _ _ hp).trans (hout _ _).symm)⟩⟩
  · rintro ⟨ψ, hψ, ⟨ε, hε, h⟩, δ, hδ, h'⟩
    exact ⟨ψ.trans φ, hψ.diffeomorph_trans hφ,
      ⟨ε, hε, fun t p hp => (congrArg φ (h (t, p) hp)).trans (hin t p)⟩,
      ⟨δ, hδ, fun t q hq => (congrArg φ (h' (t, q) hq)).trans (hout t q)⟩⟩

/-- **The product with the circle as an extended bordism.** An extended bordism is the product of
`Y` with the circle exactly when it has weight zero and is equivalent to the bordism that the proofs
construct. -/
theorem isCircleProduct_extended_iff {M N : ClosedOrientedManifold 1} {T T' : ExtendedSurface}
    (W : ExtendedBordismB T T') (Y : BordismB M N)
    {e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (he : T.surface.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    {e' : T'.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    (he' : T'.surface.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    W.IsCircleProduct Y e e' ↔
      W.weight = 0 ∧ W.toBordismB.Equiv (prodCircleBordism Y e he e' he') :=
  and_congr_right fun _ => isCircleProduct_iff W.toBordismB Y he he'

end Published3.Links.CircleProduct

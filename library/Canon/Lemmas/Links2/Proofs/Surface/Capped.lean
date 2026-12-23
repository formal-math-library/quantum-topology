import Canon.Lemmas.Links2.CappedSurface
import Canon.Lemmas.Port.Manifold.Surface.Capped

/-!
# The capped surface

One library of the proofs caps the boundary circles of a compact surface inside a normed space, with
a cone on each circle.  The result is the official capped surface, where a disc is glued to each
circle: a homeomorphism fixes the surface and carries the discs to the cones.

## Main results

* `Published2.Links.CappedSurface.exists_homeomorph_portCappedSet`
-/

open Set

namespace Published2.Links.CappedSurface

/-- **The capped surfaces agree**: for every compact surface with a parametrisation of its boundary
circles, the official capped surface is homeomorphic to the one of the proofs, the inclusion of the
surface going to the inclusion and the discs to the cones. -/
theorem exists_homeomorph_portCappedSet {S κ : Type*} [TopologicalSpace S] [CompactSpace S]
    [Fintype κ] (B : Port.CircleBoundary S κ) :
    ∃ e : Published2.CappedSurface B.circle ≃ₜ B.cappedSet,
      (∀ x, e (Published2.CappedSurface.inclusion B.circle x) = B.inclusion x) ∧
        ∀ i d, e (Published2.CappedSurface.disc B.circle i d) = B.cap i d := by
  refine Published2.CappedSurface.exists_homeomorph (B.inclusion.continuous.isClosedEmbedding
    B.isEmbedding_inclusion.injective) B.cap (fun i z => ?_) (fun i j z w hz h => ?_)
    (fun i z hz => ?_) B.exists_inclusion_or_cap
  · refine (B.cap_of_norm_eq_one z.norm_coe).trans
      (congrArg (fun c => B.inclusion (B.circle i c)) ?_)
    simpa using Port.circleDir_mul one_pos z
  · exact (B.capPoint_inj hz (congrArg Subtype.val h)).imp_right Subtype.ext
  · rintro ⟨x, hx⟩
    exact hz.ne (B.capPoint_eq_surfacePoint (congrArg Subtype.val hx.symm)).1

end Published2.Links.CappedSurface

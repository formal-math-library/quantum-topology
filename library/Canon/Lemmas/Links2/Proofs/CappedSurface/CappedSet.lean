import Canon.Lemmas.Links2.CappedSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped

/-!
# The capped surface as a subset of a normed space

The proofs cap a compact surface inside a normed space, with a cone on each of its boundary circles.
The result is the surface with a disc glued on along each of these circles.

## Main results

* `Published2.Links.CappedSurface.exists_homeomorph_cappedSet`: the two capped surfaces are
  homeomorphic, and the inclusions of the surface and of the discs correspond.
-/

open Set Metric Canon CircleBoundary

namespace Published2.Links.CappedSurface

variable {S κ : Type*} [TopologicalSpace S] [CompactSpace S] [Fintype κ] (B : CircleBoundary S κ)

/-- **The capped surface in the normed space is the surface with a disc glued on along each boundary
circle**, for every compact surface with parametrised boundary circles. The inclusions of the
surface in the two spaces correspond, and so do the discs. -/
theorem exists_homeomorph_cappedSet : ∃ e : Published2.CappedSurface B.circle ≃ₜ B.cappedSet,
    (∀ x, e (Published2.CappedSurface.inclusion B.circle x) = B.inclusion x) ∧
      ∀ i d, e (Published2.CappedSurface.disc B.circle i d) = B.cap i d := by
  refine Published2.CappedSurface.exists_homeomorph (B.inclusion.continuous.isClosedEmbedding
    fun x y h => B.injective_surfacePoint (congrArg Subtype.val h)) B.cap (fun i z => ?_)
    (fun i j z w hz h => ?_) (fun i z hz => ?_) fun p => ?_
  · refine (B.cap_of_norm_eq_one z.norm_coe).trans
      (congrArg (fun c => B.inclusion (B.circle i c)) ?_)
    simpa using circleDir_mul one_pos z
  · have := B.capPoint_inj hz (congrArg Subtype.val h)
    exact ⟨this.1, Subtype.ext this.2⟩
  · rintro ⟨x, hx⟩
    exact hz.ne (B.capPoint_eq_surfacePoint (congrArg Subtype.val hx.symm)).1
  · exact B.exists_inclusion_or_cap p

end Published2.Links.CappedSurface

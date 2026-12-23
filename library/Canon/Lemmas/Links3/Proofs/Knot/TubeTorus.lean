import Canon.Knot.Peripheral
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SurgeryUnique

/-!
# The torus about a knot

An oriented tube `τ` of a knot `K` in a homology sphere is an embedding of the open solid torus
`S¹ × ℂ`. Its restriction to the closed solid torus `S¹ × D²` is a tube of `K`, and the torus about
`K` that `τ` gives is the boundary torus of this tube.

## Main results

* `Published3.Links.TubeTorus.isTube`: the closed tube.
* `Published3.Links.TubeTorus.boundaryTorus_agreement`: the two tori agree.
-/

open Topology Metric

namespace Published3.Links.TubeTorus

variable {M : Canon.OrientedHomologySphere} {K : Set M.carrier} {τ : Circle × ℂ → M.carrier}

/-- The restriction of an oriented tube to the closed solid torus is a tube of the same knot. -/
theorem isTube (hτ : Canon.IsOrientedTube M.orientation K τ) :
    Knot.IsTube K fun p : Circle × closedBall (0 : ℂ) 1 => τ (p.1, p.2) := by
  refine ⟨hτ.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
    ?_, ?_⟩
  · rw [← hτ.range_core]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, congrArg τ (Prod.ext rfl (Eq.symm hp))⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl⟩
  · rw [mem_nhdsSet_iff_forall, ← hτ.range_core]
    rintro _ ⟨z, rfl⟩
    refine Filter.mem_of_superset ((hτ.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1)))).mem_nhds
      ⟨(z, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩) ?_
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨(p.1, ⟨p.2, ball_subset_closedBall hp⟩), rfl⟩

/-- **The torus about a knot.** The torus that an oriented tube gives in the complement of its knot
is the boundary torus of the closed tube. -/
theorem boundaryTorus_agreement (hτ : Canon.IsOrientedTube M.orientation K τ) :
    (isTube hτ).boundaryTorus = hτ.torusMap :=
  rfl

end Published3.Links.TubeTorus

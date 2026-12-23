import Canon.Lemmas.StatementNotions.BallRefinement.Families
import Canon.Lemmas.StatementNotions.PLBlobs.Coarsening

/-!
# Fibres of parts

## Main results

* `PLBlob.IsPart.finite_preimage`: finitely many points of a part lie over each point.
-/

open Set PLTopology

/-- Finitely many points of a part lie over each point. -/
theorem PLBlob.IsPart.finite_preimage {k : ℕ} {D W : Manifold k} {p : D → W} (hp : IsPart p)
    (x : W) : (p ⁻¹' {x}).Finite := by
  obtain ⟨M, h, hp⟩ := hp
  obtain ⟨c⟩ := exists_coarsening hp
  rw [← c.rest_comp_i, preimage_comp]
  exact (finite_preimage_proj c.rest x).preimage c.isSum.injective_left.injOn

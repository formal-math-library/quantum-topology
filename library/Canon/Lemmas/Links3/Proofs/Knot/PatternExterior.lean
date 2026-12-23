/-
Pattern tubes in the solid torus and the exteriors of patterns.
-/
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternRegion
import Canon.Published3.Knot.PatternExterior

/-!
# Pattern tubes and their exteriors

* `Published3.Links.PatternExterior.isPatternTube_iff`: the two notions of a tube around a pattern
  in the solid torus agree.
* `Published3.Links.PatternExterior.patternRegion_eq`: so do the exteriors.
-/

namespace Published3.Links.PatternExterior

open Canon

variable (f : Circle × ℂ → Circle × ℂ)

/-- The two notions of a tube around a pattern agree. -/
theorem isPatternTube_iff : CompanionTorus.IsPatternTube f ↔ Published3.IsPatternTube f :=
  ⟨fun h => ⟨h.contMDiff, h.isOpenEmbedding, h.injective_mfderiv, h.norm_lt⟩,
    fun h => ⟨h.isOpenEmbedding, h.contMDiff, h.injective_mfderiv, h.norm_lt_one⟩⟩

/-- The two exteriors of a pattern in the solid torus agree. -/
theorem patternRegion_eq : CompanionTorus.patternRegion f = Published3.patternExterior f := by
  have h : (Set.univ ×ˢ Metric.ball 0 1 : Set (Circle × ℂ)) = {p | ‖p.2‖ < 1} := by
    ext p
    simp
  rw [CompanionTorus.patternRegion, Published3.patternExterior, h]

end Published3.Links.PatternExterior

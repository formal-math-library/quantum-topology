/-
Realised algebroids are coherent.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.CoherenceMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.FrameCoherence

/-!
# Coherence of realised algebroids

## Main results

* `Algebroid.IsRealized.isCoherent`: realised algebroids are coherent.
-/

universe u

open HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

variable {k : Type u} [Field k] {G : Type u}

/-- **Realised algebroids** are coherent. -/
theorem IsRealized.isCoherent {z : BimoduleContext k 0} {A : Algebroid (gray z) G}
    (h : IsRealized z A) : A.IsCoherent := by
  induction h with
  | ofFrames W y => exact isCoherent_ofFrames y
  | map θ _ ih => exact ih.map θ.1.functor
  | @of_map z z' θ hθ _ _ ih => exact ih.of_map (θ.2.isEquivalence 0 0) hθ.map_surjective

end FurtherProofs.MultifusionClassification.Algebroid

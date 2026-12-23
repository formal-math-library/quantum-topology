/-
The laws of the canonical grading of instanton homology hold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws

/-!
# All laws of the canonical grading

## Main results

* `FurtherProofs.InstantonKnot.canonicalLaws`: the laws of the canonical grading modulo two hold.
-/

namespace FurtherProofs.InstantonKnot

/-- **The laws of the canonical grading** of instanton homology modulo two hold. -/
theorem canonicalLaws : CanonicalLaws allLaws := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  exact (numbers ho₀ hσ hS).canonicalLaws allOperatorLaws triangleLaw fun _ =>
    exists_hasValues ho₀ hσ hS

end FurtherProofs.InstantonKnot

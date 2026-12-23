/-
What a decoder for perfect syndromes does to the encoded states of the toric code.
-/
import Canon.Lemmas.Checks.Witnesses.ToricErrors

/-!
# Decoders and the encoded states

A decoder for perfect syndromes of the toric code removes all defects.  It restores the encoded
states when its chain is homologically correct, and only then.

## Main result

* `FurtherTheorems.ToricThreshold.decoderPair_restores_iff`
-/

namespace FurtherTheorems.ToricThreshold

open Quantum CombinatorialMapB ToricCode Checks.ToricErrors

variable {L : ℕ} [NeZero L]

/-- **Recovery from perfect syndromes.** A decoder returns every damaged state to the code space. It
restores the encoded states exactly when, on the lattice and on the dual lattice, its chain differs
from that of the errors by a boundary. -/
theorem decoderPair_restores_iff (D : DecoderPair L) (P : PauliError L) :
    (∀ ψ ∈ codeSpace L, errorOp L (D.1.2 (syndrome L P ∘ Sum.inr), D.1.1 (syndrome L P ∘ Sum.inl))
      (errorOp L P ψ) ∈ codeSpace L) ∧
    ((∃ c : ℂ, ∀ ψ ∈ codeSpace L,
        errorOp L (D.1.2 (syndrome L P ∘ Sum.inr), D.1.1 (syndrome L P ∘ Sum.inl))
          (errorOp L P ψ) = c • ψ) ↔
      P.2 + D.1.1 ((squareTorus L).boundary P.2) ∈ (squareTorus L).boundaries ∧
        P.1 + D.1.2 ((squareTorus L).dual.boundary P.1) ∈ (squareTorus L).dual.boundaries) := by
  refine ⟨(isPerfectSyndromeDecoder_iff D.1.1 D.1.2).1 D.2 P, ?_⟩
  rw [exists_smul_errorOp_iff, exists_smul_iff, and_comm]
  rfl

end FurtherTheorems.ToricThreshold

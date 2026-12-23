import Canon.Lemmas.Braid.ClosedBraid.SumLoop
import Canon.Published3.Braid.ConnectedSumWord

/-!
# The braid word of a connected sum

The word `(w₁ ⊗ w₂) σ_k^{±1}`, whose closure the proofs recognise as the connected sum of the
closures of `w₁` and `w₂`, is the official one.

* `Published3.Links.ConnectedSumWord.sumWord_eq`: the two words agree.
-/

namespace Published3.Links.ConnectedSumWord

/-- **The word of a connected sum.**  For words on `k + 1` and on `l + 1` strands the word of the
proofs is the official one. -/
theorem sumWord_eq {k l : ℕ} (w₁ : Braid.Word (k + 1)) (w₂ : Braid.Word (l + 1)) (b : Bool) :
    Braid.sumWord w₁ w₂ b = connectedSumWord w₁ w₂ b :=
  rfl

end Published3.Links.ConnectedSumWord

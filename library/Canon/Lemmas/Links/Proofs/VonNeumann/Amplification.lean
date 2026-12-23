import Canon.Lemmas.VonNeumann.Amplification
import Canon.Published.VonNeumann.Amplification

/-!
# The amplification of a von Neumann algebra

The amplification of a von Neumann algebra on `H` consists of the operators `x ⊕ x ⊕ ⋯` on the
Hilbert sum `ℓ²(ι, H)` of copies of `H`. It is defined as `VonNeumannAlgebra.amplification`, for a
nonempty set `ι`, and as `Published.VonNeumann.amplification`, for any set `ι`.

## Main results

* `Published.Links.Amplification.ampCLM_eq`: the operators `x ⊕ x ⊕ ⋯` agree.
* `Published.Links.Amplification.amplification_eq`: the amplifications agree.
-/

namespace Published.Links.Amplification

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `x ⊕ x ⊕ ⋯` is the same for `VonNeumannAlgebra.ampCLM` and
`Published.VonNeumann.diagonal`. -/
theorem ampCLM_eq (x : H →L[ℂ] H) : VonNeumannAlgebra.ampCLM x = VonNeumann.diagonal ι x :=
  rfl

/-- **The amplifications agree**: for a nonempty set `ι`, `VonNeumannAlgebra.amplification` and
`Published.VonNeumann.amplification` are the same von Neumann algebra on `ℓ²(ι, H)`. -/
theorem amplification_eq [CompleteSpace H] [Nonempty ι] (R : VonNeumannAlgebra H) :
    R.amplification ι = VonNeumann.amplification ι R :=
  rfl

end Published.Links.Amplification

/-
The two forms of the split property of a pure state of the quantum spin chain.
-/
import Canon.Lemmas.FurtherNotions.SplitState
import Canon.FurtherNotions.Agreement.SplitProperty

/-!
# The split property and quasi-equivalence

`FurtherNotions.HasSplitProperty` defines the split property of a pure state of the chain by a factor of
type I on the right half-chain.  `Quantum.Lattice.IsQuasiLocalAlgebra.IsSplit` asks that the state be
quasi-equivalent to the product of its restrictions to the two half-chains.  For pure states the two
conditions are the same.

## Main results

* `FurtherNotions.hasSplitProperty_iff`: the two forms agree.
* `FurtherNotions.hasSplitProperty_iff_forall`: the choice of the GNS triple does not matter.
-/

open Quantum.Lattice

universe u

namespace FurtherNotions

variable {d : ℤ → ℕ} {A : Type u} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp d X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra d ι} {ω : A →ₗ[ℂ] ℂ}

/-- **The split property is quasi-equivalence to the product of the two half-chains.** A functional
has the split property exactly when it is a pure state that is quasi-equivalent to the product of its
restrictions to the right and to the left half-chain. -/
theorem hasSplitProperty_iff :
    HasSplitProperty hι ω ↔ CStarAlgebra.IsPureState ω ∧ hι.IsSplit (Set.Ici 0) ω :=
  and_congr_right fun hω => (isSplit_Ici_iff_exists hι hω).symm

/-- A functional has the split property exactly when it is a pure state and every GNS representation
of its restriction to the right half-chain generates a factor of type I. -/
theorem hasSplitProperty_iff_forall :
    HasSplitProperty hι ω ↔ CStarAlgebra.IsPureState ω ∧
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (σ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Θ : K),
        σ.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Θ →
          σ.generatedVonNeumannAlgebra.IsTypeI :=
  hasSplitProperty_iff.trans (and_congr_right fun hω => isSplit_Ici_iff_forall hι hω)

end FurtherNotions

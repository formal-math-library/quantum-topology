import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.CompactClasses
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.OrientationPullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.MiddlePairing
import Canon.Published3.AlgebraicTopology.CompactSupportCupPairing

/-!
# The cup product pairing of cocycles with compact support

On an oriented manifold of dimension `k + k`, compact or not, the proofs pair two rational
`k`-cocycles with compact support.  The value is that of the official cup product pairing of
`H^k(M; ℚ)` with `H_c^k(M; ℚ)` on the class of the first and the class with compact support of the
second.  The proofs orient `M` by a relation between chains and points; in positive dimension every
such relation comes from an official orientation (`ChainOrientation.isOrientation_iff`).

## Main result

* `Published3.Links.SupportedCupPairing.supportedCupPairing_eq`
-/

open AlgebraicTopology Set TopManifold
open Published3.Links.ChainOrientation Published3.Links.CompactClasses
open FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented (supportedCupPairing)

namespace Published3.Links.SupportedCupPairing

variable {M : Type} [TopologicalSpace M]

/-- The chains that represent the fundamental class along a subset are the fundamental chains of the
subset for the orientation on chains that is given by `μ`. -/
theorem isFundamentalChain_iff {n : ℕ} {μ : ROrientation ℤ n M} {K : Set M}
    {z : singularChain M n} :
    CompactSupport.IsFundamentalChain μ K z ↔ IsOrientedFundamentalChain (Represents μ) K z :=
  ⟨fun h => ⟨h.1, fun x hx => ⟨singularChainsIn_mono
    (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ h.1, h.2 x hx⟩⟩,
    fun h => ⟨h.1, fun x hx => (h.2 x hx).2⟩⟩

/-- **The pairing.**  On two cocycles with compact support the pairing of the proofs has the value
of the official cup product pairing on their classes.  The orientation `μ` is arbitrary; the proofs
use the chains that represent it. -/
theorem supportedCupPairing_eq [T2Space M] {k : ℕ} {μ : ROrientation ℤ (k + k) M}
    (hO : IsOrientation (Represents μ))
    {β : singularCohomologyB ℚ M ℚ k →ₗ[ℚ] compactSupportCohomology ℚ M ℚ k →ₗ[ℚ] ℚ}
    (hβ : CompactSupport.IsCupPairing μ β) (φ ψ : compactSupportCocycles (univ : Set M) k) :
    supportedCupPairing hO rfl φ ψ =
      β (Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩) (compactClass ψ) := by
  obtain ⟨K, -, hK⟩ := exists_compacts ψ.2
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO K.isCompact
  refine (Oriented.cupPairing_eq hO isOpen_univ rfl (by rw [cocyclesOn_univ]; exact φ.2.2) ψ.2.2
    K.isCompact (subset_univ _) (mem_relativeCochains_iff_forall.1 hK.1)
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz).trans ?_
  rw [compactClass_eq ψ hK, ← cochainCup_eq_cochainCupAux]
  exact (hβ K z (isFundamentalChain_iff.2 hz) ⟨φ.1, φ.2.2⟩ ⟨ψ.1, hK⟩).symm

end Published3.Links.SupportedCupPairing

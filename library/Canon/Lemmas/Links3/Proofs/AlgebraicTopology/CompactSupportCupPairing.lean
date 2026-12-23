/-
The cup pairing of cocycles on an oriented manifold and the official one.
-/
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.CompactClasses
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.OrientationPullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.PairingCohomology
import Canon.Published3.AlgebraicTopology.CompactSupportCupPairing

/-!
# The cup pairing of cocycles on an oriented manifold

The proofs pair a rational cocycle of an oriented manifold with one of compact support: the cup
product has a value on the chains that represent the orientation.  Officially the pairing is one of
the cohomology with the cohomology with compact supports.  The pairing of the proofs is the official
one on the classes of the cocycles, and this property determines the official one.

## Main results

* `Published3.Links.CompactPairing.isFundamentalChain_iff`
* `Published3.Links.CompactPairing.isCupPairing_iff`
-/

open AlgebraicTopology TopManifold TopologicalSpace Set

noncomputable section

namespace Published3.Links.CompactPairing

variable {M : Type} [TopologicalSpace M]

/-- The chains that represent the fundamental class along a subset are the same for an orientation
and for the orientation on chains that it gives. -/
theorem isFundamentalChain_iff {n : ℕ} (μ : ROrientation ℤ n M) (K : Set M)
    (z : singularChain M n) :
    IsOrientedFundamentalChain (ChainOrientation.Represents μ) K z ↔
      CompactSupport.IsFundamentalChain μ K z :=
  ⟨fun h => ⟨h.1, fun x hx => (h.2 x hx).2⟩, fun h => ⟨h.1, fun x hx =>
    ⟨singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ h.1, h.2 x hx⟩⟩⟩

/-- **The cup pairing.**  A bilinear map of the cohomology and the cohomology with compact supports
is the official cup pairing exactly when its values on the classes of cocycles are those of the
pairing of the proofs. -/
theorem isCupPairing_iff [T2Space M] {p q : ℕ} (μ : ROrientation ℤ (p + q) M)
    (hμ : IsOrientation (ChainOrientation.Represents μ))
    (β : singularCohomologyB ℚ M ℚ p →ₗ[ℚ] compactSupportCohomology ℚ M ℚ q →ₗ[ℚ] ℚ) :
    CompactSupport.IsCupPairing μ β ↔
      ∀ (φ : singularCocyclesB ℚ M ℚ p) (ψ : compactSupportCocycles (univ : Set M) q),
        β (Submodule.Quotient.mk φ) (CompactClasses.compactClass ψ) =
          FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented.cocycleCupPairing hμ rfl
            φ ψ := by
  have key (K : Compacts M) (z : singularChain M (p + q))
      (hz : CompactSupport.IsFundamentalChain μ K z) (φ : singularCocyclesB ℚ M ℚ p)
      (ψ : compactSupportCocycles (univ : Set M) q)
      (hψ : ψ.1 ∈ relativeCocycles ℚ M ℚ (K : Set M)ᶜ q) :
      FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented.cocycleCupPairing hμ rfl φ ψ =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) p q φ.1 ψ.1) z :=
    Oriented.cupPairing_eq hμ isOpen_univ rfl (by rw [cocyclesOn_univ]; exact φ.2) ψ.2.2
      K.isCompact (subset_univ _) (mem_relativeCochains_iff_forall.1 hψ.1)
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _)
      ((isFundamentalChain_iff μ K z).2 hz)
  constructor
  · intro h φ ψ
    obtain ⟨K, -, hK⟩ := CompactClasses.exists_compacts ψ.2
    obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hμ K.isCompact
    rw [isFundamentalChain_iff] at hz
    rw [key K z hz φ ψ hK, CompactClasses.compactClass_eq ψ hK]
    exact h K z hz φ ⟨ψ.1, hK⟩
  · intro h K z hz φ ψ
    have hψ : ψ.1 ∈ compactSupportCocycles (univ : Set M) q :=
      ⟨⟨K, K.isCompact, subset_univ _, mem_relativeCochains_iff_forall.1 ψ.2.1⟩, ψ.2.2⟩
    rw [← key K z hz φ ⟨ψ.1, hψ⟩ ψ.2, ← h, CompactClasses.compactClass_eq ⟨ψ.1, hψ⟩ ψ.2]
    rfl

end Published3.Links.CompactPairing

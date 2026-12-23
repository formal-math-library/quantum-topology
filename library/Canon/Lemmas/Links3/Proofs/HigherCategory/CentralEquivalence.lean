import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing
import Canon.BraidedDualizability.Invertible.Proofs.Morita
import Canon.Published3.BraidedMorita.CentralEquivalence

/-!
# Equivalences of central algebras

In the proofs two central algebras are equivalent when there are centred bimodules in both
directions whose composites are the identity bimodules.  Officially the composites have to be
equivalent to the identities.  Both notions agree, as a composite is determined up to equivalence.

## Main results

* `areEquivalentCentral_iff`: for official central algebras.
* `areEquivalent_iff`, `nonempty_centralAlgebraEquivalence_iff`: for all central algebras of the
  proofs.
-/

open Canon.Bridge.PrTensorCells BraidedDualizability PrTensor

universe u

namespace Published3.Links.CentralEquivalence

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- **Equivalence of official central algebras.** Two of them are equivalent if and only if they
are, as central algebras of the proofs. -/
theorem areEquivalentCentral_iff (C D : CentralAlg A B) :
    AreEquivalentCentral C D ↔ (alg C).AreEquivalent (alg D) :=
  Invertible.isEquivalentOne_iff _ _

/-- **Equivalence of central algebras of the proofs.** Two of them are equivalent if and only if the
official central algebras are, which have the products of their central functors. -/
theorem areEquivalent_iff (Z W : Canon.CentralAlgebra (br A) (br B)) :
    Z.AreEquivalent W ↔ AreEquivalentCentral (algBack Z) (algBack W) := by
  rw [areEquivalentCentral_iff]
  exact ⟨fun h => (algBackIso W).symm.areEquivalent_right
      ((algBackIso Z).symm.areEquivalent_left h),
    fun h => (algBackIso W).areEquivalent_right ((algBackIso Z).areEquivalent_left h)⟩

/-- **Equivalences of central algebras.** There is an equivalence between two central algebras of
the proofs if and only if the official central algebras are equivalent. -/
theorem nonempty_centralAlgebraEquivalence_iff (Z W : Canon.CentralAlgebra (br A) (br B)) :
    Nonempty (Canon.CentralAlgebraEquivalence Z W) ↔
      AreEquivalentCentral (algBack Z) (algBack W) :=
  areEquivalent_iff Z W

end Published3.Links.CentralEquivalence

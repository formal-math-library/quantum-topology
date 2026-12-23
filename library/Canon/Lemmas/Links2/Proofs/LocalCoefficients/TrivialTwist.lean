import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Published2.LocalCoefficients.Trivial

/-!
# Chains of the trivial system of integers as singular chains

The proofs read a singular chain with coefficients in the trivial system of integers as an ordinary
integral singular chain.  This is the official isomorphism, when the chains of the proofs are
identified with the official ones.
-/

noncomputable section

open CategoryTheory Canon TensorProduct

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients Published2.Links.SingularHomology

variable {X : Type} [TopologicalSpace X]

/-- The singular chains with an integral coefficient on each simplex are the official singular
chains with coefficients in the constant system of integers. -/
def constantChainEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    TwistedChains X ℤ k ≃ₗ[ℤ] Chain (constant X (ModuleCat.of ℤ ℤ)) k :=
  chainEquiv (EdgeTwist.trivial X ℤ) k

/-- **Chains of the trivial system.**  The map `Canon.ofTwistedInt` from the chains of the trivial
system of integers to the integral singular chains is the official isomorphism `trivialIso`. -/
theorem intEquiv_ofTwistedInt (k : ℕ) (c : TwistedChains X ℤ k) :
    intEquiv X k (ofTwistedInt k c) =
      ((trivialIso ℤ X).hom.f k).hom (constantChainEquiv X k c) := by
  classical
  refine DFunLike.congr_fun (Finsupp.addHom_ext
    (f := (intEquiv X k).toAddMonoidHom.comp (ofTwistedInt k))
    (g := ((trivialIso ℤ X).hom.f k).hom.toAddMonoidHom.comp
      (constantChainEquiv X k).toLinearMap.toAddMonoidHom) fun σ a => ?_) c
  have h1 : intEquiv X k (ofTwistedInt k (Finsupp.single σ a)) = a • overSimplex ℤ σ := by
    rw [ofTwistedInt_single, map_zsmul, intEquiv_toChain]
  have h2 : constantEquiv (ModuleCat.of ℤ ℤ) k (constantChainEquiv X k (Finsupp.single σ a)) =
      overSimplex ℤ σ ⊗ₜ[ℤ] a :=
    (congrArg _ (chainEquiv_single _ σ a)).trans (constantEquiv_single (ModuleCat.of ℤ ℤ) σ a)
  refine h1.trans (Eq.trans ?_ (congrArg (TensorProduct.rid ℤ (OverChains X ℤ k)) h2).symm)
  rw [TensorProduct.rid_tmul]
  exact (int_smul_eq_zsmul _ _ _).symm

end Published2.Links.LocalCoefficients

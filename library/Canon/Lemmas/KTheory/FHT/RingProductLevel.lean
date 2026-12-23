/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointSplitting
import Canon.Lemmas.KTheory.FHT.RingProduct
import Canon.Lemmas.KTheory.FHT.Trivialisation.Exists

/-!
# Tensor products and Pontryagin products at a level

On a simply connected group a multiplicative twisting of a level that is nowhere zero takes the
push-forwards of two representations to that of their tensor product.

## Main results

* `KTheory.ConjugationTwisting.HasLevel.isTubeProduct_kronecker`: the product.
-/

open QuantumGroup LieAlgebra.IsKilling Module
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The Pontryagin product of the push-forwards of two representations is that of their tensor
product**, for a simply connected group and a level that is nowhere zero. -/
theorem HasLevel.isTubeProduct_kronecker {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
    {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} (h : IsAdaptedDecomposition G φ H b C e) {k : J → ℤ}
    (hk : ∀ j, k j ≠ 0) (hlev : HasLevel φ H C e τ k) (μ : MultiplicationIso τ) {d : ℕ}
    (S : SpinOrientation G d) (m m' : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
    (W : G →* Matrix (Fin m') (Fin m') ℂ) (U : G →* Matrix (Fin (m * m')) (Fin (m * m')) ℂ)
    (hV : Continuous V) (hW : Continuous W)
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    (u v w : τ.TwistedKDegree d) (hu : IsPushforwardOfSplitClass τ S V u)
    (hv : IsPushforwardOfSplitClass τ S W v) (hw : IsPushforwardOfSplitClass τ S U w) :
    IsTubeProduct τ μ S u v w := by
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  refine Exists.elim (MultiplicationIso.exists_isFrameSection hG h hk hlev μ)
    fun r hr => Exists.elim hr fun p hp => Exists.elim hp fun π hπ => Exists.elim hπ
      fun s hs => ?_
  exact hs.2.2.2.isTubeProduct_kronecker hs.1 hs.2.1 hs.2.2.1
    (fun _ hχ => monoidHom_circle_eq_one hχ) μ S V W U hV hW hU hu hv hw

end KTheory.ConjugationTwisting

/-
All weights see one signature for a free action smooth off a set with disjoint translates.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.CappedManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Section.Exists
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.FreeAction

/-!
# The weighted signatures of a free action

Let a finite group `G` with an injective character to the circle act freely on a closed oriented
topological 4-manifold `M`, keeping the orientation, and let `M` be a smooth manifold on which `G`
acts smoothly off a closed invariant set which has an open neighbourhood with disjoint translates.
Then the order of `G` times a weighted signature is the signature of the circulant form of the
weight times the signature of `M`: all characters see the signature of the quotient.  This is the
vanishing of the signature defect of a finite covering of a closed manifold.

## Main results

* `AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_free`.
* `AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_smooth_free`: for a smooth action.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented

open _root_.AlgebraicTopology
open FurtherProofs.RationalSurgery

variable {G : Type} [CommGroup G] [Fintype G] {χ : G →* Circle} {M : Type} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  {O : singularChain M 4 → M → Prop}

/-- **Equal signatures of all weights for a free action**, smooth off a closed invariant set with
a neighbourhood whose translates are disjoint. -/
theorem card_mul_signatureOn_weighted_of_free (hχ : Injective χ) (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) {C UC : Set M} (hC : IsClosed C)
    (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N] [MulAction G N]
    (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : N → N)) {e : N → M} (he : IsOpenEmbedding e)
    (heq : ∀ (g : G) (y : N), e (g • y) = g • e y) (hrange : range e = Cᶜ)
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    (Fintype.card G : ℤ) *
        ((selfPairing hO (k := 2) rfl).weighted (cohomologyRep G M 2) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (selfPairing hO (k := 2) rfl).signatureOn ⊤ := by
  obtain ⟨F, _, _, _, _, _, _, _, hFsm, hFfree, S, ⟨P⟩, -⟩ :=
    Manifold.exists_tubedSection_push χ hfree hC hCinv hUC hUCdisj hCUC hsm he heq hrange
  obtain ⟨H, _, _, _, _, _, M', _, _, _, _, _, ⟨D⟩⟩ := S.exists_cap hχ hO hg hFsm hFfree
  exact TubedSection.card_mul_signatureOn_weighted_of_cap hO hg D hu hw hχ P

/-- **Equal signatures of all weights for a free smooth action.** -/
theorem card_mul_signatureOn_weighted_of_smooth_free (hχ : Injective χ) (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : M ≃ₜ M) : C(M, M)) O O)
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M] (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : M → M))
    {w : MonoidAlgebra ℚ G} (hu : IsUnit w) (hw : w.mapDomain (·⁻¹) = w) :
    (Fintype.card G : ℤ) *
        ((selfPairing hO (k := 2) rfl).weighted (cohomologyRep G M 2) w).signatureOn ⊤ =
      (MonoidAlgebra.circulantForm w).signatureOn ⊤ *
        (selfPairing hO (k := 2) rfl).signatureOn ⊤ :=
  card_mul_signatureOn_weighted_of_free hχ hO hg hfree (C := ∅) (UC := ∅) isClosed_empty
    (fun _ _ h => h.elim) isOpen_empty (fun _ _ h => h.elim) (fun _ h => h.elim) hsm
    IsOpenEmbedding.id (fun _ _ => rfl) (by simp) hu hw

end FurtherProofs.RationalSurgery.AlgebraicTopology.Oriented

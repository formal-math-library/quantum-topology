import Canon.Lemmas.Links2.Proofs.Sutured.MeetsEdge
import Canon.Lemmas.Links2.Proofs.Sutured.ProductSheet
import Canon.Lemmas.Links2.Proofs.Sutured.SheetSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheet

/-!
# Good sheets

The recursion of the proofs cuts a sutured piece along good sheets.  They are official decomposing
surfaces: product discs, product annuli, and surfaces of minimal complexity in normal form.

## Main results

* `Published2.Links.Sutured.isGoodSheet_iff`: a good sheet in a copy of the piece.
* `Published2.Links.Sutured.exists_decomposingSurface_of_isGoodSheet`: it is a decomposing surface.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Published2.Links.Sutured

open Published2.SuturedManifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Canon.Sutured.Piece N} {φ : N → ℂ}

/-- A sheet is good exactly when it has no closed components, its boundary is in normal position,
also near the filled sutures, and it is of one of three kinds: a step sheet in normal form, where
the piece has sutures; an official product disc; or an official product annulus whose boundary
circles do not bound discs in the piece.  The class of a sheet of the last two kinds is not zero. -/
theorem isGoodSheet_iff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {γ : _root_.Sutured.SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}
    (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    Canon.Sutured.IsGoodSheet P φ ↔
      P.IsSheet φ ∧ HasNoClosedComponents (e ⁻¹' P.sheet φ) ((𝓡∂ 3).boundary M) ∧
        P.HasNormalRim φ ∧ P.HasBandRim φ ∧
          (P.IsStepSheet φ ∧ P.IsNormal φ ∧ (sutures γ).Nonempty ∨
            ¬ Canon.Sutured.IsNullSheet P φ ∧ (IsProductDisc γ (e ⁻¹' P.sheet φ) ∨
              IsProductAnnulus γ (e ⁻¹' P.sheet φ) ∧ ∀ x ∈ P.rim φ, ¬ ∃ f : ℂ → N,
                ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) P.side ∧
                  InjOn f (sphere 0 1) ∧ f '' sphere 0 1 = connectedComponentIn (P.rim φ) x)) := by
  have hs : P.sutures.Nonempty ↔ (sutures γ).Nonempty := by
    rw [← image_nonempty (f := e) (s := sutures γ), image_sutures hc]
    rfl
  rw [← meetsEdge_iff_preimage hc, Canon.Sutured.IsGoodSheet, isProductSheet_iff_official hc,
    isProductAnnulus_iff_official hc, hs]
  tauto

/-- **Good sheets are decomposing surfaces** without closed components, in every copy of the piece
with narrow annuli. -/
theorem exists_decomposingSurface_of_isGoodSheet (hφ : Canon.Sutured.IsGoodSheet P φ) :
    ∃ δ₀ > 0, ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
      {γ : _root_.Sutured.SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) N} {e : M → N}
      {δ : ℝ}, γ.IsSideCopy o₀ P.height P.sign e → IsWidth γ P.sign e δ → δ < δ₀ →
        ∃ S : _root_.Sutured.DecomposingSurface γ, S.carrier = e ⁻¹' P.sheet φ ∧
          HasNoClosedComponents S.carrier ((𝓡∂ 3).boundary M) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_decomposingSurface hφ.1
  refine ⟨δ₀, hδ₀, fun hc hw hδ => ?_⟩
  obtain ⟨S, hS, -⟩ := h hc hw hδ
  exact ⟨S, hS, hS ▸ (meetsEdge_iff_preimage hc).1 hφ.2.1⟩

end Published2.Links.Sutured

end

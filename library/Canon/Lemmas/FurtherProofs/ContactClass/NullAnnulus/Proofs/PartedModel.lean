/-
Every closed manifold with an open book has one with a strip that can be pulled apart.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.BasePoint
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairBook
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairKnot
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairParted
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairStrip
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairStrips
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.PairType
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.RadialStrip

/-!
# A model of a null knot in a page

An open book of a closed manifold has a relative with two more binding circles.  The strip between
these circles can be pulled apart, and a circle about both of them in a page bounds a disc when it
is pushed off the page.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_isParted`
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- **A model of a null knot in a page.**  The manifold of an open book has another open book, with
a knot `K` in a page that crosses one strip and bounds a disc when it is pushed off the page, and
with another strip that can be pulled apart. -/
theorem IsStripBook.exists_isParted (hB : IsStripBook o T ρ δ F) :
    ∃ (n' d' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin d' → ℝ × ℝ → M) (H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (i₀ i₁ : Fin d') (w : M)
      (K : Knot.Link (𝓡 3) M 1) (N : (x : M) → TangentSpace (𝓡 3) x),
      IsStripBook o T' ρ' δ' F' ∧ IsTurnedBook o T' ρ' H' ∧ IsParted L' ρ' H' F' i₀ i₁ ∧
      w ∈ openPage L' ρ' ∧ (∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      range (K 0) ⊆ openPage L' ρ' ∧
      (∀ j ≠ i₀, Disjoint (range (K 0)) (F' j '' (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F' i₀ p ∈ range (K 0) ↔ p.1 = 1 / 2) ∧
      (∀ x ∈ range (K 0),
        0 < (conj (ρ' x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x (N x))).im) ∧
      IsNullField K N := by
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_pageTurn hB.isOpenBook.1 hB.apply_tube
  have hT : IsTurnedBook o T ρ H := ⟨fun x hx => (hB.isOpenBook.1 x hx).1,
    fun x hx => (hB.isOpenBook.1 x hx).2.1, hB.preservesOrientation, hB.apply_tube, h1, h2, h3, h4⟩
  obtain ⟨j, t₀, σ, hσ, hσ1, hF⟩ := hB.exists_roundMap_ne
  obtain ⟨n', L', T', ρ', H', e, a, b, h⟩ := hT.exists_isPairBook j t₀ hσ hσ1
  obtain ⟨g, hd, hg⟩ := hB.exists_isOfType
  obtain ⟨r, δ₁, f, hf⟩ := h.exists_isPairStrip hσ hσ1
  have hP : IsPreconnected (openPage L ρ) := by
    simpa [openPage] using
      (isPathConnected_page hB.pos hB.isOpenBook.1 hB.apply_tube (-1)).isConnected.isPreconnected
  obtain ⟨ε, δ₂, q, hq⟩ := h.exists_isRadialStrip hT hσ hσ1 hP
  obtain ⟨μ, ν, δ', hμ, hμ1, hν, hν1, hB'⟩ :=
    h.exists_isStripBook hB hT hσ hσ1 hF hf hq (h.isOfType hT hσ hσ1 hB.pos hg) hd
  have hF' : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ θ, |ζ.re| ≤ 36 → -40 ≤ ζ.im →
      ζ.im ≤ 36 → roundMap T j t₀ σ ζ θ ≠ F i (p.1, ν * p.2) := fun i p hp =>
    hF i _ ⟨hp.1, by nlinarith [hp.2.1, hp.2.2], by nlinarith [hp.2.1, hp.2.2]⟩
  obtain ⟨w, K, N, hw, -, hK, hwF, hKF, hK1, hN, hNK⟩ := h.exists_knot hT hσ hσ1 hf hq hμ hμ1 hF'
  exact ⟨n', d + 2, L', T', ρ', δ', _, H', 1, 0, w, K, N, hB', h.isTurnedBook,
    h.isParted hT hσ hσ1 hf hq hμ hμ1 hF', hw, hwF, hK, hKF, hK1, hN, hNK⟩

end FurtherProofs.ContactClass

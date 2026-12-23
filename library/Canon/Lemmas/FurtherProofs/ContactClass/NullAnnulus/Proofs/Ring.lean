/-
Rings about knots in a page of an open book that bound discs off themselves.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.RingKnot
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.Proofs.RingTube

/-!
# Rings about null knots of a page

A null knot of a page of an open book that crosses the strips once can be moved in the page so that
it has a tube adapted to the strip it crosses, through a given point off the strips.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_isPageRing`: the tube.
-/

open Set FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- **Rings about null knots.**  If a knot in the page crosses the strips once, in the middle of the
strip `F i`, and some field that turns the pages forward is a null field of it, then a ring of the
page crosses this strip at any value of its first coordinate and runs through any given point of the
page off the strips. -/
theorem IsStripBook.exists_isPageRing (h : IsStripBook o T ρ δ F) {w : M} (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) {K : Knot.Link (𝓡 3) M 1}
    (hK : range (K 0) ⊆ openPage L ρ) {i : Fin d}
    (hi : ∀ j ≠ i, Disjoint (range (K 0)) (F j '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hKF : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ range (K 0) ↔ p.1 = 1 / 2)
    {N : (x : M) → TangentSpace (𝓡 3) x}
    (hN : ∀ x ∈ range (K 0),
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (N x))).im)
    (hNK : IsNullField K N) {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ Λ, IsPageRing o L ρ F i s₀ Λ ∧ Λ (π, 0) = w := by
  obtain ⟨K', ⟨hK', N', hN', hNK'⟩, hw', hstrip, hmem⟩ :=
    h.exists_ringKnot hw hwF ⟨hK, N, hN, hNK⟩ hi hKF hs
  obtain ⟨Λ, hΛ, h0⟩ := h.exists_isPageRing_of_curve hK' hs hstrip hmem hN' hNK'
  exact ⟨Λ, hΛ, (h0 π).trans hw'⟩

end FurtherProofs.ContactClass

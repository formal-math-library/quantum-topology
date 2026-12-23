/-
Isotopy classes of vertical arcs.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc

/-!
# Isotopy classes of vertical arcs

The isotopy classes of vertical arcs are the same whether tangles are framed curves or bands.

## Main result

* `Published2.Links.StatedTangle.exists_isIsotopic_isVerticalArc_iff`
-/

open Canon Canon.Skein Skein
open scoped Manifold

namespace Published2.Links.StatedTangle

/-- **Isotopy classes of vertical arcs.**  Let the bands of an official tangle `T` run along the
framed curves of a stated tangle `α` up to isotopy.  Then `α` is isotopic to a vertical arc in the
sense of the proofs exactly when `T` is isotopic to an official vertical arc. -/
theorem exists_isIsotopic_isVerticalArc_iff {S : MarkedSurface}
    (o : ManifoldOrientation (𝓡∂ 2) S.punctured) {α : Canon.Skein.StatedTangle S.punctured}
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (h : Represents α T) :
    (∃ β, α.IsIsotopic β ∧ β.toTangle.IsVerticalArc) ↔
      ∃ T', StatedTangle.IsotopicB T T' ∧ ∃ p₁ p₂ ε₁ ε₂, T'.IsVerticalArc p₁ p₂ ε₁ ε₂ := by
  constructor
  · rintro ⟨β, hβ, hv⟩
    obtain ⟨T', hT', hv'⟩ := exists_isBandsOf_isVerticalArc hv (Fin.cast hv.2.1.symm 0)
    exact ⟨T', (h.isIsotopic_iff o hT'.represents).1 hβ, _, _, _, _, hv'⟩
  · rintro ⟨T', hT, p₁, p₂, ε₁, ε₂, hv⟩
    obtain ⟨β, -, hβ, hr, -⟩ := exists_represents_isVerticalArc hv
    exact ⟨β, (h.isIsotopic_iff o hr).2 hT, hβ⟩

end Published2.Links.StatedTangle

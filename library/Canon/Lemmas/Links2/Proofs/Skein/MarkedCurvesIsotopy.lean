/-
Isotopy of the framed curves of a marked surface is isotopy of the official links along them.
-/
import Canon.Bridge.Proofs.Skein.Marked.GoodParam
import Canon.Lemmas.Links2.Proofs.Skein.MarkedCurves

/-!
# Isotopy of the framed curves of a marked surface

Every system of framed curves of a marked surface `(F, B)` runs along the bands of an official link
of `(F, B)`, and is framed transversally to them.  Two systems of framed curves are isotopic exactly
if the links along them are isotopic.

## Main definitions and results

* `Published2.Links.MarkedCurves.IsAlong`: the framed curves run along the bands of the link.
* `Published2.Links.MarkedCurves.exists_isAlong`: a link along given curves.
* `Published2.Links.MarkedCurves.isIsotopic_iff`: the two notions of isotopy agree.
-/

open Canon Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedCurves

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The framed curves run along the bands of the link, one along each band, framed transversally to
the bands.  The bands enter the surface transversally. -/
def IsAlong (T : MarkedCurves F B) (L : MarkedLink (𝓡∂ 2) B) : Prop :=
  ∃ (c : Fin T.numLoops → ℝ × ℝ → F × ℝ) (a : Fin T.numArcs → ℝ × ℝ → F × ℝ),
    IsGoodParam B c a ∧ IsAxis B c a T.loop T.arc ∧ L.1 = bandSystemSet c a

variable [T2Space F] [CompactSpace F] (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)

include o hB

/-- Every system of framed curves runs along a link. -/
theorem exists_isAlong (T : MarkedCurves F B) : ∃ L, IsAlong T L := by
  obtain ⟨c, a, hg, hT, -⟩ := exists_goodParam o hB T
  exact ⟨⟨_, _, _, c, a, hg.1, rfl⟩, c, a, hg, hT, rfl⟩

/-- **Isotopy of framed curves.**  Two systems of framed curves of a compact oriented surface with
finitely many marked points are isotopic exactly if the official links along them are isotopic. -/
theorem isIsotopic_iff {T T' : MarkedCurves F B} {L L' : MarkedLink (𝓡∂ 2) B} (h : IsAlong T L)
    (h' : IsAlong T' L') :
    T.IsIsotopic T' ↔ Relation.EqvGen MarkedLink.IsotopicB L L' := by
  obtain ⟨c, a, hg, hT, hL⟩ := h
  obtain ⟨c', a', hg', hT', hL'⟩ := h'
  rw [MarkedCurves.IsIsotopic, ← Quot.eq, ← Quot.eq]
  change _ ↔ MarkedLinkClass.mk L = MarkedLinkClass.mk L'
  rw [← (classEquiv o hB).injective.eq_iff, classEquiv_mk o hB hg hL hT,
    classEquiv_mk o hB hg' hL' hT']

end Published2.Links.MarkedCurves

import Canon.Bridge.Proofs.TuraevViro.FigureEightBracket
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Links3.Proofs.Diagram.CommonDiagram

/-!
# The figure-eight knot

A link of period one is a figure eight (`Canon.Link.IsFigureEight`) when the standard code with
four crossings is one of its diagrams, with whatever direction. The official figure-eight knot
`Knot.figureEight` is an explicit curve of period `2π`. The links of the first kind are, up to the
change of parameter `t ↦ 2πt`, the knots isotopic to this curve.

## Main results

* `Published3.Links.FigureEight.isFigureEight_toPeriodOne_iff`: for knots of period `2π`.
* `Published3.Links.FigureEight.isFigureEight_toPeriodOne_iff_toSphere`: for their images in the
  3-sphere.
* `Published3.Links.FigureEight.isFigureEight_iff`: for all links of period one.
-/

noncomputable section

open scoped Manifold

namespace Published3.Links.FigureEight

/-- **The figure-eight knots agree.** The standard code with four crossings is a diagram of a knot
exactly when the knot is isotopic to the official figure-eight knot. -/
theorem isFigureEight_toPeriodOne_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOne.IsFigureEight ↔ K.IsotopicB Knot.figureEight := by
  refine ⟨fun h => ?_, fun h => Knot.isFigureEight_toPeriodOne.of_isIsotopicUnoriented
    (Knot.Link.isIsotopic_toPeriodOne h.symm).isIsotopicUnoriented⟩
  obtain ⟨σ, ε, h⟩ := Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1
    (CommonDiagram.isIsotopicUnoriented Knot.isFigureEight_toPeriodOne h)
  rw [Subsingleton.elim σ 1, Knot.Link.reindex_one] at h
  obtain rfl | rfl : ε = (fun _ => false) ∨ ε = fun _ => true := by
    rcases hb : ε 0 with _ | _
    · exact Or.inl (funext fun i => by rw [Subsingleton.elim i 0, hb])
    · exact Or.inr (funext fun i => by rw [Subsingleton.elim i 0, hb])
  · rw [Knot.Link.reorient_false] at h
    exact h.symm
  · exact (Knot.figureEight_isotopic_reverse.trans h).symm

/-- **The figure-eight knots agree in the 3-sphere.** The standard code with four crossings is a
diagram of a knot exactly when its image in the 3-sphere is the official figure-eight knot of the
3-sphere. -/
theorem isFigureEight_toPeriodOne_iff_toSphere
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOne.IsFigureEight ↔ K.toSphere.IsotopicB Knot.figureEight.toSphere :=
  isFigureEight_toPeriodOne_iff.trans Knot.Link.isotopic_toSphere_iff.symm

/-- **The figure-eight knots agree.** A link of period one has the standard code with four crossings
as a diagram exactly when it is a knot that, run with period `2π`, is isotopic to the official
figure-eight knot. -/
theorem isFigureEight_iff {L : Canon.Link} :
    L.IsFigureEight ↔ ∃ e : Fin 1 ≃ Fin L.numComponents,
      (Knot.Link.ofPeriodOne L e).IsotopicB Knot.figureEight := by
  constructor
  · intro h
    have hn : 1 = L.numComponents :=
      (CommonDiagram.isIsotopicUnoriented Knot.isFigureEight_toPeriodOne h).numComponents_eq
    obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := L
    obtain rfl : 1 = m := hn
    refine ⟨Equiv.refl _, isFigureEight_toPeriodOne_iff.1 ?_⟩
    rwa [Knot.Link.toPeriodOne_ofPeriodOne]
  · rintro ⟨e, h⟩
    obtain ⟨m, c, h₁, h₂, h₃, h₄⟩ := L
    obtain rfl : 1 = m := by simpa using Fintype.card_congr e
    rw [Subsingleton.elim e (Equiv.refl _)] at h
    have := isFigureEight_toPeriodOne_iff.2 h
    rwa [Knot.Link.toPeriodOne_ofPeriodOne] at this

end Published3.Links.FigureEight

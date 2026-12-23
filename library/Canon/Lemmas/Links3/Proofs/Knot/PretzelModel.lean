import Canon.Bridge.Proofs.Diagram.PretzelCode
import Canon.Knot.PretzelNegTwoThree
import Canon.Lemmas.SharedLemmasB.Proofs.PretzelKnot
import Canon.Lemmas.Knot.PretzelRibbon.Code
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.ModelBraid

/-!
# The model of the `(-2, 3, 2n + 1)` pretzel knot

`Canon.PretzelTwoThree.modelKnot n` is one smooth curve, which crosses a solid torus of the 3-sphere
in a chord.  `Knot.IsPretzelNegTwoThree n` is the property of having, up to isotopy, the pretzel
diagram of `(-2, 3, 2n + 1)`.

## Main result

* `Published3.Links.isPretzelNegTwoThree_iff_modelKnot`: the knots with the property are those
  isotopic to the model, directions aside.
* `Published3.Links.isPretzelNegTwoThree_modelKnot`: the model has the property.
-/

open scoped Manifold

namespace Published3.Links

/-- A knot of space is isotopic to the model knot, directions aside, exactly when its image in the
3-sphere is the `(-2, 3, 2n + 1)`-pretzel knot. -/
theorem isPretzelNegTwoThree_iff_modelKnot (n : ℤ)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Knot.IsPretzelNegTwoThree n K.toSphere ↔
      K.toPeriodOneKnot.1.IsIsotopicUnoriented (Canon.PretzelTwoThree.modelKnot n).1 := by
  refine (SharedLemmasB.PretzelKnots.isPretzel_iff _ K).symm.trans
    ⟨fun h => h.isIsotopicUnoriented_modelKnot, fun ⟨r, hr⟩ => ?_⟩
  have hfree : (Canon.pretzelDiagram [-2, 3, 2 * n + 1]).numFreeCircles = 0 := by
    have hn : 2 * n + 1 ≠ 0 := by omega
    exact (Diagram.isIso_pretzel_three_toUnoriented (by decide) (by decide) hn).1.symm.trans
      (Diagram.PretzelRow.pretzel_three_code (by decide) (by decide) hn).2.1
  exact ⟨_, Canon.PretzelTwoThree.closureDiagram_braidWord_isIso n hfree, r, _,
    hr.trans (Canon.PretzelTwoThree.isIsotopic_modelKnot_closedLink n),
    (Canon.PretzelTwoThree.braidWord n).isProjectionOf_closedLink⟩

/-- The model knot is the `(-2, 3, 2n + 1)`-pretzel knot. -/
theorem isPretzelNegTwoThree_modelKnot {n : ℤ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.toPeriodOneKnot = Canon.PretzelTwoThree.modelKnot n) :
    Knot.IsPretzelNegTwoThree n K.toSphere :=
  (isPretzelNegTwoThree_iff_modelKnot n K).2
    (h ▸ Canon.Link.isIsotopicUnoriented_refl _)

end Published3.Links

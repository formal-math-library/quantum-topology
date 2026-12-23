import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Published2.NormalSurface.Curve

/-!
# The curves of a pattern on a tetrahedron

The arcs of a pattern in the faces of a tetrahedron form closed curves. The proofs take the curve
through a point as a cycle of a permutation of the points on the tetrahedron, the official notion as
the set of the points that are joined to it by arcs. Both are the same set of points.

## Main results

* `Published2.Links.NormalPattern.isArc_iff`
* `Published2.Links.NormalPattern.curve_eq`
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- Two points are the ends of an arc of the pattern of arcs in a triangle exactly when the pattern
joins the one to the other there. -/
theorem isArc_iff {P : K.Pattern} {F : Finset V} {x y : Finset V × ℤ} :
    NormalSurface.IsArc (toArcPattern P) F x y ↔ P.IsIncidence F x ∧ P.partner F x = y := by
  rw [NormalSurface.IsArc]
  exact (and_congr isRimPoint_iff Iff.rfl).trans
    (and_congr_right fun hx => by rw [partner_toArcPattern hx])

/-- **Curves agree.** The curve of a pattern through a point of a tetrahedron has the same points on
the edges as the curve of its pattern of arcs. -/
theorem curve_eq (P : K.Pattern) {s : Finset V} (hs : s ∈ K.tets) (x : P.ptsIn s) :
    P.curve hs x = NormalSurface.curve (toArcPattern P) s x := by
  classical
  have hr : (fun a b : Finset V × ℤ => a ∈ P.pts ∧
      ∃ F ∈ K.triangles, F ⊆ s ∧ a.1 ⊆ F ∧ P.partner F a = b) =
      fun a b => ∃ F ⊆ s, NormalSurface.IsArc (toArcPattern P) F a b := by
    funext a b
    refine propext ⟨fun ⟨ha, F, hF, hFs, haF, he⟩ => ⟨F, hFs, isArc_iff.2 ⟨⟨hF, ha, haF⟩, he⟩⟩, ?_⟩
    rintro ⟨F, hFs, h⟩
    obtain ⟨⟨hF, ha, haF⟩, he⟩ := isArc_iff.1 h
    exact ⟨ha, F, hF, hFs, haF, he⟩
  ext y
  have hy : y ∈ P.ptsIn s ↔ y ∈ P.pts ∧ y.1 ⊆ s := mem_filter
  simp only [Pattern.mem_curve, NormalSurface.curve, mem_filter, Pattern.onSameCurve_iff_eqvGen, hr,
    exists_prop, hy, and_assoc]
  rfl

end Published2.Links.NormalPattern

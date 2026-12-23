import Canon.Lemmas.SharedLemmasB.Proofs.MarkedCurveDiagram
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceRealise
import Canon.Skein.Diagram.Cross

/-!
# Crossings of curve diagrams

The proofs number the arcs and the loops of a curve diagram together, and the official curve
diagrams number them apart. The crossings of a diagram are the same points. The proofs also build
diagrams from systems of pieces, whose double points become the crossings.

## Main results

* `Published2.Links.MarkedSurface.exists_curveDiagram_cross_eq`: every diagram of the proofs is an
  official diagram with the same curves and the same crossings.
* `Published2.Links.MarkedSurface.exists_curveDiagram_crossFinset_eq`: every finite system of pieces
  is an official diagram with the same points, and its crossings are the double points.
-/

open Set Canon.MarkedSurface
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- An official diagram with the curves of a diagram of the proofs has the same crossings. -/
theorem cross_eq_crossingPoints {D : Canon.MarkedSurface.CurveDiagram S}
    {D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked} {e : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D.numCurves}
    (he : ∀ c, D.isArc (e c) = c.isLeft) (hp : ∀ c, D'.path c = D.curve (e c)) :
    D'.cross = D.crossingPoints := by
  have hin : ∀ c, innerDomain (D.isArc (e c)) = interior (CurveDiagram.dom c) := by
    rintro (i | j) <;> rw [he]
    · exact interior_Icc.symm
    · exact interior_univ.symm
  have hopen : ∀ c, CurveDiagram.openDom c ⊆ innerDomain (D.isArc (e c)) := by
    rintro (i | j) <;> rw [he]
    · exact Subset.rfl
    · exact subset_univ _
  ext x
  constructor
  · rintro ⟨a, b, hab, ha, hb, hax, hbx⟩
    rw [hp] at hax hbx
    refine ⟨_, _, _, hopen _ ha, _, hopen _ hb, hax, hbx, fun h => hab (Prod.ext
      (e.injective h.1) (SharedLemmasB.eq_of_eq_add_int (SharedLemmasB.openDom_subset_Ico _ ha)
        (SharedLemmasB.openDom_subset_Ico _ hb) h.2))⟩
  · rintro ⟨i, j, s, hs, t, ht, rfl, hx, hne⟩
    obtain ⟨c, rfl⟩ := e.surjective i
    obtain ⟨d, rfl⟩ := e.surjective j
    rw [hin] at hs ht
    obtain ⟨u, hu, hus, n, hn⟩ := SharedLemmasB.exists_mem_openDom_add (D := D') hs
    obtain ⟨v, hv, hvt, m, hm⟩ := SharedLemmasB.exists_mem_openDom_add (D := D') ht
    refine ⟨(c, u), (d, v), fun h => hne ?_, hu, hv, hus.trans (congrFun (hp c) s),
      hvt.trans ((congrFun (hp d) t).trans hx)⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, m - n, by push_cast; linarith⟩

/-- **Crossings agree.** Every curve diagram of the proofs is an official curve diagram with the
same arcs and loops, numbered by `e`, and the points
`Canon.MarkedSurface.CurveDiagram.crossingPoints` are the official crossings. -/
theorem exists_curveDiagram_cross_eq (D : Canon.MarkedSurface.CurveDiagram S) :
    ∃ (D' : CurveDiagram (𝓡∂ 2) S.carrier S.marked) (e : Fin D'.nA ⊕ Fin D'.nL ≃ Fin D.numCurves),
      (∀ c, D.isArc (e c) = c.isLeft) ∧ (∀ c, D'.path c = D.curve (e c)) ∧
        D'.cross = D.crossingPoints := by
  obtain ⟨D', e, he, hp⟩ := SharedLemmasB.exists_curveDiagram D
  exact ⟨D', e, he, hp, cross_eq_crossingPoints he hp⟩

/-- **Double points are crossings.** Every finite system of pieces that fit together is an official
curve diagram with the same points, and the double points
`Canon.MarkedSurface.PieceData.doublePoints` of the system are the crossings of the diagram. -/
theorem exists_curveDiagram_crossFinset_eq {ι : Type} [Finite ι] {P : PieceData S ι}
    (hP : P.IsSystem) :
    ∃ D : CurveDiagram (𝓡∂ 2) S.carrier S.marked,
      D.support = P.image ∧ (D.crossFinset : Set S.carrier) = P.doublePoints := by
  obtain ⟨D, hD, hDP⟩ := hP.exists_diagram
  obtain ⟨D', e, he, hp, h⟩ := exists_curveDiagram_cross_eq D
  exact ⟨D', (SharedLemmasB.support_eq_image he hp).trans hD,
    (Finite.coe_toFinset _).trans (h.trans hDP)⟩

end Published2.Links.MarkedSurface

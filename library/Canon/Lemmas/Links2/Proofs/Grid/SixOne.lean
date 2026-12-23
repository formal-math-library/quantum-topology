/-
A grid diagram of the knot `6₁`.
-/
import Canon.Lemmas.Links2.Proofs.Grid.Presentation
import Canon.Lemmas.Links2.Proofs.Knot.SmallTwistKnots
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.Core

/-!
# A grid diagram of the knot `6₁`

The proofs describe the complement of the knot `6₁` from a grid diagram with nine columns,
`Canon.SixOne.Certificate.grid`.  Officially the knot `6₁` is the twist knot with an alternating
diagram of six crossings, or its mirror image.

## Main results

* `Published2.Links.SixOne.isSixOne_of_presents`: the knot of the grid diagram is officially `6₁`.
* `Published2.Links.SixOne.exists_presents`: the grid diagram presents a knot.
-/

open scoped Manifold

namespace Published2.Links.SixOne

open Canon Canon.SixOne Canon.SixOne.Certificate GridCromwell

/-- The grid diagram has one component. -/
theorem component_eq (i : Fin 9) : grid.component i = grid.component 0 := by
  have h : ∀ i : Fin 9, ∃ k : Fin 9, (grid.componentPerm ^ (k : ℕ)) i = 0 := by decide +kernel
  obtain ⟨k, hk⟩ := h i
  exact Quotient.sound ⟨k, by simpa using hk⟩

/-- **The grid diagram presents the knot `6₁`**: every knot of the 3-sphere that has a grid
presentation by the grid diagram of the proofs is officially the knot `6₁`. -/
theorem isSixOne_of_presents
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : (toDiagram grid).Presents K) : Knot.IsSixOne K := by
  obtain ⟨start, L, hL, hiso⟩ := h
  obtain ⟨e, -, he⟩ := (presentsNumbered_iff grid (fun _ => 0) L).1
    ⟨start, ⟨L, hL, .refl _⟩, fun i => by
      obtain ⟨k, hk⟩ := hL.1.2 ((toDiagram grid).comp i)
      rw [← hk, Subsingleton.elim k 0]
      rfl⟩
  obtain ⟨κ, hκ⟩ := GridDiagram.exists_isSmallTilt
  obtain ⟨B, e', hB, hLB⟩ := grid.exists_link_annularCurve he hκ
  have hw : word.closureDiagram.Represents L.toPeriodOne :=
    closureDiagram_grid ▸ (grid.represents_closureWord hB hκ).of_isIsotopic hLB.symm
  obtain ⟨L', hL'⟩ := LinkDiagram.IsPlanar.exists_represents twistCode_isPlanar
  have ht := hL'.of_isIsotopic (twistCode_reidemeisterEquiv.isIsotopic_of_represents hL' hw)
  have hS : Knot.IsSixOne L.toSphere := SmallTwistKnots.isSixOne_iff.1
    (.inl (.of_linkDiagram ht doubleTwistDiagram_isIso_twistCode.symm))
  exact hS.imp (fun ⟨o, J, hJ, hd⟩ => ⟨o, J, hiso.symm.trans hJ, hd⟩)
    fun ⟨o, J, hJ, hd⟩ => ⟨o, J, hiso.symm.trans hJ, hd⟩

/-- The grid diagram of the proofs presents a knot. -/
theorem exists_presents : ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    (toDiagram grid).Presents K := by
  let e : grid.Component ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => grid.component 0
      left_inv := fun c => by
        induction c using Quotient.ind with | _ i => exact (component_eq i).symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  obtain ⟨L, h⟩ := presentsAt_curveLink grid e
  exact ⟨_, _, L, h⟩

end Published2.Links.SixOne

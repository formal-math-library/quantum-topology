/-
The linking number read from a diagram is the linking number of the link.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar

/-!
# Linking numbers of diagrams and of links

`Canon.LinkDiagram.linkingNumber` is half the sum of the signs of the crossings between two
components of a diagram, given by a code.  The official `Knot.Link.linkingNumber` is the linking
number of two components of a smooth link of `ℝ³`.  The two agree for every diagram of the link.
The codes that are diagrams of links are the planar ones; a virtual code can have a linking number
that is not an integer, so for it there is nothing to compare.

## Main results

* `Published3.Links.Visits.exists_linkingNumber_eq`: for a diagram drawn on the link itself, with
  each strand on its own component.
* `Published3.Links.Represents.exists_linkingNumber_eq`: for every diagram of the link.
* `Published3.Links.isPlanar_iff_exists_represents`: the codes that are diagrams of links.
* `Published3.Links.exists_linkingNumber_eq_half`: a virtual code with linking number `1 / 2`.
-/

noncomputable section

open scoped Manifold

namespace Published3.Links

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Canon.LinkDiagram}

/-- Twice the linking number of two components of a diagram is their entry of the doubled linking
matrix. -/
theorem two_mul_linkingNumber_eq {x y : D.Component} (h : x ≠ y) :
    2 * D.linkingNumber h = D.doubledLinkingMatrix x y := by
  have hc : ∀ c, D.sign c * ((if D.componentAt (c, true) = x ∧ D.componentAt (c, false) = y then 1
      else 0) + if D.componentAt (c, true) = y ∧ D.componentAt (c, false) = x then 1 else 0) =
      if D.componentAt (c, true) = x ∧ D.componentAt (c, false) = y ∨
        D.componentAt (c, true) = y ∧ D.componentAt (c, false) = x then D.sign c else 0 := by
    intro c
    by_cases h₁ : D.componentAt (c, true) = x ∧ D.componentAt (c, false) = y
    · rw [if_pos h₁, if_pos (Or.inl h₁), if_neg fun h₂ => h (h₁.1.symm.trans h₂.1), add_zero,
        mul_one]
    · simp [h₁]
  rw [Canon.LinkDiagram.linkingNumber, mul_div_cancel₀ _ two_ne_zero,
    Canon.LinkDiagram.doubledLinkingMatrix, Finset.sum_congr rfl fun c _ => hc c,
    Canon.LinkDiagram.mixedCrossings, Finset.sum_filter]

/-- **Linking numbers of a diagram drawn on a link.**  The components of a diagram `D` drawn on the
link `L` are matched with those of `L` so that each strand lies on its own component and the linking
numbers agree. -/
theorem Visits.exists_linkingNumber_eq (V : D.Visits L.toPeriodOne) :
    ∃ κ : D.Component ≃ Fin n, (∀ v, κ (D.componentAt v) = (V.strand v).1) ∧
      ∀ x y (h : x ≠ y), D.linkingNumber h = L.linkingNumber (κ x) (κ y) := by
  obtain ⟨κ, hκ⟩ := V.exists_componentEquiv
  refine ⟨κ, hκ, fun x y h => mul_left_cancel₀ (two_ne_zero (α := ℚ)) ?_⟩
  have hne := κ.injective.ne h
  have e : (L.toPeriodOne.blackboard V.generic.immersed).linkingMatrix (κ x) (κ y) =
      L.linkingNumber (κ x) (κ y) := (dif_neg hne).trans (Knot.Link.linkingNumber_toPeriodOne L hne)
  rw [two_mul_linkingNumber_eq h, V.doubledLinkingMatrix_eq κ hκ x y, e]
  push_cast
  rfl

/-- **Linking numbers of a diagram of a link.**  The components of a diagram `D` of the link `L` of
`ℝ³` are matched with those of `L` so that the linking number read from the diagram is the linking
number of the components. -/
theorem Represents.exists_linkingNumber_eq (hD : D.Represents L.toPeriodOne) :
    ∃ κ : D.Component ≃ Fin n,
      ∀ x y (h : x ≠ y), D.linkingNumber h = L.linkingNumber (κ x) (κ y) := by
  obtain ⟨M, hM, hp⟩ := hD
  obtain ⟨(e : Fin n ≃ Fin M.numComponents), he⟩ := hM.exists_linkingNumber_eq
  have hMe := Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨V⟩ := hp.nonempty_visits
  rw [← hMe] at V
  obtain ⟨κ, -, hκ⟩ := Visits.exists_linkingNumber_eq V
  refine ⟨κ.trans e.symm, fun x y h => (hκ x y h).trans (congrArg _ ?_)⟩
  obtain ⟨a, ha⟩ := e.surjective (κ x)
  obtain ⟨b, hb⟩ := e.surjective (κ y)
  have hab : a ≠ b := fun hab => h (κ.injective (by rw [← ha, ← hb, hab]))
  rw [Equiv.trans_apply, Equiv.trans_apply, ← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply,
    Knot.Link.linkingNumber_ofPeriodOne M (Equiv.refl _) (e.injective.ne hab),
    ← Knot.Link.linkingNumber_toPeriodOne L hab]
  exact he a b hab

/-- **Planar codes.**  A code is a diagram of a link of `ℝ³` exactly when it is planar, so these are
the codes for which there is a linking number of a link to compare. -/
theorem isPlanar_iff_exists_represents :
    D.IsPlanar ↔ ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      D.Represents L.toPeriodOne := by
  refine ⟨fun hD => ?_, fun ⟨_, _, hL⟩ => hL.isPlanar⟩
  obtain ⟨M, hM⟩ := Canon.LinkDiagram.IsPlanar.exists_represents hD
  rw [← Knot.Link.toPeriodOne_ofPeriodOne M] at hM
  exact ⟨_, _, hM⟩

/-- The virtual Hopf link: two circles and one crossing, at which one passes over the other. -/
private def virtualHopf : Canon.LinkDiagram where
  numCrossings := 1
  numFreeCircles := 0
  edge := (Equiv.refl _).prodCongr (Equiv.addRight 2)
  edge_edge x := by revert x; decide
  edge_ne x := by revert x; decide
  isPositive _ := true
  edge_outgoing x := by revert x; decide

/-- **Virtual codes.**  The two circles of the virtual Hopf link have linking number `1 / 2`, which
no two components of a link of `ℝ³` have. -/
theorem exists_linkingNumber_eq_half :
    ∃ (D : Canon.LinkDiagram) (x y : D.Component) (h : x ≠ y), D.linkingNumber h = 1 / 2 := by
  have h : ∑ c ∈ virtualHopf.mixedCrossings (virtualHopf.componentAt ((0 : Fin 1), true))
      (virtualHopf.componentAt ((0 : Fin 1), false)), virtualHopf.sign c = 1 := by decide
  exact ⟨virtualHopf, virtualHopf.componentAt ((0 : Fin 1), true),
    virtualHopf.componentAt ((0 : Fin 1), false), by decide,
    by rw [Canon.LinkDiagram.linkingNumber, h, Int.cast_one]⟩

end Published3.Links

end

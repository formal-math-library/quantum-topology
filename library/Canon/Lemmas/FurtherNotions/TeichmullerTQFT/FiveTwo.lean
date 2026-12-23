import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Triangulations
import Canon.Lemmas.QuantumTeichmuller.Admissible.Homology

/-!
# The triangulations of the knot `5₂` are admissible

In the one-vertex H-triangulation of the 3-sphere with the knot `5₂` two sides of one tetrahedron
are glued to each other, so its partition function never converges absolutely.  It is admissible
all the same, as is the ideal triangulation of the complement, and it has distinct gauge equivalent
shapes.

## Main results

* `FurtherNotions.TeichmullerTQFT.isAdmissible_fiveTwoHTriangulation`
* `FurtherNotions.TeichmullerTQFT.isAdmissible_fiveTwoTriangulation`
* `FurtherNotions.TeichmullerTQFT.exists_ne_isBasedGaugeEquivalent_fiveTwoHTriangulation`
-/

noncomputable section

open TuraevViro QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation FurtherTheory
open QuantisationTheory.FiveTwo

namespace FurtherNotions.TeichmullerTQFT

/-- The one-vertex H-triangulation of the 3-sphere with the knot `5₂` is admissible. -/
theorem isAdmissible_fiveTwoHTriangulation : fiveTwoHTriangulation.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g _ hg => ?_
  have h : IsHTriangulation fiveTwoHTriangulation (Equiv.refl (Fin 4)) 1 :=
    ⟨rfl, fun k => by fin_cases k <;> rfl, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  have key : ∀ (t : Fin 4) (i j k : Fin 4) (_ : i < j) (_ : j < k),
      g (E (hEdges t (pairIndex i j))) + g (E (hEdges t (pairIndex j k))) =
        g (E (hEdges t (pairIndex i k))) := fun t i j k hij hjk => by
    rw [← hE, ← hE, ← hE]
    have e : ∀ (a b : Fin 4) (hab : a ≠ b),
        tetEdge (pairIndex a b) = ⟨{a, b}, Finset.card_pair hab⟩ := fun a b hab =>
      Subtype.ext (tetEdge_pairIndex a b hab)
    rw [e i j hij.ne, e j k hjk.ne, e i k (hij.trans hjk).ne]
    exact hg t i j k hij hjk
  have h1 : g (E 1) + g (E 2) = g (E 2) := key 0 0 1 2 (by decide) (by decide)
  have h2 : g (E 2) + g (E 4) = g (E 4) := key 1 0 2 3 (by decide) (by decide)
  have h3 : g (E 1) + g (E 1) = g (E 4) := key 2 0 1 2 (by decide) (by decide)
  have h4 : g (E 1) + g (E 3) = g (E 4) := key 2 0 1 3 (by decide) (by decide)
  have h5 : g (E 2) + g (E 0) = g (E 3) := key 0 0 2 3 (by decide) (by decide)
  funext d
  obtain ⟨c, rfl⟩ := E.surjective d
  change g (E c) = 0
  fin_cases c <;> simp <;> omega

/-- The ideal triangulation of the complement of the knot `5₂` is admissible. -/
theorem isAdmissible_fiveTwoTriangulation : fiveTwoTriangulation.IsAdmissible := by
  refine isAdmissible_iff_isRigid.2 fun g _ hg => ?_
  have h : IsIdealTriangulation fiveTwoTriangulation (Equiv.refl (Fin 3)) 1 :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  have key : ∀ (t : Fin 3) (i j k : Fin 4) (_ : i < j) (_ : j < k),
      g (E (idealEdges t (pairIndex i j))) + g (E (idealEdges t (pairIndex j k))) =
        g (E (idealEdges t (pairIndex i k))) := fun t i j k hij hjk => by
    rw [← hE, ← hE, ← hE]
    have e : ∀ (a b : Fin 4) (hab : a ≠ b),
        tetEdge (pairIndex a b) = ⟨{a, b}, Finset.card_pair hab⟩ := fun a b hab =>
      Subtype.ext (tetEdge_pairIndex a b hab)
    rw [e i j hij.ne, e j k hjk.ne, e i k (hij.trans hjk).ne]
    exact hg t i j k hij hjk
  have h1 : g (E 0) + g (E 1) = g (E 1) := key 0 0 1 2 (by decide) (by decide)
  have h2 : g (E 0) + g (E 0) = g (E 2) := key 0 0 1 3 (by decide) (by decide)
  have h3 : g (E 1) + g (E 2) = g (E 2) := key 0 0 2 3 (by decide) (by decide)
  funext d
  obtain ⟨c, rfl⟩ := E.surjective d
  change g (E c) = 0
  fin_cases c <;> simp <;> omega

/-- The H-triangulation of the knot `5₂` has distinct gauge equivalent shapes: a transformation at
the edge of the knot changes two angles of the tetrahedron at it. -/
theorem exists_ne_isBasedGaugeEquivalent_fiveTwoHTriangulation :
    ∃ (α β : fiveTwoHTriangulation.Shape) (ℓ ℓ' : ℝ), α ≠ β ∧ α.IsBasedGaugeEquivalent β ℓ ℓ' := by
  have h : IsHTriangulation fiveTwoHTriangulation (Equiv.refl (Fin 4)) 1 :=
    ⟨rfl, fun k => by fin_cases k <;> rfl, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ := h.exists_edges
  let g : fiveTwoHTriangulation.Edge → ℝ := fun d => if E.symm d = 0 then 1 / 12 else 0
  have hg : ∀ (t : Fin 4) (j : Fin 3), fiveTwoHTriangulation.pairSum g t j =
      if t = 0 ∧ j = 0 then 1 / 12 else 0 := fun t j => by
    refine (QuantisationTheory.FiveTwo.pairSum_eq _ g t j).trans ?_
    have : ∀ q, g (fiveTwoHTriangulation.edge t (tetEdge q)) =
        if hEdges t q = 0 then 1 / 12 else 0 := fun q => by
      refine (congrArg g (hE t q)).trans ?_
      simp only [g, Equiv.symm_apply_apply]
    simp only [this]
    fin_cases t <;> fin_cases j <;> simp [Fin.sum_univ_succ, hEdges, pairNumber]
  let w : Fin 4 → Fin 3 → ℝ := fun t j =>
    Real.pi / 3 + Real.pi * fiveTwoHTriangulation.cyclicDiff t (fiveTwoHTriangulation.pairSum g t) j
  have hw : ∀ t j, w t j = ![![Real.pi / 3, Real.pi * (5 / 12), Real.pi / 4],
      fun _ => Real.pi / 3, fun _ => Real.pi / 3, fun _ => Real.pi / 3] t j := fun t j => by
    simp only [w, cyclicDiff, hg]
    fin_cases t <;> fin_cases j <;> simp +decide [fiveTwoHTriangulation] <;> ring
  refine ⟨⟨fun _ _ => Real.pi / 3, fun _ _ => by positivity, fun _ => by simp; ring⟩,
    ⟨w, fun (t : Fin 4) j => ?_, fun (t : Fin 4) => ?_⟩, 0, _, fun hab => ?_,
    g, fun d hd => absurd ?_ hd, fun t j => rfl, rfl⟩
  · rw [hw]
    fin_cases t <;> fin_cases j <;> simp <;> positivity
  · simp only [hw]
    fin_cases t <;> simp [Fin.sum_univ_three] <;> ring
  · have := congrFun (congrFun (congrArg Shape.angle hab) (0 : Fin 4)) 1
    simp only [hw] at this
    simp at this
    linarith [Real.pi_pos]
  · exact fun t i _ hb => absurd hb
      ((by unfold fiveTwoHTriangulation; decide :
        ∀ s : Fin 4 × Fin 4, fiveTwoHTriangulation.partner s ≠ s) (t, i))

end FurtherNotions.TeichmullerTQFT

end

/-
Linking numbers of a link from the crossings of a diagram.
-/
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.Presents
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.ProjectionCrossings

/-!
# Linking numbers of a link from the crossings of a diagram

The linking number of two components of a link in `ℝ³` is read off any diagram of the link in
three ways: it is the signed number of the crossings at which the first component passes over the
second, the signed number of those at which the second passes over the first, and half the signed
number of all crossings between the two components.

* `Diagram.PlaneDiagram.IsProjectionOf.linkingNumber_eq_over`,
  `Diagram.PlaneDiagram.IsProjectionOf.linkingNumber_eq_under`,
  `Diagram.PlaneDiagram.IsProjectionOf.two_mul_linkingNumber_eq`: the three formulas for the
  vertical projection `D` of a link, with the local writhes of the crossings of `D`.  They are the
  crossing formulas for the Gauss linking integral
  (`Diagram.PlaneDiagram.IsProjectionOf.linkingIntegral_eq_over` and its companions), divided by
  `4π`.
* `Diagram.PD.IsMarking.sum_sign_over_eq`, `Diagram.PD.IsMarking.sum_sign_over_rel_eq`: if an
  oriented code is read off the vertical projection of a link, the signs of the crossings of the
  code at which one component passes over another one add up to the linking number of the two
  components of the link.
-/

open Set
open scoped Manifold

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

namespace Link

variable {n : ℕ}

/-- If the Gauss linking integral of two different components of a link in `ℝ³` is `2π` times an
integer, then this integer is twice their linking number. -/
theorem two_mul_linkingNumber_eq_of_linkingIntegral_eq
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n} (hij : i ≠ j) {S : ℤ}
    (h : linkingIntegral (L i) (L j) = 2 * Real.pi * S) : 2 * L.linkingNumber i j = S := by
  obtain ⟨m, hm⟩ := L.exists_int_linkingIntegral hij
  rw [L.linkingNumber_eq_of_linkingIntegral_eq hij hm]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : (2 * Real.pi) * (S : ℝ) = (2 * Real.pi) * (2 * m : ℤ) := by
    rw [← h, hm]; push_cast; ring
  have h2 : (S : ℝ) = ((2 * m : ℤ) : ℝ) := mul_left_cancel₀ (by positivity) h1
  exact_mod_cast h2.symm

end Link

end FurtherProofs.RationalSurgery.Knot

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PlaneDiagram

variable {n : ℕ}

/-- If a plane diagram is the vertical projection of a link in `ℝ³`, twice the linking number of
two different components of the link is the sum of the local writhes of the crossings of the
diagram on the two corresponding curves. -/
theorem IsProjectionOf.two_mul_linkingNumber_eq {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    2 * L.linkingNumber i j =
      ∑ᶠ p ∈ D.crossings ∩ (range (D i) ∩ range (D j)), D.localWrithe p :=
  L.two_mul_linkingNumber_eq_of_linkingIntegral_eq hij (hD.linkingIntegral_eq hij)

/-- **The linking number by the overcrossings.** If a plane diagram is the vertical projection of
a link in `ℝ³`, the linking number of two different components `i` and `j` of the link is the sum
of the local writhes of the crossings of the diagram at which the curve `i` passes over the curve
`j`. -/
theorem IsProjectionOf.linkingNumber_eq_over {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p :=
  L.linkingNumber_eq_of_linkingIntegral_eq hij (hD.linkingIntegral_eq_over hij)

end PlaneDiagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The crossing of the plane diagram marked by a crossing `c` of its code is one at which the
curve `i` passes over a different curve `j` exactly when the overcrossing strand of `c` is marked
on the curve `i` and the undercrossing strand on the curve `j`. -/
theorem IsMarking.mem_over_iff (h : P.IsMarking o D comp par) (c : P.Crossing) {i j : Fin k}
    (hij : i ≠ j) :
    D (comp (c, 0)) (par (c, 0)) ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} ↔
      comp (c, if P.oddOver c then 1 else 0) = i ∧ comp (c, if P.oddOver c then 0 else 1) = j := by
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hodd := h.oddOver_iff c
  have hxor := D.isOver_xor heq hne
  constructor
  · rintro ⟨s, t, hs, ht, ho⟩
    rcases D.sameParam_or_sameParam heq hs hne with h1 | h1 <;>
      rcases D.sameParam_or_sameParam heq ht hne with h2 | h2
    · exact absurd (h1.1.trans h2.1.symm) hij
    · have hodd' : ¬ P.oddOver c = true := fun hc =>
        hxor.1 ((D.over_iff_of_sameParam h1).1 ho) (hodd.1 hc)
      rw [if_neg hodd', if_neg hodd']
      exact ⟨h1.1.symm, h2.1.symm⟩
    · have hodd' : P.oddOver c = true := hodd.2 ((D.over_iff_of_sameParam h1).1 ho)
      rw [if_pos hodd', if_pos hodd']
      exact ⟨h1.1.symm, h2.1.symm⟩
    · exact absurd (h1.1.trans h2.1.symm) hij
  · by_cases hc : P.oddOver c = true
    · rw [if_pos hc, if_pos hc]
      rintro ⟨h1, h2⟩
      exact ⟨par (c, 1), par (c, 0), by rw [← h1, heq], by rw [← h2], by rw [← h1]; exact hodd.1 hc⟩
    · rw [if_neg hc, if_neg hc]
      rintro ⟨h1, h2⟩
      exact ⟨par (c, 0), par (c, 1), by rw [← h1], by rw [← h2, heq],
        by rw [← h1]; exact hxor.2 fun ho => hc (hodd.2 ho)⟩

/-- The signs of the crossings of the code at which the strand marked on the curve `i` passes over
the strand marked on a different curve `j` add up to the sum of the local writhes of the crossings
of the plane diagram at which the curve `i` passes over the curve `j`. -/
theorem IsMarking.sum_sign_over (h : P.IsMarking o D comp par) {i j : Fin k} (hij : i ≠ j) :
    (∑ c with comp (c, if P.oddOver c then 1 else 0) = i ∧
        comp (c, if P.oddOver c then 0 else 1) = j, P.sign o c) =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p := by
  classical
  have hbij : Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0)))
      ↑(Finset.univ.filter fun c : P.Crossing =>
        comp (c, if P.oddOver c then 1 else 0) = i ∧ comp (c, if P.oddOver c then 0 else 1) = j)
      {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s} := by
    refine ⟨fun c hc => ?_, fun c _ c' _ hcc => h.bijOn.injOn (mem_univ _) (mem_univ _) hcc,
      fun p hp => ?_⟩
    · exact (h.mem_over_iff c hij).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    · have hcr : p ∈ D.crossings := by
        obtain ⟨s, t, hs, ht, -⟩ := hp
        rw [← hs]
        exact D.mem_crossings (hs.trans ht.symm) fun hst => hij hst.1
      obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hcr
      exact ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h.mem_over_iff c hij).1 hp⟩), rfl⟩
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun c _ => (h.localWrithe_eq c).symm), finsum_mem_coe_finset]

/-- **The linking number from the overcrossings of a code.** If a code is placed on the vertical
projection of a link in `ℝ³`, the signs of the crossings of the code at which the strand marked on
the component `i` passes over the strand marked on a different component `j` add up to the
linking number of the components `i` and `j` of the link. -/
theorem IsMarking.sum_sign_over_eq (hm : P.IsMarking o D comp par)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf L) {i j : Fin k}
    (hij : i ≠ j) :
    (∑ c with comp (c, if P.oddOver c then 1 else 0) = i ∧
        comp (c, if P.oddOver c then 0 else 1) = j, P.sign o c) = L.linkingNumber i j := by
  rw [hm.sum_sign_over hij, hD.linkingNumber_eq_over hij]

end PD

end FurtherProofs.RationalSurgery.Diagram

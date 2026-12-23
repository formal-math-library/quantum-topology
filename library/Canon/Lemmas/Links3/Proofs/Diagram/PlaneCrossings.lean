import Canon.Diagram.CrossingSign
import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# The two kinds of plane diagrams and their crossings

A plane diagram `Diagram.PlaneDiagram n` has `n` components, which are curves of period `2π` in the
Euclidean plane.  A plane diagram `Canon.PlaneDiagram` has curves of period one in `ℝ × ℝ`, and the
number of its components is part of it.  `SharedLemmasB.PlaneDiagram.ofPeriodOne` reads the second
kind as the first, by a change of the parameter and of the coordinates of the plane.

## Main results

* `bijective_ofPeriodOne`: the diagrams are the same.
* `isKnotDiagram_iff`: the knot diagrams are the diagrams with `n = 1`.
* `crossings_ofPeriodOne`, `numCrossings_eq`: the crossings and their number are the same.
* `isPositiveCrossing_iff`: the positive crossings are those of sign `1`.
-/

open Real
open SharedLemmasB.PlaneDiagram

namespace Published3.Links.PlaneCrossings

/-- **The two kinds of plane diagrams agree**: reading a diagram of period one with period `2π` is a
bijection onto the plane diagrams with any number of components. -/
theorem bijective_ofPeriodOne : Function.Bijective fun D : Canon.PlaneDiagram =>
    (⟨D.numComponents, ofPeriodOne D⟩ : Σ n, Diagram.PlaneDiagram n) :=
  equivPeriodOne.symm.bijective

/-- **Knot diagrams agree**: a diagram of period one is a knot diagram exactly when it is a diagram
`Diagram.PlaneDiagram 1` read with period one. -/
theorem isKnotDiagram_iff (D : Canon.PlaneDiagram) :
    D.IsKnotDiagram ↔ ∃ D' : Diagram.PlaneDiagram 1, toPeriodOne D' = D := by
  constructor
  · intro h
    have e : toPeriodOne (ofPeriodOne D) = D := equivPeriodOne.apply_symm_apply D
    have h : D.numComponents = 1 := h
    rw [← e]
    generalize ofPeriodOne D = D'
    revert D'
    rw [h]
    exact fun D' => ⟨D', rfl⟩
  · rintro ⟨D', rfl⟩
    rfl

variable (D : Canon.PlaneDiagram)

/-- **The crossings agree**: the crossings of a diagram of period one are those of the diagram read
with period `2π`. -/
theorem crossings_ofPeriodOne :
    (ofPeriodOne D).crossings = coordPair.symm '' D.crossings := by
  have e : toPeriodOne (ofPeriodOne D) = D := equivPeriodOne.apply_symm_apply D
  conv_rhs => rw [← e, crossings_toPeriodOne, ← Set.image_comp]
  simp

/-- **The numbers of crossings agree.** -/
theorem numCrossings_eq : D.numCrossings = (ofPeriodOne D).crossingNumber := by
  rw [← numCrossings_toPeriodOne]
  exact congrArg Canon.PlaneDiagram.numCrossings (equivPeriodOne.apply_symm_apply D).symm

/-- A double point of a diagram of period one is a crossing of the diagram read with period `2π`. -/
theorem mem_crossings_ofPeriodOne {p q : Fin D.numComponents × ℝ}
    (h : D.curve p.1 p.2 = D.curve q.1 q.2) (hpq : ¬ Canon.SameParam p q) :
    coordPair.symm (D.curve p.1 p.2) ∈ (ofPeriodOne D).crossings := by
  rw [crossings_ofPeriodOne]
  exact Set.mem_image_of_mem _ ⟨p, q, rfl, h.symm, hpq⟩

/-- The sign of a crossing of a diagram is `1` exactly when the velocity of the upper branch
followed by that of the lower branch is a positively oriented pair. -/
theorem crossingSign_eq_one_iff {n : ℕ} (D : Diagram.PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ Diagram.SameParam i j s t) (ho : D.IsOver i s)
    (c : D.crossings) (hc : D i s = c) :
    D.crossingSign c = 1 ↔ 0 < Diagram.planeDet (deriv (D i) s) (deriv (D j) t) := by
  obtain ⟨_, hm⟩ := c
  subst hc
  have hu : ¬ D.IsOver j t := (D.isOver_xor h hne).1 ho
  unfold Diagram.PlaneDiagram.crossingSign
  constructor
  · intro h1
    split_ifs at h1 with h2
    · obtain ⟨i', j', s', t', h3, h4, ho', hu', hpos⟩ := h2
      rwa [D.planeDet_eq_of_over h hne ho h3 h4 ho' hu'] at hpos
  · intro h1
    exact if_pos ⟨i, j, s, t, rfl, h.symm, ho, hu, h1⟩

/-- **The signs of crossings agree**: the crossing at which the branch `p` passes over the branch
`q` is positive exactly when its sign is `1`. -/
theorem isPositiveCrossing_iff {p q : Fin D.numComponents × ℝ}
    (h : D.curve p.1 p.2 = D.curve q.1 q.2) (hpq : ¬ Canon.SameParam p q)
    (hp : D.IsOver p.1 p.2) :
    D.IsPositiveCrossing p q ↔
      (ofPeriodOne D).crossingSign ⟨_, mem_crossings_ofPeriodOne D h hpq⟩ = 1 := by
  have hc (t : ℝ) : 2 * π * t / (2 * π) = t := mul_div_cancel_left₀ t (by positivity)
  have hv (r : Fin D.numComponents × ℝ) :
      ofPeriodOne D r.1 (2 * π * r.2) = coordPair.symm (D.curve r.1 r.2) :=
    congrArg (fun t => coordPair.symm (D.curve r.1 t)) (hc r.2)
  have hd (r : Fin D.numComponents × ℝ) : deriv (ofPeriodOne D r.1) (2 * π * r.2) =
      coordPair.symm ((2 * π)⁻¹ • deriv (D.curve r.1) r.2) := by
    rw [map_smul]
    exact (deriv_coordPair_symm_comp D r.1 _).trans (by rw [hc])
  have hne : ¬ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) :=
    fun h' => hpq (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h')
  have ho : (ofPeriodOne D).IsOver p.1 (2 * π * p.2) := (congrArg (D.IsOver p.1) (hc p.2)).mpr hp
  have hpos : 0 < (2 * π)⁻¹ * (2 * π)⁻¹ := by positivity
  rw [crossingSign_eq_one_iff _ (by rw [hv, hv, h]) hne ho _ (hv p), hd, hd,
    planeDet_coordPair_symm, Canon.PlaneDiagram.IsPositiveCrossing, ← mul_pos_iff_of_pos_left hpos]
  refine iff_of_eq (congrArg (0 < ·) ?_)
  simp only [Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end Published3.Links.PlaneCrossings

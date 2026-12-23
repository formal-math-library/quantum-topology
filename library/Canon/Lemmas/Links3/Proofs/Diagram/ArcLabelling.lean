import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction
import Canon.Published3.Diagram.ArcLabelling

/-!
# Labellings of the arcs of a diagram

Some proofs label the arcs of a link of period one on which the strands of a combinatorial diagram
are placed, by functions that are locally constant off the lower strands. For a link with a plane
diagram these are the labellings of the arcs of the plane diagram, after the change of parameter
`t ↦ 2πt`.

## Main results

* `Published3.Links.ArcLabelling.isUnder_iff`: the lower strands are the undercrossings.
* `Published3.Links.ArcLabelling.isArcFunction_iff`: the two notions of a labelling agree.
-/

open scoped Manifold Topology
open Real Diagram Filter

namespace Published3.Links.ArcLabelling

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}
  {E : Canon.LinkDiagram} {X : Type*}

/-- **Undercrossings.** The lower strands of a link are the undercrossings of its plane diagram. -/
theorem isUnder_iff (hD : D.IsProjectionOf L) (V : E.Visits L.toPeriodOne) (i : Fin n) (t : ℝ) :
    V.IsUnder i t ↔ IsUndercrossing D i (2 * π * t) := by
  have hper (i : Fin n) (s : ℝ) (k : ℤ) :
      D.IsOver i (2 * π * (s + k)) ↔ D.IsOver i (2 * π * s) := by
    have h : Function.Periodic (D.IsOver i) (2 * π) := fun t => propext (D.isOver_periodic i t)
    rw [mul_add, mul_comm (2 * π) (k : ℝ), h.int_mul k]
  have hc (c : Fin E.numCrossings) :
      D.IsOver (V.comp (c, true)) (2 * π * V.time (c, true)) ∧
        ¬ D.IsOver (V.comp (c, false)) (2 * π * V.time (c, false)) := by
    have h1 := (shadow_eq_shadow_iff hD).1 (V.meets c)
    have h2 : ¬ SameParam (V.comp (c, true)) (V.comp (c, false)) (2 * π * V.time (c, true))
        (2 * π * V.time (c, false)) := fun h => by
      have := V.injective (eq_of_sameParam_two_pi_mul (V.time_mem _) (V.time_mem _) h)
      simp at this
    have h3 := (hD.2 _ _ _ _ h1 h2).2 (V.higher c)
    exact ⟨h3, (D.isOver_xor h1 h2).1 h3⟩
  refine ⟨fun h => ⟨(isDoublePoint_toPeriodOne_iff hD i t).1 h.isDoublePoint, ?_⟩, fun h => ?_⟩
  · obtain ⟨c, k, rfl, rfl⟩ := h
    exact fun ho => (hc c).2 ((hper _ _ k).1 ho)
  · have hd : L.toPeriodOne.IsDoublePoint (i, Int.fract t) :=
      (L.toPeriodOne.isDoublePoint_iff_of_eq_add_int i _ ⌊t⌋).1 (by
        rw [Int.fract_add_floor]
        exact (isDoublePoint_toPeriodOne_iff hD i t).2 h.1)
    obtain ⟨⟨c, b⟩, hb⟩ := (V.mem_range (i, Int.fract t)).2
      ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hd⟩
    have hi : V.comp (c, b) = i := congrArg Prod.fst hb
    have ht : V.time (c, b) + ⌊t⌋ = t := by
      rw [show V.time (c, b) = Int.fract t from congrArg Prod.snd hb, Int.fract_add_floor]
    cases b with
    | false => exact ⟨c, ⌊t⌋, hi, ht.symm⟩
    | true =>
      subst hi
      exact absurd (ht.subst (motive := fun r => D.IsOver (V.comp (c, true)) (2 * π * r))
        ((hper _ _ _).2 (hc c).1)) h.2

/-- **Labellings.** A function on the components of a link is constant along the arcs between the
lower strands exactly if it is a labelling of the arcs of the plane diagram of the link. -/
theorem isArcFunction_iff (hD : D.IsProjectionOf L) (V : E.Visits L.toPeriodOne)
    (M : Fin n → ℝ → X) :
    V.IsArcFunction M ↔ IsArcLabelling D fun i t => M i (t / (2 * π)) := by
  have hpi : 2 * π ≠ 0 := by positivity
  have hu (i : Fin n) (t : ℝ) : V.IsUnder i (t / (2 * π)) ↔ IsUndercrossing D i t := by
    rw [isUnder_iff hD, mul_div_cancel₀ _ hpi]
  constructor
  · intro h
    refine ⟨fun i t => ?_, fun i s t hst => ?_⟩
    · change M i ((t + 2 * π) / (2 * π)) = M i (t / (2 * π))
      rw [add_div, div_self hpi]
      exact h.periodic i _
    · have : PreconnectedSpace (Set.uIcc s t) :=
        Subtype.preconnectedSpace isPreconnected_uIcc
      have hloc : IsLocallyConstant fun u : Set.uIcc s t => M i (u / (2 * π)) :=
        (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
          (by fun_prop : Continuous fun u : Set.uIcc s t => (u : ℝ) / (2 * π)).continuousAt
            |>.eventually (h.eventually_eq i _ ((hu i u).not.2 (hst u u.2)))
      exact hloc.apply_eq_of_preconnectedSpace ⟨s, Set.left_mem_uIcc⟩ ⟨t, Set.right_mem_uIcc⟩
  · intro h
    have hM (i : Fin n) (s : ℝ) : M i (2 * π * s / (2 * π)) = M i s := by
      rw [mul_div_cancel_left₀ _ hpi]
    refine ⟨fun i t => ?_, fun i t ht => ?_⟩
    · have := h.1 i (2 * π * t)
      rw [← hM i (t + 1), ← hM i t, mul_add, mul_one]
      exact this
    · have hev : ∀ᶠ u in 𝓝 t, ¬ V.IsUnder i u :=
        (eventually_nhdsWithin_iff.1 (V.eventually_not_isUnder i t)).mono fun u hu' => by
          by_cases hut : u = t
          exacts [hut ▸ ht, hu' hut]
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
      filter_upwards [Metric.ball_mem_nhds t hε] with u hu'
      rw [← hM i u, ← hM i t]
      refine h.2 i _ _ fun v hv => ?_
      rw [← Set.image_const_mul_uIcc] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact (isUnder_iff hD V i w).not.1
        (hb w ((convex_ball t ε).ordConnected.uIcc_subset hu' (Metric.mem_ball_self hε) hw))

end Published3.Links.ArcLabelling

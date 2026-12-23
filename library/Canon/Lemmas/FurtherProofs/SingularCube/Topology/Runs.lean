/-
The arcs of a link between the balls at the crossings of its diagram.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Turns

/-!
# The arcs of a link between the balls

Outside the balls at the crossings of its diagram a link consists of one arc for each arc of the
diagram, from the ball of one crossing to the ball of the next one, and of the components without
crossings.

## Main definitions and results

* `FurtherProofs.SingularCube.IsRun`: an arc between two balls.
* `FurtherProofs.SingularCube.IsMarkedSystem.exists_isRun`: the arc of a dart.
* `FurtherProofs.SingularCube.IsMarkedSystem.exists_mem_run`: each point outside the balls lies on
  such an arc or on a component without crossings.
-/

open Set Filter Topology Metric Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {turn : P.Crossing → ZMod 4}

/-- The points of the darts are not in the open balls. -/
theorem IsChartSystem.cornerPoint_notMem (hφ : IsChartSystem K φ) (turn : P.Crossing → ZMod 4)
    (d : P.Dart) (c : P.Crossing) : cornerPoint φ turn d ∉ φ c '' ball 0 1 := by
  rintro ⟨q, hq, he⟩
  obtain ⟨rfl, rfl⟩ := hφ.eq_of_apply_eq he
  rw [mem_ball_zero_iff, cornerVertex, Knot.norm_tetraVertex] at hq
  exact hq.false

/-- From the time `a` to the time `b` the link runs from the ball at which the dart `d` leaves to
the next ball. -/
structure IsRun (D : PlaneDiagram n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) (d : P.Dart) (a b : ℝ) : Prop where
  par_lt : par d < a
  le : a ≤ b
  left : K (comp d) a = cornerPoint φ turn d
  right : K (comp d) b = cornerPoint φ turn (P.edge d)
  notMem_ball : ∀ t ∈ Icc a b, ∀ c, K (comp d) t ∉ φ c '' ball 0 1
  notMem_crossings : ∀ t ∈ Ioc (par d) b, D (comp d) t ∉ D.crossings
  mem_Icc : ∀ t > par d, (∀ u ∈ Ioc (par d) t, D (comp d) u ∉ D.crossings) →
    (∀ c, K (comp d) t ∉ φ c '' ball 0 1) → t ∈ Icc a b

namespace IsMarkedSystem

variable (h : IsMarkedSystem o D K comp par φ) (hturn : IsTurn o K comp par φ turn)
include h

/-- On a passage there is only one crossing. -/
theorem eq_of_mem_crossings {i : Fin n} {c : P.Crossing} {a b e ε : ℝ}
    (hp : IsPassage (φ c) (K i) a b e ε) {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (hDt : D i t ∈ D.crossings) (hDu : D i u ∈ D.crossings) : t = u := by
  rw [h.mem_crossings_iff hp ht] at hDt
  rw [h.mem_crossings_iff hp hu] at hDu
  exact hp.strictMonoOn.injOn ht hu (by simp only [hDt, hDu])

/-- On a passage there is a crossing. -/
theorem exists_mem_crossings {i : Fin n} {c : P.Crossing} {a b e ε : ℝ}
    (hp : IsPassage (φ c) (K i) a b e ε) (hab : a ≤ b) : ∃ u ∈ Ioo a b, D i u ∈ D.crossings := by
  obtain ⟨u, hu, hu0⟩ := hp.exists_eq_zero hab
  refine ⟨u, hu, (h.mem_crossings_iff hp (Ioo_subset_Icc_self hu)).2 ?_⟩
  rw [chartCurve, hu0, Function.leftInverse_invFun (h.isChartSystem.isCrossingChart c).injective]
  rfl

include hturn

/-- **The arc of a dart.**  Along a dart the link runs from its ball to the ball of the other end of
the arc, and meets no ball in between. -/
theorem exists_isRun {d : P.Dart} (hd : o.out d = true) :
    ∃ a b, IsRun D K comp par φ turn d a b := by
  have hM := h.isMarking
  obtain ⟨a₀, b₀, e₀, ε₀, ht₀, hp₀, hK₀⟩ := hturn.exists_isPassage d
  obtain ⟨a₁, b₁, e₁, ε₁, ht₁, hp₁, hK₁⟩ := hturn.exists_isPassage (P.edge d)
  obtain ⟨δ, hδ, ⟨hcomp, m, hm⟩, hfree⟩ := hM.2.2.2.2.2.1 d hd
  rw [hd, if_pos rfl] at hK₀
  rw [o.out_edge, hd, Bool.not_true, if_neg Bool.false_ne_true] at hK₁
  rw [hcomp] at hp₁ hK₁
  have hD₀ : D (comp d) (par d) ∈ D.crossings := hM.mem_crossings d
  have hD₁ : D (comp d) (par (P.edge d)) ∈ D.crossings := hcomp ▸ hM.mem_crossings (P.edge d)
  have hK : ∀ t, K (comp d) (t + m * (2 * Real.pi)) = K (comp d) t := fun t =>
    (K.periodic (comp d)).int_mul m t
  have hD : ∀ t, D (comp d) (t + m * (2 * Real.pi)) = D (comp d) t := fun t =>
    (D.periodic (comp d)).int_mul m t
  have h1 : b₀ < par d + δ := by
    by_contra! h1
    have h2 := h.eq_of_mem_crossings hp₀ ⟨by linarith [ht₀.1], h1⟩ (Ioo_subset_Icc_self ht₀)
      (by rwa [← hD, show par d + δ + m * (2 * Real.pi) = par (P.edge d) by linarith]) hD₀
    linarith
  have h2 : par d < a₁ - m * (2 * Real.pi) := by
    by_contra! h2
    have h3 := h.eq_of_mem_crossings hp₁ ⟨by linarith, by linarith [ht₁.2]⟩
      (Ioo_subset_Icc_self ht₁) (t := par d + m * (2 * Real.pi)) (by rwa [hD]) hD₁
    linarith
  have hb : K (comp d) (a₁ - m * (2 * Real.pi)) = cornerPoint φ turn (P.edge d) := by
    rw [← hK, sub_add_cancel, hK₁]
  have hle : b₀ ≤ a₁ - m * (2 * Real.pi) := by
    by_contra! h3
    exact h.isChartSystem.cornerPoint_notMem turn (P.edge d) d.1
      (hb ▸ hp₀.mem_ball ⟨ht₀.1.trans h2, h3⟩)
  refine ⟨b₀, a₁ - m * (2 * Real.pi), ht₀.2, hle, hK₀, hb, fun t ht c htc => ?_, fun t ht => ?_,
    fun t ht hfr hout => ?_⟩
  · obtain ⟨a₂, b₂, e₂, ε₂, ht₂, hp₂⟩ := (h.isChartSystem.isCrossingChart c).exists_isPassage htc
    obtain ⟨u, hu, hDu⟩ := h.exists_mem_crossings hp₂ (ht₂.1.trans ht₂.2).le
    rcases le_or_gt u (par d) with h3 | h3
    · exact h.isChartSystem.cornerPoint_notMem turn d c (hK₀ ▸ hp₂.mem_ball
        ⟨(hu.1.trans_le h3).trans ht₀.2, ht.1.trans_lt ht₂.2⟩)
    · have h4 : par d + δ ≤ u := by
        by_contra! h4
        refine hfree (u - par d) ⟨by linarith, by linarith⟩ ?_
        rwa [add_sub_cancel]
      exact h.isChartSystem.cornerPoint_notMem turn (P.edge d) c (hb ▸ hp₂.mem_ball
        ⟨ht₂.1.trans_le ht.2, by linarith [ht₁.1, hu.2]⟩)
  · have h3 := hfree (t - par d) ⟨by linarith [ht.1], by linarith [ht.2, ht₁.1]⟩
    rwa [add_sub_cancel] at h3
  · constructor
    · by_contra! h3
      exact hout d.1 (hp₀.mem_ball ⟨ht₀.1.trans ht, h3⟩)
    · by_contra! h3
      have h4 : t < par d + δ := by
        by_contra! h4
        refine hfr (par d + δ) ⟨by linarith, h4⟩ ?_
        rwa [← hD, show par d + δ + m * (2 * Real.pi) = par (P.edge d) by linarith]
      refine hout (P.edge d).1 ?_
      rw [← hK]
      exact hp₁.mem_ball ⟨by linarith, by linarith [ht₁.2]⟩

omit hturn in
/-- At each crossing on a component of the link there is a dart along which the component leaves
the crossing. -/
theorem exists_dart {i : Fin n} {u : ℝ} (hu : D i u ∈ D.crossings) :
    ∃ d, o.out d = true ∧ comp d = i ∧ ∃ m : ℤ, par d = u + m * (2 * Real.pi) := by
  have hM := h.isMarking
  suffices H : ∃ d, SameParam (comp d) i (par d) u by
    obtain ⟨d, hd, m, hm⟩ := H
    cases ho : o.out d
    · refine ⟨P.opp d, by rw [o.out_opp, ho, Bool.not_false], (hM.1 d).1.trans hd, m, ?_⟩
      rw [(hM.1 d).2]
      linarith
    · exact ⟨d, ho, hd, m, by linarith⟩
  obtain ⟨c, -, hc⟩ := hM.2.2.2.2.1.surjOn hu
  rcases D.sameParam_or_sameParam (hM.2.1 c).1 hc.symm (hM.2.1 c).2 with h1 | h1
  · exact ⟨(c, 0), h1.symm⟩
  · exact ⟨(c, 1), h1.symm⟩

/-- **The arcs cover the link.**  A point outside the balls, on a component with crossings, lies on
the arc of a dart. -/
theorem exists_mem_run {i : Fin n} {t t' : ℝ} (ht : ∀ c, K i t ∉ φ c '' ball 0 1)
    (ht' : D i t' ∈ D.crossings) :
    ∃ d, o.out d = true ∧ comp d = i ∧ ∃ m : ℤ, ∀ a b, IsRun D K comp par φ turn d a b →
      t + m * (2 * Real.pi) ∈ Icc a b := by
  have hfin : D.crossings.Finite := by
    rw [← h.isMarking.2.2.2.2.1.image_eq]
    exact (toFinite _).image _
  have hcl : IsClosed (Iic t ∩ D i ⁻¹' D.crossings) :=
    isClosed_Iic.inter (hfin.isClosed.preimage (D.contDiff i).continuous)
  have hb : BddAbove (Iic t ∩ D i ⁻¹' D.crossings) := ⟨t, fun u hu => hu.1⟩
  obtain ⟨k, hk⟩ := exists_int_le ((t - t') / (2 * Real.pi))
  rw [le_div_iff₀ Real.two_pi_pos] at hk
  obtain ⟨h1, h2⟩ := hcl.csSup_mem ⟨t' + k * (2 * Real.pi), by rw [mem_Iic]; linarith, by
    rwa [mem_preimage, (D.periodic i).int_mul k]⟩ hb
  set u := sSup (Iic t ∩ D i ⁻¹' D.crossings)
  obtain ⟨d, hd, rfl, m, hm⟩ := h.exists_dart h2
  refine ⟨d, hd, rfl, m, fun a b hr => hr.mem_Icc _ ?_ (fun v hv hv' => ?_) fun c => ?_⟩
  · obtain ⟨a₀, b₀, e₀, ε₀, ht₀, hp₀, -⟩ := hturn.exists_isPassage d
    rw [gt_iff_lt, hm, add_lt_add_iff_right]
    refine (show u ≤ t from h1).lt_of_ne fun h3 => ht d.1 ?_
    have h4 := hp₀.mem_ball ht₀
    rwa [hm, (K.periodic _).int_mul m, h3] at h4
  · have h3 : v - m * (2 * Real.pi) ∈ Iic t ∩ D (comp d) ⁻¹' D.crossings := by
      refine ⟨by rw [mem_Iic]; linarith [hv.2], ?_⟩
      rwa [mem_preimage, ← (D.periodic (comp d)).int_mul m, sub_add_cancel]
    linarith [le_csSup hb h3, hv.1]
  · rw [(K.periodic _).int_mul m]
    exact ht c

end IsMarkedSystem

end FurtherProofs.SingularCube

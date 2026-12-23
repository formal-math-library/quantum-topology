/-
The events of a moving family of plane curves under a change of the time.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile
import Canon.Lemmas.Reidemeister.Smooth.EventIsolated
import Canon.Published3.Knot.GenericHomotopy

/-!
# Events and changes of the time

A moving family of closed plane curves passes through a cusp, a tangency or a triple point at the
time `σ e`; then the family that runs through the same curves with the time `σ` does so at the time
`e`, as long as the derivative of `σ` does not vanish there.  With such a change of the time a
family that is smooth near one time only becomes a family that is smooth at all times.  So the
events are isolated, and a family in general position passes through finitely many of them.

## Main results

* `Published3.PlaneHomotopy.IsCuspAt.comp_time`, and likewise for tangencies and triple points.
* `Published3.PlaneHomotopy.IsInGeneralPosition.comp_time`: general position.
* `Published3.PlaneHomotopy.eventually_isGeneric_of_event`: the events are isolated.
* `Published3.PlaneHomotopy.IsInGeneralPosition.finite_setOf_not_isGeneric`: there are finitely
  many.
-/

open scoped ContDiff Topology

namespace Diagram

variable {n : ℕ} {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ → ℝ} {σ' e : ℝ}
  {i j k : Fin n} {s t r : ℝ}

/-- A change of the time with nonzero speed, next to other variables, is injective to first order.
-/
theorem injective_fderiv_comp_time {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial X] {F : ℝ × X → Y} {x : X}
    (hσ : HasDerivAt σ σ' e) (hσ' : σ' ≠ 0) (hF : Function.Injective (fderiv ℝ F (σ e, x))) :
    Function.Injective (fderiv ℝ (fun p : ℝ × X => F (σ p.1, p.2)) (e, x)) := by
  have hd : DifferentiableAt ℝ F (σ e, x) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hF
    obtain ⟨y, hy⟩ := exists_ne (0 : X)
    exact hy (congrArg Prod.snd (hF (a₁ := (0, y)) (a₂ := 0) rfl))
  have h1 : HasFDerivAt (fun p : ℝ × X => (σ p.1, p.2))
      (((ContinuousLinearMap.toSpanSingleton ℝ σ').comp (ContinuousLinearMap.fst ℝ ℝ X)).prod
        (ContinuousLinearMap.snd ℝ ℝ X)) (e, x) :=
    (hσ.hasFDerivAt.comp (e, x) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × X => F (σ p.1, p.2)) _ (e, x) :=
    HasFDerivAt.comp (e, x) (g := F) hd.hasFDerivAt h1
  rw [h2.fderiv]
  refine hF.comp fun p q hpq => ?_
  have h3 : p.1 * σ' = q.1 * σ' := by simpa using congrArg Prod.fst hpq
  exact Prod.ext (mul_right_cancel₀ hσ' h3) (by simpa using congrArg Prod.snd hpq)

/-- A cusp remains a cusp under a change of the time. -/
theorem IsCuspTime.comp_time (h : IsCuspTime c (σ e) i t) (hσ : HasDerivAt σ σ' e) (hσ' : σ' ≠ 0) :
    IsCuspTime (fun u => c (σ u)) e i t where
  deriv_eq_zero := h.deriv_eq_zero
  planeDet_time := by
    have hd : DifferentiableAt ℝ (fun u => deriv (c u i) t) (σ e) := by
      by_contra h0
      refine h.planeDet_time ?_
      rw [deriv_zero_of_not_differentiableAt h0]
      simp [planeDet]
    have h1 : deriv (fun u => deriv (c (σ u) i) t) e =
        σ' • deriv (fun u => deriv (c u i) t) (σ e) := (hd.hasDerivAt.scomp e hσ).deriv
    have h2 := mul_ne_zero hσ' h.planeDet_time
    rw [h1]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul] at h2 ⊢
    convert h2 using 1
    ring
  planeDet_cusp := h.planeDet_cusp
  sameParam_of_deriv_eq_zero := h.sameParam_of_deriv_eq_zero
  transversal := h.transversal
  no_triple := h.no_triple

/-- A tangency remains a tangency under a change of the time. -/
theorem IsTangencyTime.comp_time (h : IsTangencyTime c (σ e) i j s t) (hσ : HasDerivAt σ σ' e)
    (hσ' : σ' ≠ 0) : IsTangencyTime (fun u => c (σ u)) e i j s t where
  not_sameParam := h.not_sameParam
  eq := h.eq
  planeDet_eq_zero := h.planeDet_eq_zero
  injective_fderiv := injective_fderiv_comp_time hσ hσ' h.injective_fderiv
  deriv_ne_zero := h.deriv_ne_zero
  sameParam_of_planeDet_eq_zero := h.sameParam_of_planeDet_eq_zero
  no_triple := h.no_triple

/-- A triple point remains a triple point under a change of the time. -/
theorem IsTripleTime.comp_time (h : IsTripleTime c (σ e) i j k s t r) (hσ : HasDerivAt σ σ' e)
    (hσ' : σ' ≠ 0) : IsTripleTime (fun u => c (σ u)) e i j k s t r where
  not_sameParam₁₂ := h.not_sameParam₁₂
  not_sameParam₁₃ := h.not_sameParam₁₃
  not_sameParam₂₃ := h.not_sameParam₂₃
  eq₁₂ := h.eq₁₂
  eq₂₃ := h.eq₂₃
  injective_fderiv := injective_fderiv_comp_time hσ hσ' h.injective_fderiv
  deriv_ne_zero := h.deriv_ne_zero
  transversal := h.transversal
  sameParam_of_eq := h.sameParam_of_eq
  eq_of_triple := h.eq_of_triple

end Diagram

namespace Published3.PlaneHomotopy

variable {n : ℕ} {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {σ : ℝ → ℝ} {e : ℝ} {U V : Set ℝ}

/-- A smooth family remains smooth under a smooth change of the time. -/
theorem IsSmoothOn.comp_time (h : IsSmoothOn c U) (hσ : ContDiff ℝ ∞ σ) (hV : Set.MapsTo σ V U) :
    IsSmoothOn (fun u => c (σ u)) V := fun i =>
  ⟨(h i).1.comp (f := fun p : ℝ × ℝ => (σ p.1, p.2))
    ((hσ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hp => ⟨hV hp.1, trivial⟩,
    fun _ hu => (h i).2 _ (hV hu)⟩

/-- A family that is smooth near the time `σ e` is smooth near the time `e` for the time `σ`. -/
theorem exists_isSmoothOn_comp_time (h : ∃ U ∈ 𝓝 (σ e), IsSmoothOn c U) (hσ : ContDiff ℝ ∞ σ) :
    ∃ U ∈ 𝓝 e, IsSmoothOn (fun u => c (σ u)) U := by
  obtain ⟨U, hU, hc⟩ := h
  exact ⟨σ ⁻¹' U, hσ.continuous.continuousAt hU, hc.comp_time hσ fun _ hu => hu⟩

/-- A cusp remains a cusp under a change of the time with nonzero speed. -/
theorem IsCuspAt.comp_time (h : IsCuspAt c (σ e)) (hσ : ContDiff ℝ ∞ σ) (hσ' : deriv σ e ≠ 0) :
    IsCuspAt (fun u => c (σ u)) e := by
  obtain ⟨hc, i, t, h⟩ := h
  exact ⟨exists_isSmoothOn_comp_time hc hσ, i, t,
    h.comp_time (hσ.differentiable (by simp) e).hasDerivAt hσ'⟩

/-- A tangency remains a tangency under a change of the time with nonzero speed. -/
theorem IsTangencyAt.comp_time (h : IsTangencyAt c (σ e)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : deriv σ e ≠ 0) : IsTangencyAt (fun u => c (σ u)) e := by
  obtain ⟨hc, i, j, s, t, h⟩ := h
  exact ⟨exists_isSmoothOn_comp_time hc hσ, i, j, s, t,
    h.comp_time (hσ.differentiable (by simp) e).hasDerivAt hσ'⟩

/-- A triple point remains a triple point under a change of the time with nonzero speed. -/
theorem IsTripleAt.comp_time (h : IsTripleAt c (σ e)) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : deriv σ e ≠ 0) : IsTripleAt (fun u => c (σ u)) e := by
  obtain ⟨hc, i, j, k, s, t, r, h⟩ := h
  exact ⟨exists_isSmoothOn_comp_time hc hσ, i, j, k, s, t, r,
    h.comp_time (hσ.differentiable (by simp) e).hasDerivAt hσ'⟩

/-- A family in general position remains so under a change of the time that moves at all times at
which the curves are between the ends. -/
theorem IsInGeneralPosition.comp_time (h : IsInGeneralPosition c) (hσ : ContDiff ℝ ∞ σ)
    (h01 : Set.MapsTo σ (Set.Icc 0 1) (Set.Icc 0 1))
    (hσ' : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ Set.Ioo (0 : ℝ) 1 →
      u ∈ Set.Ioo (0 : ℝ) 1 ∧ deriv σ u ≠ 0) :
    IsInGeneralPosition fun u => c (σ u) := by
  refine ⟨h.1.comp_time hσ h01, fun e he => (h.2 _ (h01 he)).imp_right fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨h3, h4⟩ := hσ' e he h1
  exact ⟨h3, h2.imp (fun h => h.comp_time hσ h4)
    (Or.imp (fun h => h.comp_time hσ h4) fun h => h.comp_time hσ h4)⟩

/-- Near a time `e` the identity is a smooth function with values near `e`. -/
theorem exists_contDiff_eventuallyEq_id (e : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ u, σ u ∈ Metric.ball e δ) ∧ ∀ᶠ u in 𝓝 e, σ u = u := by
  let f : ContDiffBump e := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨fun u => e + f u * (u - e), contDiff_const.add (f.contDiff.mul (contDiff_id.sub
    contDiff_const)), fun u => ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg f.nonneg]
    by_cases hu : u ∈ Metric.ball e δ
    · rw [Metric.mem_ball, Real.dist_eq] at hu
      exact (mul_le_of_le_one_left (abs_nonneg _) f.le_one).trans_lt hu
    · rw [f.zero_of_le_dist (not_lt.1 hu), zero_mul]
      exact hδ
  · filter_upwards [Metric.closedBall_mem_nhds e (half_pos hδ)] with u hu
    rw [f.one_of_mem_closedBall hu]
    ring

/-- **The events are isolated**: shortly before and shortly after an event the curves are in general
position. -/
theorem eventually_isGeneric_of_event (h : IsCuspAt c e ∨ IsTangencyAt c e ∨ IsTripleAt c e) :
    ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c u) := by
  obtain ⟨U, hU, hc⟩ : ∃ U ∈ 𝓝 e, IsSmoothOn c U := by
    rcases h with h | h | h
    exacts [h.1, h.1, h.1]
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨σ, hσ, hσδ, hσe⟩ := exists_contDiff_eventuallyEq_id e hδ
  have he : σ e = e := hσe.self_of_nhds
  have hd : deriv σ e ≠ 0 := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun u => u) hσe]
    simp
  have h0 := hc.comp_time hσ (V := Set.univ) fun u _ => hδU (hσδ u)
  have h1 : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c (σ p.1) i p.2 := fun i =>
    contDiffOn_univ.1 (by simpa using (h0 i).1)
  have h2 : ∀ u i, Function.Periodic (c (σ u) i) (2 * Real.pi) := fun u i => (h0 i).2 u trivial
  rw [← he] at h
  have key : ∀ᶠ u in 𝓝[≠] e, Reidemeister.IsGeneric (2 * Real.pi) (c (σ u)) := by
    rcases h with h | h | h
    · obtain ⟨-, _, _, h⟩ := h.comp_time hσ hd
      exact h.eventually_isGeneric h1 h2
    · obtain ⟨-, _, _, _, _, h⟩ := h.comp_time hσ hd
      exact h.eventually_isGeneric h1 h2
    · obtain ⟨-, _, _, _, _, _, _, h⟩ := h.comp_time hσ hd
      exact h.eventually_isGeneric h1 h2
  filter_upwards [key, mem_nhdsWithin_of_mem_nhds hσe] with u hu hu'
  rwa [hu'] at hu

/-- **A family in general position passes through finitely many events.** -/
theorem IsInGeneralPosition.finite_setOf_not_isGeneric (h : IsInGeneralPosition c) :
    {e ∈ Set.Icc (0 : ℝ) 1 | ¬ Reidemeister.IsGeneric (2 * Real.pi) (c e)}.Finite := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h01 : ∀ u, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hc := h.1.comp_time hσ (V := Set.univ) fun u _ => h01 u
  have h1 : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => c (Real.smoothTransition p.1) i p.2 := fun i =>
    contDiffOn_univ.1 (by simpa using (hc i).1)
  have h2 : ∀ u i, Function.Periodic (c (Real.smoothTransition u) i) (2 * Real.pi) := fun u i =>
    (hc i).2 u trivial
  have hpos : IsInGeneralPosition fun u => c (Real.smoothTransition u) := by
    refine h.comp_time hσ (fun u _ => h01 u) fun u hu hu' => ?_
    have hu0 : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hu.1.lt_of_ne' fun h0 => hu'.1.ne' (by rw [h0, Real.smoothTransition.zero]),
        hu.2.lt_of_ne fun h0 => hu'.2.ne (by rw [h0, Real.smoothTransition.one])⟩
    exact ⟨hu0, (FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos hu0.1 hu0.2).ne'⟩
  have hfin : {e ∈ Set.Icc (0 : ℝ) 1 |
      ¬ Reidemeister.IsGeneric (2 * Real.pi) (c (Real.smoothTransition e))}.Finite := by
    by_contra hinf
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
      fun _ h => h.1
    rw [accPt_iff_frequently_nhdsNE] at hacc
    refine hacc ?_
    have key : ∀ᶠ u in 𝓝[≠] x,
        Reidemeister.IsGeneric (2 * Real.pi) (c (Real.smoothTransition u)) := by
      rcases hpos.2 x hx with h3 | h3
      · exact mem_nhdsWithin_of_mem_nhds (Reidemeister.eventually_isGeneric
          (g := fun i (p : ℝ × ℝ) => c (Real.smoothTransition p.1) i p.2)
          (fun i => (h1 i).of_le (by simp)) (fun i u => h2 u i) h3)
      · exact eventually_isGeneric_of_event h3.2
    filter_upwards [key] with u hu hu'
    exact hu'.2 hu
  refine (hfin.image Real.smoothTransition).subset fun e he => ?_
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one
    (Real.smoothTransition.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    (show e ∈ Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [Real.smoothTransition.zero, Real.smoothTransition.one]
      exact he.1)
  exact ⟨u, ⟨hu, he.2⟩, rfl⟩

end Published3.PlaneHomotopy

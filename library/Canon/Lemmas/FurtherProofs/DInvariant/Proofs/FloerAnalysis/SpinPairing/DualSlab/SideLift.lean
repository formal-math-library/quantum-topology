import Canon.Lemmas.FloerAnalysis.SpinPairing.DualSlab.SaddleDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.DualSlab.LevelLift

/-!
# The lift on one handlebody

Carry the lift of the slab value along the trajectories to the points crossing the level.  At the
core it becomes an integer, constant near every point off the saddles and the source: the
coefficient on one side of the unstable disc and zero on the other.  Cut off at the source this is
a real function off the discs of the saddles whose exponential is continuous on the handlebody.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.isClosed_timeWindow`
* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_side_lift`
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Topology FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  HeegaardFloer.HasChernPairing

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)

/-- The points reaching the level within given times form a closed set. -/
theorem isClosed_timeWindow [CompactSpace M] (s T : ℝ) :
    IsClosed {q | q ∈ F.crossing ∧ F.time q ∈ Icc s T} := by
  have e : {q | q ∈ F.crossing ∧ F.time q ∈ Icc s T} =
      (fun a : ℝ × M => F.Θ (-a.1) a.2) '' (Icc s T ×ˢ F.level) := by
    ext q
    constructor
    · exact fun ⟨hc, ht⟩ => ⟨(F.time q, F.exit q), ⟨ht, F.exit_mem_level hc⟩, F.flow_neg _ _⟩
    · rintro ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
      refine ⟨F.flow_mem_crossing (F.mem_crossing_of_level hr) _, ?_⟩
      rwa [F.time_eq (t := t) (by
        rw [← F.flow_add, add_neg_cancel, F.flow_zero]
        exact hr)]
  rw [e]
  exact (((isCompact_Icc.prod F.isClosed_level.isCompact)).image
    (F.continuous_flow.comp (continuous_fst.neg.prodMk continuous_snd))).isClosed

/-- A point which reaches the level after a positive time is below it. -/
theorem lt_of_time_pos {q : M} (hc : q ∈ F.crossing) (ht : 0 < F.time q) : F.f q < F.c := by
  have h := F.strictMono_flow (F.ne_zero_of_crossing hc) ht
  simp only [F.flow_zero] at h
  exact h.trans_le (le_of_eq (F.exit_mem_level hc))

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- **The lift on one handlebody.** -/
theorem exists_side_lift (B : F.Bands L) {H H' : Set M} (hb : F.below = H)
    (hl : F.level = H ∩ H') {α : Fin g → Circle → M} (hα : ∀ i, IsEmbedding (α i))
    (hc : ∀ i, F.circle i = range (α i)) (c : Fin g → ℤ) (T : ℝ) :
    ∃ (D : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (f : M → ℝ) (V : Set M),
      IsDiscSystem H H' α D ∧ ContinuousOn f (H \ ⋃ i, range (D i)) ∧
      ContinuousOn (fun q => (Circle.exp (2 * π * f q) : ℂ)) H ∧
      (∀ q ∈ F.level, f q = levelLift B c q) ∧ IsOpen V ∧ V ⊆ H ∧
      {q | q ∈ F.crossing ∧ F.time q ∈ Icc (1 / 2) T} ⊆ V ∧ V ⊆ F.crossing ∧
      ∀ q ∈ V, (Circle.exp (2 * π * f q) : ℂ) = slabValue B (-c) (F.exit q) := by
  classical
  obtain ⟨D, hD, hDU⟩ := exists_saddle_discs B hb hl hα hc
  set DS := ⋃ i, range (D i)
  have hDc : IsClosed DS := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hD.1 i).1.continuous).isClosed
  set P : Fin g → M → Prop := fun i q =>
    ∃ k x : ℝ, 0 < x ∧ x ≤ B.ε i ∧ F.Θ k q = F.point i (x, 0)
  set raw : M → ℝ := fun q => if q ∈ F.crossing then levelLift B c (F.exit q) else
    ∑ i, if P i q then (c i : ℝ) else 0
  have hsmall : ∀ {i : Fin g} {x : ℝ}, |x| ≤ B.ε i → |x| ≤ B.R i / 2 ∧ |x| ≤ B.R i :=
    fun {i x} h => ⟨h.trans (B.ε_le i), by linarith [B.ε_le i, (B.isRadius i).1]⟩
  -- the stable line of a point is one, and so is its side
  have huniq : ∀ {i j : Fin g} {q : M} {k k' x x' : ℝ}, |x| ≤ B.ε i → |x'| ≤ B.ε j →
      F.Θ k q = F.point i (x, 0) → F.Θ k' q = F.point j (x', 0) → i = j ∧ (0 < x → 0 < x') := by
    intro i j q k k' x x' hx hx' e e'
    have hlim : ∀ {i : Fin g} {k x : ℝ}, |x| ≤ B.ε i → F.Θ k q = F.point i (x, 0) →
        Tendsto (fun t => F.Θ t q) atTop (𝓝 (F.a i)) := fun {i k x} hx e =>
      ((tendsto_axis F (B.isRadius i) (hsmall hx).2).comp
        (tendsto_atTop_add_const_right atTop (-k) tendsto_id)).congr fun t => by
          show F.Θ (t + -k) _ = _
          rw [← e, ← F.flow_add, neg_add_cancel_right]
    obtain rfl : i = j := F.injective (tendsto_nhds_unique (hlim hx e) (hlim hx' e'))
    refine ⟨rfl, fun h0 => ?_⟩
    set m := max k k'
    have a := flow_axis F (B.isRadius i) (hsmall hx).2 (sub_nonneg.2 (le_max_left k k'))
    have a' := flow_axis F (B.isRadius i) (hsmall hx').2 (sub_nonneg.2 (le_max_right k k'))
    rw [← e, ← F.flow_add, sub_add_cancel] at a
    rw [← e', ← F.flow_add, sub_add_cancel] at a'
    have htgt : ∀ {t x : ℝ}, 0 ≤ t → |x| ≤ B.ε i →
        axes ((Real.exp (-t) * x, 0) : ℝ × ℂ) ∈ (F.e i).target := fun {t x} ht hx =>
      (mem_target_of_small (B.isRadius i) (Y := (Real.exp (-t) * x, 0)) (by
        rw [abs_mul, Real.abs_exp]
        exact (mul_le_of_le_one_left (abs_nonneg x)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans (hsmall hx).1)
        (by simp [(B.isRadius i).1.le])).2.1
    have he := congrArg Prod.fst (axes.injective ((F.e i).symm.injOn
      (htgt (sub_nonneg.2 (le_max_left k k')) hx) (htgt (sub_nonneg.2 (le_max_right k k')) hx')
      (a.symm.trans a')))
    have hpos : 0 < Real.exp (-(m - k)) * x := mul_pos (Real.exp_pos _) h0
    rw [show Real.exp (-(m - k)) * x = Real.exp (-(m - k')) * x' from he] at hpos
    exact pos_of_mul_pos_right hpos (Real.exp_pos _).le
  -- the function near the core
  have hcore : ∀ p ∈ F.core, p ≠ F.a₀ → ∃ (i : Fin g) (Y : M → ℝ),
      ContinuousAt Y p ∧ (Y p = 0 → p = F.a i) ∧
      ∀ᶠ q in 𝓝 p, raw q = ((if 0 < Y q then c i else 0 : ℤ) : ℝ) := by
    intro p hp hp0
    obtain ⟨i, k, x, hx, hpx⟩ := exists_axis_near F hp hp0 (e := fun i => B.ε i / 4)
      fun i => by linarith [B.ε_pos i]
    have hx' : |x| ≤ B.ε i := by linarith [B.ε_pos i]
    set Y : M → ℝ × ℂ := fun q => axes.symm (F.e i (F.Θ k q))
    have ht : axes ((x, 0) : ℝ × ℂ) ∈ (F.e i).target :=
      (mem_target_of_small (B.isRadius i) (Y := (x, 0)) (hsmall hx').1
        (by simp [(B.isRadius i).1.le])).2.1
    have hsrc : F.Θ k p ∈ (F.e i).source := hpx ▸ (F.e i).map_target ht
    have hYc : ContinuousAt Y p := axes.symm.continuous.continuousAt.comp
      (ContinuousAt.comp (f := F.Θ k) ((F.e i).continuousAt hsrc)
        (F.continuous_flow_at k).continuousAt)
    have hYp : Y p = (x, 0) := by
      simp only [Y, hpx, point, (F.e i).right_inv ht, ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨i, fun q => (Y q).1, hYc.fst, fun h => ?_, ?_⟩
    · have h0 : x = 0 := by simpa [hYp] using h
      have e := congrArg (F.Θ (-k)) hpx
      rwa [F.flow_neg, h0, point_zero F, F.flow_of_zero (F.field_a i)] at e
    filter_upwards [(F.continuous_flow_at k).continuousAt.eventually_mem
        ((F.e i).open_source.mem_nhds hsrc),
      hYc.fst.abs.eventually (gt_mem_nhds (show |(Y p).1| < B.ε i / 4 by rw [hYp]; exact hx)),
      hYc.snd.norm.eventually (gt_mem_nhds (show ‖(Y p).2‖ < B.R i by
        rw [hYp, norm_zero]; exact (B.isRadius i).1))] with q hqs h1 h2
    have hq : F.Θ k q = F.point i (Y q) := by
      simp only [Y, point, ContinuousLinearEquiv.apply_symm_apply, (F.e i).left_inv hqs]
    have h1' : |(Y q).1| ≤ B.ε i := by linarith [B.ε_pos i]
    by_cases h0 : (Y q).2 = 0
    · have hq' : F.Θ k q = F.point i ((Y q).1, 0) :=
        hq.trans (congrArg (F.point i) (Prod.ext rfl h0))
      have hn : q ∉ F.crossing := fun h =>
        notMem_crossing_axis (B.isRadius i) (hsmall h1').1 (hq' ▸ F.flow_mem_crossing h k)
      simp only [raw]
      rw [if_neg hn, Finset.sum_eq_single i (fun j _ hj => if_neg ?_) fun h =>
        absurd (Finset.mem_univ i) h]
      · by_cases hs : 0 < (Y q).1
        · rw [if_pos hs, if_pos ⟨k, _, hs, le_of_abs_le h1', hq'⟩]
        · rw [if_neg hs, if_neg, Int.cast_zero]
          rintro ⟨k', x', hx0, hxe, he⟩
          exact hs ((huniq (abs_le.2 ⟨by linarith, hxe⟩) h1' he hq').2 hx0)
      · rintro ⟨k', x', hx0, hxe, he⟩
        exact hj (huniq (abs_le.2 ⟨by linarith, hxe⟩) h1' he hq').1
    · obtain ⟨hc', hle, θ, he⟩ :=
        exists_cylinder (B.isRadius i) (B.ε_le i) (B.crossing i) h1' h2.le h0
      have hqc : q ∈ F.crossing := by
        have h := F.flow_mem_crossing hc' (-k)
        rwa [← hq, F.flow_neg] at h
      rw [← hq, F.exit_flow hqc] at he
      simp only [raw]
      rw [if_pos hqc, he]
      refine (levelLift_param_small B c i
        (p := ((Y q).1 * ‖(Y q).2‖ / B.R i, θ)) (hle.trans h1.le)).trans ?_
      have hs : 0 < (Y q).1 * ‖(Y q).2‖ / B.R i ↔ 0 < (Y q).1 := by
        rw [div_pos_iff_of_pos_right (B.isRadius i).1, mul_pos_iff_of_pos_right (norm_pos_iff.2 h0)]
      simp only [hs, mul_ite, mul_one, mul_zero]
  -- its exponential
  have hexp : ∀ p ∈ F.below, p ≠ F.a₀ →
      ContinuousAt (fun q => (Circle.exp (2 * π * raw q) : ℂ)) p := by
    intro p hp hp0
    by_cases hpc : p ∈ F.crossing
    · refine (contMDiffAt_slabValue_exit B (-c) hpc).continuousAt.congr ?_
      filter_upwards [F.isOpen_crossing.mem_nhds hpc] with q hq
      simp only [raw]
      rw [if_pos hq, exp_levelLift]
    · obtain ⟨i, Y, -, -, hev⟩ := hcore p ⟨hp, hpc⟩ hp0
      refine (continuousAt_const (y := (1 : ℂ))).congr (hev.mono fun q hq => ?_)
      dsimp only
      rw [hq, Circle.exp_eq_exp.2 ⟨if 0 < Y q then c i else 0,
        show _ = 0 + _ by ring⟩, Circle.exp_zero, Circle.coe_one]
  -- the cut at the source
  set C := F.level ∪ DS ∪ {q | q ∈ F.crossing ∧ F.time q ∈ Icc (1 / 2) T}
  have hC : IsClosed C := (F.isClosed_level.union hDc).union (isClosed_timeWindow F _ _)
  have ha₀ : F.a₀ ∉ C := by
    have hn : F.a₀ ∉ F.crossing := fun h => F.ne_zero_of_crossing h F.field_a₀
    rintro ((h | h) | h)
    · exact hn (F.mem_crossing_of_level h)
    · rcases hDU ▸ h with ⟨i, hi⟩ | h
      exacts [F.a₀_ne i hi, hn h.2.1]
    · exact hn h.1
  obtain ⟨U₀, U₁, hU₀, hU₁, h₀, h₁, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact isCompact_singleton hC.isCompact
      (disjoint_singleton_left.2 ha₀)
  obtain ⟨N, hN, hNc, hNU⟩ :=
    exists_mem_nhds_isClosed_subset (hU₀.mem_nhds (h₀ (mem_singleton F.a₀)))
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hNc isClosed_closure
    ((hU.closure_right hU₀).mono_left hNU)
  set f : M → ℝ := fun q => χ q * raw q
  have hfU : ∀ q ∈ U₁, f q = raw q := fun q hq => by
    simp [f, hχ1 (subset_closure hq)]
  have hf0 : ∀ q ∈ N, f q = 0 := fun q hq => by simp [f, hχ0 hq]
  have hfc : ∀ p ∈ F.below \ DS, ContinuousWithinAt f (F.below \ DS) p := by
    rintro p ⟨hp, hpD⟩
    by_cases hp0 : p = F.a₀
    · subst hp0
      exact ((continuousAt_const (y := (0 : ℝ))).congr
        (mem_of_superset hN fun q hq => (hf0 q hq).symm)).continuousWithinAt
    refine χ.continuous.continuousWithinAt.mul ?_
    by_cases hpc : p ∈ F.crossing
    · have hex : ∀ i, F.exit p ∉ F.circle i := fun i hi =>
        hpD (hDU.ge (Or.inr ⟨hp, hpc, i, hi⟩))
      rw [← continuousWithinAt_inter (F.isOpen_crossing.mem_nhds hpc)]
      exact (((continuousWithinAt_levelLift B c hex).comp (F.continuousOn_exit p hpc)
        (fun q hq => F.exit_mem_level hq)).mono inter_subset_right).congr
          (fun q hq => if_pos hq.2) (if_pos hpc)
    · obtain ⟨i, Y, hY, hY0, hev⟩ := hcore p ⟨hp, hpc⟩ hp0
      have hne : Y p ≠ 0 := fun h => hpD (hDU.ge (Or.inl ⟨i, (hY0 h).symm⟩))
      refine (ContinuousAt.congr ?_ (hev.mono fun q hq => hq.symm)).continuousWithinAt
      rcases hne.lt_or_gt with h | h
      · exact (continuousAt_const (y := (0 : ℝ))).congr ((hY.eventually (gt_mem_nhds h)).mono
          fun q (hq : Y q < 0) => by dsimp only; rw [if_neg (not_lt.2 hq.le), Int.cast_zero])
      · exact (continuousAt_const (y := (c i : ℝ))).congr ((hY.eventually (lt_mem_nhds h)).mono
          fun q (hq : 0 < Y q) => by dsimp only; rw [if_pos hq])
  refine ⟨D, f, U₁ ∩ F.crossing ∩ {q | F.f q < F.c}, hD, hb ▸ hfc, ?_, fun q hq => ?_,
    (hU₁.inter F.isOpen_crossing).inter (isOpen_lt F.f_smooth.continuous continuous_const),
    fun q hq => hb ▸ (le_of_lt hq.2 : F.f q ≤ F.c),
    fun q hq => ⟨⟨h₁ (Or.inr hq), hq.1⟩, lt_of_time_pos F hq.1 (by linarith [hq.2.1])⟩,
    fun q hq => hq.1.2, fun q hq => ?_⟩
  · rw [← hb]
    intro p hp
    by_cases hpD : p ∈ DS
    · refine ((hexp p hp fun e => ha₀ (e ▸ Or.inl (Or.inr hpD))).congr ?_).continuousWithinAt
      filter_upwards [hU₁.mem_nhds (h₁ (Or.inl (Or.inr hpD)))] with q hq
      rw [hfU q hq]
    · refine (continuousWithinAt_inter (hDc.isOpen_compl.mem_nhds hpD)).1 ?_
      exact (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_id))).continuousAt.comp_continuousWithinAt
          (hfc p ⟨hp, hpD⟩)
  · rw [hfU q (h₁ (Or.inl (Or.inl hq)))]
    show (if q ∈ F.crossing then _ else _) = _
    rw [if_pos (F.mem_crossing_of_level hq), F.exit_level hq]
  · rw [hfU q hq.1.1]
    simp only [raw]
    rw [if_pos hq.1.2, exp_levelLift]

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

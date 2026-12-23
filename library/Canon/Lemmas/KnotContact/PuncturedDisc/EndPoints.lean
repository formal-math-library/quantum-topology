/-
The boundary of a punctured disc near its punctures.
-/
import Canon.KnotContact.PuncturedDisc
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The boundary of a punctured disc near its punctures

A punctured disc is continuous up to the boundary, and its boundary arcs run between the ends of the
chords: near a puncture they tend to the start of its chord on the right and to the finish on the
left, and near infinity to the start of the positive chord at `+∞` and to its finish at `-∞`.

## Main results

* `KnotContact.ConeDisc.continuousWithinAt_upperHalf`
* `KnotContact.ConeDisc.tendsto_boundary`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- Off its punctures a disc is continuous on the closed half plane, also at the boundary. -/
theorem ConeDisc.continuousWithinAt_upperHalf (D : ConeDisc K J) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) : ContinuousWithinAt D.toFun upperHalf z := by
  refine (D.contDiffOn.continuousOn z hz).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i =>
    isOpen_ne.mem_nhds (hz.2 i))] with w hw hw'
  exact ⟨hw, hw'⟩

/-- Where the coordinate of the strip runs along one of its edges to the end, the map tends to the
point of the chord at the height of that edge. -/
theorem IsAsymptoticTo.tendsto_edge {u : ℂ → Phase} {x σ : ℝ} {c : ReebChord K}
    (h : IsAsymptoticTo u x σ c) {F : Filter ℝ} {r : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi)
    (hr : Tendsto (fun t => σ * r t) F atTop)
    (hF : ∀ᶠ t : ℝ in F, (t : ℂ) = x + Complex.exp (r t + θ * Complex.I)) :
    Tendsto (fun t : ℝ => (u t).1) F (𝓝 (c.start.1 + (θ / Real.pi * c.length) • c.start.2)) := by
  obtain ⟨a, -, hd⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
    norm_nonneg _) (g := fun t : ℝ => C * Real.exp (-δ * (σ * r t))) ?_ ?_)
  · filter_upwards [hF, hr.eventually_ge_atTop R] with t ht hR
    have := hC (r t + θ * Complex.I) ⟨by simpa using hθ.1, by simpa using hθ.2⟩ (by simpa using hR)
    rw [norm_iteratedFDerivWithin_zero, Prod.norm_def, ← ht] at this
    simpa [chordCylinder] using (le_max_left _ _).trans this
  · simpa using ((Real.tendsto_exp_atBot.comp
      (hr.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)

/-- **The boundary of a disc runs between the ends of its chords**: it tends to the start of the
positive chord at `+∞` and to its finish at `-∞`, and at a negative puncture to the start of the
chord from the right and to its finish from the left. -/
theorem ConeDisc.tendsto_boundary (D : ConeDisc K J) :
    Tendsto (fun s : ℝ => (D.toFun s).1) atTop (𝓝 D.positive.start.1) ∧
      Tendsto (fun s : ℝ => (D.toFun s).1) atBot (𝓝 D.positive.finish.1) ∧
      ∀ i, Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[>] D.puncture i)
          (𝓝 (D.negative i).start.1) ∧
        Tendsto (fun s : ℝ => (D.toFun s).1) (𝓝[<] D.puncture i)
          (𝓝 (D.negative i).finish.1) := by
  have right {x σ : ℝ} {c : ReebChord K} (h : IsAsymptoticTo D.toFun x σ c) {F : Filter ℝ}
      (hF : ∀ᶠ t in F, x < t) (hr : Tendsto (fun t => σ * Real.log (t - x)) F atTop) :
      Tendsto (fun t : ℝ => (D.toFun t).1) F (𝓝 c.start.1) := by
    simpa using h.tendsto_edge (θ := 0) ⟨le_rfl, Real.pi_pos.le⟩ hr (hF.mono fun t ht => by
      rw [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp,
        Real.exp_log (sub_pos.2 ht), ← Complex.ofReal_add, add_sub_cancel])
  have left {x σ : ℝ} {c : ReebChord K} (h : IsAsymptoticTo D.toFun x σ c) {F : Filter ℝ}
      (hF : ∀ᶠ t in F, t < x) (hr : Tendsto (fun t => σ * Real.log (x - t)) F atTop) :
      Tendsto (fun t : ℝ => (D.toFun t).1) F (𝓝 c.finish.1) := by
    simpa [ReebChord.finish, reebFlow, Real.pi_ne_zero] using
      h.tendsto_edge (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩ hr (hF.mono fun t ht => by
        rw [Complex.exp_add_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (sub_pos.2 ht)]
        push_cast
        ring)
  refine ⟨right D.asymptotic_positive (eventually_gt_atTop 0) ?_,
    left D.asymptotic_positive (eventually_lt_atBot 0) ?_, fun i =>
      ⟨right (D.asymptotic_negative i) self_mem_nhdsWithin ?_,
        left (D.asymptotic_negative i) self_mem_nhdsWithin ?_⟩⟩
  · simpa using Real.tendsto_log_atTop
  · simpa [Function.comp_def] using Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop
  all_goals
    simp only [neg_one_mul]
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => ?_⟩))
  · simpa using ((continuous_sub_right (D.puncture i)).tendsto (D.puncture i)).mono_left
        nhdsWithin_le_nhds
  · exact mem_Ioi.2 (sub_pos.2 ht)
  · simpa using ((continuous_sub_left (D.puncture i)).tendsto (D.puncture i)).mono_left
        nhdsWithin_le_nhds
  · exact mem_Ioi.2 (sub_pos.2 ht)

end KnotContact

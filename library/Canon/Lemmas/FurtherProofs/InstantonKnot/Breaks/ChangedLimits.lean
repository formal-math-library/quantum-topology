/-
Solutions for small multiples of directions converge to trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.TrajectoryLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.QuietEnds

/-!
# Limits for changed perturbations

Let small multiples of directions be added to a regular perturbation of the Chern-Simons function,
and let the coefficients tend to zero.  Solutions with bounded energy on longer and longer pieces of
the cylinder converge to a trajectory of the given perturbation, up to bubbles: the new terms vanish
where there is little energy.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.exists_isTrajectoryLimit_add`: the trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι κ : Type*} [Fintype κ] {R : κ → SliceTerm N.bundle}
  {c : ι → κ → ℝ} {A : ι → ℝ × N.Slice → FormSpace}

open SliceTerm (combination)

/-- The error of the equation at a solution for other terms. -/
private theorem enorm_equation_le {c : κ → ℝ} {U : Set ℝ} {A : ℝ × N.Slice → FormSpace}
    (h : (N.term + combination R c).IsSolutionOn U A) {p : ℝ × N.Slice} (hp : p.1 ∈ U) :
    ‖N.perturbation.equation A p‖ₑ ≤ (∑ j, ‖c j‖₊ * (R j).bound : ℝ≥0) := by
  have h1 : (N.term + combination R c).line.equation A p = 0 :=
    (SliceTerm.line_equation_eq_zero_iff p).2 fun i => h.selfDualCurvature_add p.1 hp p.2 i
  have hA := h.isConnection.isConnectionPath_timeSlice.isConnection p.1
  have h2 : N.perturbation.equation A p =
      -headForm 3 ℍ[ℝ] (∑ j, c j • (R j).toFun (timeSlice A p.1) p.2) := by
    have h3 : (N.term + combination R c).line.equation A p = N.term.line.equation A p +
        headForm 3 ℍ[ℝ] (∑ j, c j • (R j).toFun (timeSlice A p.1) p.2) := by
      rw [Perturbation.equation, Perturbation.equation, Pi.add_apply, Pi.add_apply,
        SliceTerm.line_toFun, SliceTerm.line_toFun, add_assoc, ← map_add]
      congr 2
      refine congrArg (N.term.toFun (timeSlice A p.1) p.2 + ·) ?_
      rw [SliceTerm.combination_toFun, Finset.sum_apply]
      rfl
    exact eq_neg_of_add_eq_zero_left (h3.symm.trans h1)
  rw [h2, enorm_neg, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
    norm_headForm]
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (enorm_le_coe.1 ((R j).enorm_le p.2 hA)) (norm_nonneg _)

omit [Fintype κ] in
/-- The equation where two connections agree near a slice. -/
private theorem equation_congr {A A' : ℝ × N.Slice → FormSpace} {p : ℝ × N.Slice}
    (h : ∀ᶠ s in 𝓝 p.1, ∀ y, A' (s, y) = A (s, y)) :
    N.perturbation.equation A' p = N.perturbation.equation A p := by
  have h1 : A' =ᶠ[𝓝 p] A := (continuous_fst.tendsto p).eventually h |>.mono fun q hq => hq q.2
  have h2 : timeSlice A' p.1 = timeSlice A p.1 :=
    funext fun y => congrArg (tailForm 3 ℍ[ℝ]) (h.self_of_nhds y)
  have h3 (i : Fin 3) : N.bundle.cylinder.selfDualCurvature A' i p =
      N.bundle.cylinder.selfDualCurvature A i p := by
    simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]
  have h4 : N.perturbation.toFun A' p = N.perturbation.toFun A p :=
    (N.term.line_toFun (A := A') p).trans ((congrArg (fun X => headForm 3 ℍ[ℝ]
      (N.term.toFun X p.2)) h2).trans (N.term.line_toFun (A := A) p).symm)
  rw [Perturbation.equation, Perturbation.equation, Pi.add_apply, Pi.add_apply, h4]
  exact congrArg (· + _) (congrArg (WithLp.toLp 2) (congrArg _ (funext h3)))

omit [J.Boundaryless] in
/-- The points of the cylinder before a time. -/
private theorem abs_fst_lt {p : ℝ × N.Slice} {t : ℝ} (ht : 0 < t) (h : N.cylinder.time p < t) :
    |p.1| < t + 1 :=
  ((N.time_le_iff (le_max_right (N.cylinder.time p) 0) p).1 (le_max_left _ _)).trans_lt
    (by linarith [max_lt h ht])

/-- Connections which agree with solutions for small multiples of other terms before late times are
approximate solutions. -/
private theorem isApproximateSolution {l : Filter ι} (hc : Tendsto c l (𝓝 0)) {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hA : ∀ᶠ n in l,
      (N.term + combination R (c n)).IsSolutionOn (Ioo (-(t n + 1)) (t n + 1)) (A n)) {r : ℝ}
    (h0 : ∀ᶠ n in l, ∀ p, r < N.cylinder.time p → N.cylinder.time p < t n →
      N.perturbation.equation (A n) p = 0) {A' : ι → ℝ × N.Slice → FormSpace}
    (hA' : ∀ n, N.bundle.cylinder.IsConnection (A' n))
    (hAA' : ∀ n p, N.cylinder.time p ≤ t n → A' n p = A n p) (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ p, N.bundle.cylinder.endDensity N.cylinder.time (A' n) p ∂N.frame.cylinder.volume ≤ C)
    {𝓠 : Set (Perturbation N.bundle.cylinder)} (h𝓠 : N.perturbation ∈ 𝓠) {δ : ℝ} (hδ : 0 < δ) :
    N.perturbation.IsApproximateSolution 𝓠 N.cylinder.time δ l A' := by
  obtain ⟨K, hK⟩ := SliceTerm.exists_add_combination_bound_le R N.term
  have hτ : Continuous N.cylinder.time := N.cylinder.isEndSystem.contMDiff.continuous
  have hloc {n : ι} {p : ℝ × N.Slice} (hn : 0 < t n) (hp : N.cylinder.time p < t n) :
      ∀ᶠ s in 𝓝 p.1, ∀ y, A' n (s, y) = A n (s, y) :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (abs_fst_lt hn hp)).mono
      fun s hs y => hAA' n (s, y) ((N.time_le_iff hn.le (s, y)).2 hs.le)
  -- the self-dual curvature
  have h1 : ∀ᶠ n in l, ∀ p, N.cylinder.time p < t n → ∀ i,
      ‖N.bundle.cylinder.selfDualCurvature (A' n) i p‖ ≤ K := by
    filter_upwards [hA, ht.eventually_gt_atTop 0,
      hc.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)] with n hA hn hc p hp i
    have h1 : A' n =ᶠ[𝓝 p] A n :=
      (continuous_fst.tendsto p).eventually (hloc hn hp) |>.mono fun q hq => hq q.2
    have h2 := hA.selfDualCurvature_add p.1 (abs_lt.1 (abs_fst_lt hn hp)) p.2 i
    have h3 : N.bundle.cylinder.selfDualCurvature (A' n) i p =
        N.bundle.cylinder.selfDualCurvature (A n) i p := by
      simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]
    rw [h3, eq_neg_of_add_eq_zero_left h2, norm_neg]
    exact ((PiLp.norm_apply_le _ i).trans (enorm_le_coe.1 ((N.term + combination R (c n)).enorm_le
      p.2 (hA.isConnection.isConnectionPath_timeSlice.isConnection p.1)))).trans
        (NNReal.coe_le_coe.2 (hK _ hc).1)
  have hV (p : ℝ × N.Slice) : {q | N.cylinder.time q < N.cylinder.time p + 1} ∈ 𝓝 p :=
    (isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (N.cylinder.time p))
  refine ⟨hA', hE, fun p => ⟨K, _, hV p, ?_⟩, ⟨K, fun p _ => ?_⟩, r, fun s => ?_⟩
  · filter_upwards [h1, ht.eventually_gt_atTop (N.cylinder.time p + 1)] with n hn hp q hq i
    exact (hn q (lt_trans hq hp) i).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨V, hVp, hVv⟩ := N.frame.cylinder.exists_volume_le p one_pos
    obtain ⟨W, hWV, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem (hV p) hVp)
    refine ⟨W, hWo.mem_nhds hpW, ?_, fun q hq => ?_⟩
    · filter_upwards [h1, ht.eventually_gt_atTop (N.cylinder.time p + 1)] with n hn hp q hq i
      exact hn q (lt_trans (hWV hq).1 hp) i
    · have h2 : Continuous fun c : κ → ℝ => ((∑ j, ‖c j‖₊ * (R j).bound : ℝ≥0) : ℝ≥0∞) := by
        fun_prop
      have h3 := (h2.tendsto' 0 0 (by simp)).comp hc
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
        (.of_forall fun _ => zero_le) ?_
      filter_upwards [hA, ht.eventually_gt_atTop 0,
        ht.eventually_gt_atTop (N.cylinder.time p + 1)] with n hA hn hp
      refine (eLpNorm_le_of_ae_enorm_bound (C := ((∑ j, ‖c n j‖₊ * (R j).bound : ℝ≥0) : ℝ≥0∞))
        ?_).trans (mul_le_of_le_one_right zero_le ?_)
      · refine (ae_restrict_mem hWo.measurableSet).mono fun x hx => ?_
        have hx' : N.cylinder.time x < t n := lt_trans (hWV hx).1 hp
        rw [equation_congr (hloc hn hx')]
        exact enorm_equation_le hA (abs_lt.1 (abs_fst_lt hn hx'))
      · rw [Measure.restrict_apply_univ]
        exact ENNReal.rpow_le_one ((measure_mono fun x hx => (hWV hx).2).trans hVv) (by positivity)
  · filter_upwards [h0, ht.eventually_gt_atTop 0, ht.eventually_gt_atTop s] with n h0 hn hs
    refine ⟨_, h𝓠, fun p hp hps => ?_⟩
    rw [equation_congr (hloc hn (hps.trans hs))]
    exact h0 p hp (hps.trans hs)

/-- The energy of solutions for small multiples of other terms. -/
private theorem exists_lintegral_le {l : Filter ι} (hc : Tendsto c l (𝓝 0)) {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop)
    (hA : ∀ᶠ n in l, (N.term + combination R (c n)).IsSolutionOn (Ioo (-ρ n) (ρ n)) (A n))
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in (-ρ n)..(ρ n), N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ p in {p | N.cylinder.time p < ρ n - 1},
      N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume ≤ C := by
  obtain ⟨C, hC⟩ := hE
  obtain ⟨K, hK⟩ := SliceTerm.exists_add_combination_bound_le R N.term
  have h1 : N.frame.cylinder.volume (Icc (-1) 1 ×ˢ univ) < ⊤ :=
    (isCompact_Icc.prod isCompact_univ).measure_lt_top
  refine ⟨(3 * ENNReal.ofReal C + 2 * K ^ 2 *
    N.frame.cylinder.volume (Icc (-1) 1 ×ˢ univ)).toNNReal, ?_⟩
  filter_upwards [hC, hA, hρ.eventually_gt_atTop 1,
    hc.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)] with n hC hA hn hc
  rw [ENNReal.coe_toNNReal (by finiteness)]
  refine (lintegral_mono_set fun p (hp : N.cylinder.time p < ρ n - 1) => ?_).trans
    ((lintegral_endDensity_le (N := { N with term := N.term + combination R (c n) })
      (by linarith) hA).trans (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hC))
        (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
          (ENNReal.coe_le_coe.2 (hK _ hc).1) 2)) le_rfl)))
  exact ⟨abs_lt.1 ((abs_fst_lt (by linarith) hp).trans_le (by linarith)), mem_univ _⟩

/-- Where there is little energy, solutions for small multiples of directions are solutions. -/
private theorem exists_equation_eq_zero [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (hR : ∀ j, N.term.IsDirection (R j)) {l : Filter ι} (hc : Tendsto c l (𝓝 0)) {ρ t : ι → ℝ}
    (hρ : ∀ r, ∀ᶠ n in l, t n + r ≤ ρ n)
    (hA : ∀ᶠ n in l, (N.term + combination R (c n)).IsSolutionOn (Ioo (-ρ n) (ρ n)) (A n))
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ p in {p | R < N.cylinder.time p ∧ N.cylinder.time p < t n + r},
        N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume ≤
          ENNReal.ofReal δ) :
    ∃ r₀, ∀ r, ∀ᶠ n in l, ∀ p, r₀ < N.cylinder.time p → N.cylinder.time p < t n + r →
      N.perturbation.equation (A n) p = 0 := by
  obtain ⟨ε, hε, hV⟩ := hN.exists_toFun_eq_zero hR
  obtain ⟨r₀, hr₀⟩ := hq ε hε
  refine ⟨max r₀ 0 + 1, fun r => ?_⟩
  filter_upwards [hc.eventually hV, hr₀ (r + 2), hA, hρ (r + 2)] with n hV hE hA hρ p hp hp'
  have h0 : 0 ≤ max r₀ 0 := le_max_right _ _
  have h1 : |p.1| < t n + r + 1 := abs_fst_lt (by linarith) hp'
  have h2 : max r₀ 0 + 1 + 1 < |p.1| :=
    not_le.1 ((N.time_le_iff (by linarith) p).not.1 (not_le.2 hp))
  have h3 {q : ℝ × N.Slice} (hq : q.1 ∈ Ioo (p.1 - 1) (p.1 + 1)) :
      max r₀ 0 < N.cylinder.time q ∧ N.cylinder.time q < t n + (r + 2) := by
    have h3 : |q.1 - p.1| < 1 := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h4 := abs_sub_abs_le_abs_sub q.1 p.1
    have h5 := abs_sub_abs_le_abs_sub p.1 q.1
    rw [abs_sub_comm] at h5
    refine ⟨not_le.1 ((N.time_le_iff h0 q).not.2 (not_le.2 (by linarith))), ?_⟩
    exact ((N.time_le_iff (T := t n + r + 1) (by linarith) q).2 (by linarith)).trans_lt
      (by linarith)
  have h4 := hV (A n) p.1 (hA.mono (Ioo_subset_Ioo (by linarith [neg_abs_le p.1])
    (by linarith [le_abs_self p.1]))) ?_
  · refine (SliceTerm.line_equation_eq_zero_iff p).2 ?_
    rw [← SliceTerm.add_combination_toFun (c n) h4]
    exact hA.selfDualCurvature_add p.1 (abs_lt.1 (by linarith)) p.2
  · rw [← ENNReal.ofReal_le_ofReal_iff hε.le, SliceTerm.ofReal_integral_sliceEnergy hA.isConnection]
    refine le_trans ?_ hE
    refine (setLIntegral_congr_fun (measurableSet_Ioo.prod .univ) fun q hq => ?_).trans_le
      (lintegral_mono_set fun q hq => ⟨(le_max_left _ _).trans_lt (h3 hq.1).1, (h3 hq.1).2⟩)
    exact congrArg ENNReal.ofReal (if_pos (h0.trans_lt (h3 hq.1).1)).symm

/-- **Solutions for small multiples of directions** with bounded energy on longer and longer pieces
of the cylinder converge to a trajectory, up to bubbles, in windows near whose ends they have less
and less energy. -/
theorem exists_isTrajectoryLimit_add [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (hR : ∀ j, N.term.IsDirection (R j)) {l : Ultrafilter ι} (hc : Tendsto c l (𝓝 0)) {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) (hAc : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (hA : ∀ᶠ n in l, (N.term + combination R (c n)).IsSolutionOn (Ioo (-ρ n) (ρ n)) (A n))
    (hE : ∃ C, ∀ᶠ n in l, ∫ t in (-ρ n)..(ρ n), N.bundle.sliceEnergy (A n) t ≤ C) :
    ∃ T : ι → ℝ, Tendsto T l atTop ∧ (∀ r, ∀ᶠ n in l, T n + r ≤ ρ n) ∧ ∃ s s' B k,
      N.IsTrajectoryLimit l A T s s' B k ∧ N.IsCalmAt l A (fun n => -T n) s ∧
        N.IsCalmAt l A T s' := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨C, hC⟩ := exists_lintegral_le hc hρ hA hE
  obtain ⟨t, ht, htρ, hq⟩ := N.cylinder.exists_quiet (ρ := fun n => ρ n - 1)
    (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hρ) hAc ⟨C, hC⟩
  have htρ' (r : ℝ) : ∀ᶠ n in l, t n + r ≤ ρ n := (htρ r).mono fun n hn => by linarith
  obtain ⟨r₀, hr₀⟩ := exists_equation_eq_zero hN hR hc htρ' hA hq
  have hQ (k : Fin 1 ⊕ Fin 1) :
      (N.cylinder.toEnd k).IsSliceTermAfter N.perturbation.toFun r₀ := by
    intro A _ t y _
    rcases k with k | k <;> exact one_smul ℝ _
  obtain ⟨u, B, m, hB, hBs, hBu, hBi, hBc, hBn, hBm⟩ := N.cylinder.exists_limit_before
    N.exists_time_pos hN' hQ ht hAc hr₀ ⟨C, by
      filter_upwards [hC, htρ 1] with n hn hn'
      exact (lintegral_mono_set fun p (hp : N.cylinder.time p ≤ t n) =>
        hp.trans_lt (by linarith)).trans hn⟩ hq
    fun A' hA' hAA' hE' δ hδ => isApproximateSolution hc ht (by
      filter_upwards [hA, htρ' 1] with n hA hn
      exact hA.mono (Ioo_subset_Ioo (neg_le_neg hn) hn)) (by simpa using hr₀ 0) hA' hAA' hE'
        (show N.perturbation ∈ {Q | ∀ k, (N.cylinder.toEnd k).IsSliceTermAfter Q.toFun r₀} from hQ)
          hδ
  have hBe (C : Unit → (ℝ × N.Slice → FormSpace) → Unit) :
      ((N.family Unit).problem C).equation ((), B) = 0 :=
    (equation_family_eq_zero_iff_isSolutionOn hB.1).2 ⟨hB.1, fun t _ y =>
      (SliceTerm.line_equation_eq_zero_iff (t, y)).1
        (congrFun (Perturbation.isSolution_iff.1 hBs).2 _)⟩
  exact exists_isTrajectoryLimit_of_isLimitBefore (C := fun _ _ => ()) ht htρ' hAc hq {
    tendsto_fst := tendsto_const_nhds
    isField := hB
    equation_eq_zero := hBe _
    mem_withLimits := hBu
    integrable := hBi
    tendsto_charge := hBc
    exists_isNear := fun {δ} hδ => hBn δ hδ
    exists_isClose := fun {δ} hm hδ => hBm hm δ hδ }

end FurtherProofs.InstantonKnot.SliceDatum

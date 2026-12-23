/-
The half necks stretched onto the neck without its middle disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckSqueeze

/-!
# The stretch of the half necks

The two ends of a neck, before they are joined, are stretched until they meet in the middle disc.
Only a small part of the ends near their surface moves.

## Main definitions

* `neckBox`: a box around the neck.
* `neckCore s`: the part of the neck in which points move and to which they move.
* `IsNeckSqueeze s J`: the map `J` stretches the ends of the neck.

## Main results

* `exists_isNeckSqueeze`: there is such a map.
* `IsNeckSqueeze.eq_or_mem_neckCore`: a point stays or moves to a point of the core.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- A box around the neck. -/
def neckBox : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 0 ^ 2 + q 1 ^ 2 ≤ 8 / 5 ∧ |q 2| ≤ 3 / 4}

/-- The part of the neck in which points move when its ends are stretched. -/
def neckCore (s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | neck q ≤ 0 ∧ -s ≤ neckCut q ∧ |q 2| ≤ 5 / 8}

/-- The map `J` stretches the two ends of the neck onto the neck without its middle disc. The lines
of the fan in the ends go to lines, and points farther than `s` from the surface stay. -/
structure IsNeckSqueeze (s : ℝ) (J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  continuousOn : ContinuousOn J {q | neckCut q ≤ 0}
  smooth : ∀ q, neckCut q < 0 → ContDiffAt ℝ ∞ J q ∧ Function.Bijective (fderiv ℝ J q)
  injOn : InjOn J {q | neckCut q < 0}
  image : J '' {q | neckCut q < 0} = {q | neck q < 0 ∧ q 2 ≠ 0}
  wall : ∀ q, neckCut q = 0 → neck (J q) = 0 ∨ neck (J q) < 0 ∧ J q 2 = 0
  fixed : ∀ q, neckCut q ≤ -s ∨ 5 / 8 ≤ |q 2| → J q = q
  line : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ q, 0 < ε * q 2 → neckCut q < 0 → 0 < ε * J q 2 ∧
    (|q 2| ≤ 3 / 4 → ∃ c : ℝ, 0 < c ∧ fderiv ℝ J q (neckLine ε q) = c • neckLine ε (J q))
  disc : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ q, 0 < ε * q 2 → neckCut q = 0 → neck (J q) < 0 →
    ∃ J' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ 1 J' q ∧
      (∀ᶠ q' in 𝓝 q, neckCut q' = 0 → J q' = J' q') ∧
      ∀ w, fderiv ℝ neckCut q w = 0 → fderiv ℝ J' q w 2 = 0 ∧ (fderiv ℝ J' q w = 0 → w = 0)

/-- **The ends of a neck can be stretched.** -/
theorem exists_isNeckSqueeze {s : ℝ} (hs : 0 < s) :
    ∃ J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsNeckSqueeze s J := by
  obtain ⟨J, h1, h2, h3, h4, h5, h6, h7⟩ := exists_neckSqueeze hs
  exact ⟨J, h1, h2, h3, h4, h5, h6, fun ε hε q hq => (h7 ε hε q hq).1,
    fun ε hε q hq => (h7 ε hε q hq).2⟩

theorem isClosed_neckBox : IsClosed neckBox := by
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2| := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem isClosed_neckCore (s : ℝ) : IsClosed (neckCore s) := by
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2| := by fun_prop
  exact (isClosed_le contDiff_neck.continuous continuous_const).inter
    ((isClosed_le continuous_const contDiff_neckCut.continuous).inter
      (isClosed_le h2 continuous_const))

theorem neckCore_subset (s : ℝ) : neckCore s ⊆ neckBox := by
  rintro q ⟨h1, -, h3⟩
  refine ⟨?_, h3.trans (by norm_num)⟩
  have h4 : q 2 ^ 2 ≤ (5 / 8) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [neck] at h1
  linarith

/-- The box is bounded. -/
theorem isCompact_neckBox : IsCompact neckBox := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_neckBox
    ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset ?_)
  intro q ⟨h1, h2⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have h4 : q 2 ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- The lateral side of the box is off the neck. -/
theorem neck_pos_of_eq {q : EuclideanSpace ℝ (Fin 3)} (h1 : q 0 ^ 2 + q 1 ^ 2 = 8 / 5)
    (h2 : |q 2| ≤ 3 / 4) : 0 < neck q := by
  have h4 : q 2 ^ 2 ≤ (3 / 4) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [neck]
  linarith

/-- Points of the core are inner points of the box. -/
theorem neckBox_mem_nhds {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ neckCore s) :
    neckBox ∈ 𝓝 q := by
  have hqb := neckCore_subset s hq
  have h2 : q 0 ^ 2 + q 1 ^ 2 < 8 / 5 :=
    hqb.1.lt_of_ne fun h => (neck_pos_of_eq h hqb.2).not_ge hq.1
  have h3 : |q 2| < 3 / 4 := hq.2.2.trans_lt (by norm_num)
  have h4 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  have h5 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 2| := by fun_prop
  filter_upwards [h4.continuousAt (gt_mem_nhds h2), h5.continuousAt (gt_mem_nhds h3)]
    with q' ha hb using ⟨le_of_lt ha, le_of_lt hb⟩

/-- Points of the surface of the ends are limits of points inside. -/
theorem frequently_neckCut_neg {q : EuclideanSpace ℝ (Fin 3)} (hq : neckCut q ≤ 0) :
    ∃ᶠ q' in 𝓝 q, neckCut q' < 0 := by
  have hq2 : q 2 ≠ 0 := fun h => (neckCut_pos h).not_ge hq
  have hc : Continuous fun t : ℝ => (!₂[(1 - t) * q 0, (1 - t) * q 1, (1 + t) * q 2] :
      EuclideanSpace ℝ (Fin 3)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact (continuous_const.sub continuous_id).mul continuous_const
    · exact (continuous_const.add continuous_id).mul continuous_const
  have h0 : (!₂[(1 - 0) * q 0, (1 - 0) * q 1, (1 + 0) * q 2] : EuclideanSpace ℝ (Fin 3)) = q := by
    ext i
    fin_cases i <;> simp
  have ht : Tendsto (fun t : ℝ => (!₂[(1 - t) * q 0, (1 - t) * q 1, (1 + t) * q 2] :
      EuclideanSpace ℝ (Fin 3))) (𝓝[>] 0) (𝓝 q) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [h0] at this
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  refine lt_of_lt_of_le ?_ hq
  have h3 : q 2 ^ 2 < ((1 + t) * q 2) ^ 2 := by
    rw [mul_pow]
    exact lt_mul_of_one_lt_left (by positivity) (one_lt_pow₀ (by linarith [ht.1]) two_ne_zero)
  have h1 : Real.smoothTransition (2 - 8 * ((1 + t) * q 2) ^ 2) ≤
      Real.smoothTransition (2 - 8 * q 2 ^ 2) := Real.smoothTransition.monotone (by linarith)
  have h6 : (1 - t) ^ 2 ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
  have h4 : ((1 - t) * q 0) ^ 2 ≤ q 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) h6
  have h5 : ((1 - t) * q 1) ^ 2 ≤ q 1 ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) h6
  simp only [neckCut, neck, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

namespace IsNeckSqueeze

variable {s : ℝ} {J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- Off the core the map does nothing. -/
theorem eq_self (hJ : IsNeckSqueeze s J) {q : EuclideanSpace ℝ (Fin 3)} (hq : neckCut q ≤ 0)
    (hc : q ∉ neckCore s) : J q = q := by
  refine hJ.fixed q ?_
  by_contra h
  push Not at h
  exact hc ⟨(neck_le_neckCut q).trans hq, h.1.le, h.2.le⟩

/-- **A point stays or moves to a point of the core.** -/
theorem eq_or_mem_neckCore (hJ : IsNeckSqueeze s J) (hs : 0 < s) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : neckCut q ≤ 0) : J q = q ∨ J q ∈ neckCore s := by
  have key : ∀ q, neckCut q < 0 → J q = q ∨ J q ∈ neckCore s := fun q hq => by
    have h1 : J q ∈ {q | neck q < 0 ∧ q 2 ≠ 0} := hJ.image ▸ mem_image_of_mem J hq
    by_contra h
    push Not at h
    have h2 : neckCut (J q) < -s ∨ 5 / 8 < |J q 2| := by
      by_contra h2
      push Not at h2
      exact h.2 ⟨h1.1.le, h2.1, h2.2⟩
    have h3 : neckCut (J q) < 0 := by
      rcases h2 with h2 | h2
      · linarith
      · exact neckCut_eq_neck (by linarith : 1 / 2 ≤ |J q 2|) ▸ h1.1
    exact h.1 (hJ.injOn h3 hq (hJ.fixed _ (h2.imp le_of_lt le_of_lt)))
  have h1 : ∃ᶠ q' in 𝓝[{q | neckCut q ≤ 0}] q, J q' = q' ∨ J q' ∈ neckCore s := by
    refine frequently_nhdsWithin_iff.2 ((frequently_neckCut_neg hq).mono fun q' hq' => ?_)
    exact ⟨key q' hq', le_of_lt hq'⟩
  have hc : Tendsto J (𝓝[{q | neckCut q ≤ 0}] q) (𝓝 (J q)) := hJ.continuousOn q hq
  rcases frequently_or_distrib.1 h1 with h2 | h2
  · have h3 : Tendsto (fun q' => J q' - q') (𝓝[{q | neckCut q ≤ 0}] q) (𝓝 (J q - q)) :=
      hc.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact .inl (sub_eq_zero.1 (isClosed_singleton.mem_of_frequently_of_tendsto
      (h2.mono fun q' hq' => sub_eq_zero.2 hq') h3))
  · exact .inr ((isClosed_neckCore s).mem_of_frequently_of_tendsto h2 hc)

/-- The map keeps the box. -/
theorem mem_neckBox (hJ : IsNeckSqueeze s J) (hs : 0 < s) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : neckCut q ≤ 0) (hb : q ∈ neckBox) : J q ∈ neckBox :=
  (hJ.eq_or_mem_neckCore hs hq).elim (fun h => h.symm ▸ hb) fun h => neckCore_subset s h

/-- Each end stays in its half of the neck, whose middle disc included. -/
theorem mul_nonneg_of_pos (hJ : IsNeckSqueeze s J) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : neckCut q ≤ 0) (hq2 : 0 < ε * q 2) : 0 ≤ ε * J q 2 := by
  have hc : Tendsto (fun q => ε * J q 2) (𝓝[{q | neckCut q ≤ 0}] q) (𝓝 (ε * J q 2)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
      (hJ.continuousOn q hq)).const_mul ε
  have hpos : ∀ᶠ q' : EuclideanSpace ℝ (Fin 3) in 𝓝 q, 0 < ε * q' 2 :=
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).continuousAt
      (lt_mem_nhds hq2)
  refine isClosed_Ici.mem_of_frequently_of_tendsto ?_ hc
  refine frequently_nhdsWithin_iff.2 (((frequently_neckCut_neg hq).and_eventually hpos).mono
    fun q' hq' => ?_)
  exact ⟨(hJ.line ε hε q' hq'.2 hq'.1).1.le, le_of_lt hq'.1⟩

end IsNeckSqueeze

end FurtherProofs.KuperbergFramed

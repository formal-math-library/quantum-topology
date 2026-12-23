/-
Morse string links close to a given string link, with their first derivatives.
-/
import Canon.Lemmas.Reidemeister.GenericOpen
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Tangle.OfStrands
import Canon.Tangle.StringLink
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Approximation of string links by Morse string links

The heights along the strings are moved by `t (1 - t) (ε (2 t - 1) + b (1 - t) ^ N)`, which keeps
the end points and, for `0 < ε` and `|b| ≤ ε / 2`, pushes both ends of every string into the box.
For generic small `ε` the new slopes at the ends do not vanish; for large `N` the same holds where
the derivative of `t (1 - t) ^ (N + 1)` vanishes; and then all critical points are nondegenerate
unless `b` is a critical value of a function of one variable, which happens for a null set of `b`.

## Main results

* `TangleB.IsStringLink.exists_isMorse_near`: a Morse string link near a string link.
* `TangleB.IsStringLink.exists_seq_isMorse`: a sequence of Morse string links tending to a
  string link uniformly with the first derivatives.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Real

/-- The image of a set on which the derivative of a function of one variable vanishes is null. -/
theorem volume_image_eq_zero_of_hasDerivAt_zero {g : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivAt g 0 t) : volume (g '' s) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => ?_) fun t _ => ?_
  · simpa using (h t ht).hasFDerivAt.hasFDerivWithinAt (s := s)
  · simp

end Real

namespace TangleB

variable {n : ℕ}

/-- The change of height with the parameters `ε`, `b` and `N`. -/
def heightPert (ε b : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  t * (1 - t) * (ε * (2 * t - 1) + b * (1 - t) ^ N)

/-- The change of height is smooth. -/
theorem contDiff_heightPert (ε b : ℝ) (N : ℕ) : ContDiff ℝ ∞ (heightPert ε b N) := by
  unfold heightPert
  fun_prop

/-- The change of height is bounded by the sum of the sizes of its parameters. -/
theorem abs_heightPert_le (ε b : ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |heightPert ε b N t| ≤ |ε| + |b| := by
  obtain ⟨h0, h1⟩ := ht
  have hp : t * (1 - t) ≤ 1 := by nlinarith
  have hp0 : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
  have hq : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hr0 : 0 ≤ (1 - t) ^ N := pow_nonneg (by linarith) N
  have hr : (1 - t) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hs : |ε * (2 * t - 1) + b * (1 - t) ^ N| ≤ |ε| + |b| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hq
    · rw [abs_mul, abs_of_nonneg hr0]
      exact mul_le_of_le_one_right (abs_nonneg _) hr
  rw [heightPert, abs_mul, abs_of_nonneg hp0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans hs

/-- The derivative of the change of height. -/
theorem hasDerivAt_heightPert (ε b : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (heightPert ε b N)
      (ε * (6 * t - 1 - 6 * t ^ 2) + b * ((1 - t) ^ N * (1 - (N + 2) * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
  have h3 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - t) + t * -1) t :=
    (hasDerivAt_id t).mul h1
  refine (h3.mul ((h2.const_mul ε).add ((h1.pow N).const_mul b))).congr_deriv ?_
  simp only [Pi.add_apply]
  cases N with
  | zero => simp; ring
  | succ N => simp [pow_succ]; ring

/-- The derivative of the change of height is bounded in terms of its parameters. -/
theorem abs_deriv_heightPert_le (ε b : ℝ) (N : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |deriv (heightPert ε b N) t| ≤ 2 * |ε| + (N + 2) * |b| := by
  obtain ⟨h0, h1⟩ := ht
  rw [(hasDerivAt_heightPert ε b N t).deriv]
  have hA : |6 * t - 1 - 6 * t ^ 2| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hr0 : 0 ≤ (1 - t) ^ N := pow_nonneg (by linarith) N
  have hr : (1 - t) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hB : |1 - ((N : ℝ) + 2) * t| ≤ (N : ℝ) + 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hA (abs_nonneg _)
  · rw [abs_mul, abs_mul, abs_of_nonneg hr0, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hr).trans hB) (abs_nonneg _)

/-- A function on `[0, 1]` that takes its values strictly inside `(0, h)` between the ends, `h` at
`0` and `0` at `1`, keeps doing so after a small change of height with `|b| ≤ ε / 2`. -/
theorem add_heightPert_mem_Ioo {z : ℝ → ℝ} {h m ε b : ℝ} {N : ℕ}
    (hz : ∀ t ∈ Ioo (0 : ℝ) 1, z t ∈ Ioo 0 h) (hlo : ∀ t ∈ Icc (0 : ℝ) (3 / 4), m ≤ z t)
    (hhi : ∀ t ∈ Icc (1 / 4 : ℝ) 1, z t ≤ h - m) (hε : 0 < ε) (hεm : 2 * ε < m)
    (hb : |b| ≤ ε / 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    z t + heightPert ε b N t ∈ Ioo 0 h := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨z0, z1⟩ := hz t ⟨h0, h1⟩
  have hp := abs_le.1 (abs_heightPert_le ε b N (t := t) ⟨h0.le, h1.le⟩)
  rw [abs_of_pos hε] at hp
  have hb' : |b * (1 - t) ^ N| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) N)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by linarith) (by linarith))).trans hb
  have hb'' := abs_le.1 hb'
  have hp0 : 0 ≤ t * (1 - t) := mul_nonneg h0.le (by linarith)
  constructor
  · rcases le_or_gt t (3 / 4) with h' | h'
    · have := hlo t ⟨h0.le, h'⟩
      linarith [hp.1]
    · have h2 : 0 ≤ ε * (2 * t - 1) + b * (1 - t) ^ N := by nlinarith [hb''.1]
      have := mul_nonneg hp0 h2
      rw [heightPert]
      linarith
  · rcases le_or_gt (1 / 4) t with h' | h'
    · have := hhi t ⟨h', h1.le⟩
      linarith [hp.2]
    · have h2 : ε * (2 * t - 1) + b * (1 - t) ^ N ≤ 0 := by nlinarith [hb''.2]
      have := mul_nonpos_of_nonneg_of_nonpos hp0 h2
      rw [heightPert]
      linarith

/-- For finitely many smooth functions there are arbitrarily small changes of height, with
`0 < ε` and `|b| ≤ ε / 2`, after which all their critical points in `[0, 1]` are nondegenerate. -/
theorem exists_heightPert_nondegenerate (z : Fin n → ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    {η : ℝ} (hη : 0 < η) :
    ∃ (ε b : ℝ) (N : ℕ), 0 < ε ∧ ε ≤ η ∧ |b| ≤ ε / 2 ∧ 2 * |ε| + (N + 2) * |b| ≤ η ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun t => z i t + heightPert ε b N t) t = 0 →
        deriv (deriv fun t => z i t + heightPert ε b N t) t ≠ 0 := by
  classical
  obtain ⟨ε, ⟨hε0, hε1⟩, hεF⟩ := ((Ioo_infinite (show (0 : ℝ) < η / 3 by positivity)).sdiff
    ((finite_range fun i => deriv (z i) 0).union (finite_range fun i => deriv (z i) 1))).nonempty
  simp only [mem_union, mem_range, not_or, not_exists] at hεF
  -- the slopes after the first change
  let f : Fin n → ℝ → ℝ := fun i t => deriv (z i) t + ε * (6 * t - 1 - 6 * t ^ 2)
  have hdz : ∀ i, Differentiable ℝ (deriv (z i)) := fun i =>
    (contDiff_infty_iff_deriv.1 (hz i)).2.differentiable (by simp)
  have hfd : ∀ i, Differentiable ℝ (f i) := fun i => by
    have := hdz i
    fun_prop
  have hf0 : ∀ i, f i 0 ≠ 0 := fun i h => hεF.1 i (by simp only [f] at h; linarith)
  have hf1 : ∀ i, f i 1 ≠ 0 := fun i h => hεF.2 i (by simp only [f] at h; linarith)
  -- the slopes do not vanish at the interior critical point of `t (1 - t) ^ (N + 1)`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, f i (1 / ((N : ℝ) + 2)) ≠ 0 := by
    have hlim : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact (eventually_all.2 fun i =>
      ((hfd i).continuous.tendsto 0).comp hlim |>.eventually_ne (hf0 i)).exists
  let r : ℝ → ℝ := fun t => (1 - t) ^ N * (1 - ((N : ℝ) + 2) * t)
  have hrd : Differentiable ℝ r := by fun_prop
  let g : Fin n → ℝ → ℝ := fun i t => -f i t / r t
  let bad : Set ℝ := ⋃ i, g i '' {t | r t ≠ 0 ∧ deriv (g i) t = 0}
  have hbad : volume bad = 0 := measure_iUnion_null fun i =>
    Real.volume_image_eq_zero_of_hasDerivAt_zero fun t ht => by
      have h := ((hfd i t).fun_neg.fun_div (hrd t) ht.1).hasDerivAt
      rwa [show deriv (fun y => -f i y / r y) t = 0 from ht.2] at h
  obtain ⟨β, hβ, hβε, hβη⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ ε / 2 ∧ ((N : ℝ) + 2) * β ≤ η / 3 :=
    ⟨min (ε / 2) (η / (3 * ((N : ℝ) + 2))), lt_min (by linarith) (by positivity),
      min_le_left _ _, by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
        field_simp⟩
  obtain ⟨b, ⟨hb0, hb1⟩, hbb⟩ : ∃ b ∈ Ioo (0 : ℝ) β, b ∉ bad := by
    by_contra hcon
    push Not at hcon
    have := measure_mono_null hcon hbad
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨ε, b, N, hε0, by linarith, by rw [abs_of_pos hb0]; linarith, ?_, ?_⟩
  · rw [abs_of_pos hε0, abs_of_pos hb0]
    have : ((N : ℝ) + 2) * b ≤ ((N : ℝ) + 2) * β := mul_le_mul_of_nonneg_left hb1.le (by positivity)
    linarith
  intro i t ht
  have hfun : deriv (fun t => z i t + heightPert ε b N t) = fun t => f i t + b * r t := by
    funext s
    rw [((((hz i).differentiable (by simp)) s).hasDerivAt.fun_add
      (hasDerivAt_heightPert ε b N s)).deriv]
    simp only [f, r]
    ring
  rw [hfun]
  intro hzero
  have hzero' : f i t + b * r t = 0 := hzero
  have hr : r t ≠ 0 := fun hr => by
    rw [hr, mul_zero, add_zero] at hzero'
    rcases mul_eq_zero.1 hr with h | h
    · exact hf1 i (by rwa [show t = 1 by linarith [pow_eq_zero_iff'.1 h |>.1]] at hzero')
    · refine hN i ?_
      rwa [show t = 1 / ((N : ℝ) + 2) by field_simp; linarith] at hzero'
  have hg : g i t = b := by
    simp only [g]
    rw [div_eq_iff hr]
    linarith
  have hg' : deriv (g i) t ≠ 0 := fun h => hbb (mem_iUnion.2 ⟨i, t, ⟨hr, h⟩, hg⟩)
  have hfr := (hfd i t).hasDerivAt
  have hrr := (hrd t).hasDerivAt
  rw [(hfr.fun_neg.fun_div hrr hr).deriv] at hg'
  rw [(hfr.fun_add (hrr.const_mul b)).deriv]
  intro h2
  refine hg' ?_
  rw [show deriv (f i) t = -(b * deriv r t) by linarith, show f i t = -(b * r t) by linarith]
  ring

/-- Distinct points of the arcs of a tangle are separated in proportion to the distance of their
parameters on one arc, and by a positive distance on different arcs. -/
theorem exists_arc_separation {c : ℕ} (T : TangleB n c) : ∃ κ : ℝ, 0 < κ ∧
    ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (i = i' → κ * |t - t'| ≤ ‖T.arc i t - T.arc i' t'‖) ∧
      (i ≠ i' → κ ≤ ‖T.arc i t - T.arc i' t'‖) ∧ κ ≤ ‖deriv (T.arc i) t‖ := by
  obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ), K = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ isCompact_Icc.prod isCompact_Icc
  have key : ∀ i, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ q ∈ K,
      κ ≤ ‖dslope (T.arc i) q.1 q.2‖ := by
    intro i
    have hc : Continuous fun q : ℝ × ℝ => ‖dslope (T.arc i) q.1 q.2‖ :=
      ((Reidemeister.continuous_dslope_of_contDiff (A := ℝ) (h := fun x : ℝ × ℝ => T.arc i x.2)
        (((T.arc_contDiff i).of_le (by simp)).comp contDiff_snd)).comp
          (by fun_prop : Continuous fun q : ℝ × ℝ => ((0 : ℝ), q.1, q.2))).norm
    obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn
      ⟨(0, 0), by rw [hK]; simp⟩ hc.continuousOn
    rw [hK] at hq₀
    have hpos : 0 < ‖dslope (T.arc i) q₀.1 q₀.2‖ := by
      rw [norm_pos_iff]
      by_cases h : q₀.2 = q₀.1
      · rw [h, dslope_same]
        exact T.arc_deriv_ne_zero i _ hq₀.1
      · rw [dslope_of_ne _ h, slope, vsub_eq_sub, smul_ne_zero_iff]
        refine ⟨inv_ne_zero (sub_ne_zero.2 h), sub_ne_zero.2 fun h' => h ?_⟩
        exact (T.arc_injective i i _ hq₀.2 _ hq₀.1 h').2
    filter_upwards [Ioc_mem_nhdsGT hpos] with κ hκ q hq using hκ.2.trans (hmin hq)
  have key2 : ∀ i i', i ≠ i' → ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ q ∈ K,
      κ ≤ ‖T.arc i q.1 - T.arc i' q.2‖ := by
    intro i i' hii
    have hc : Continuous fun q : ℝ × ℝ => ‖T.arc i q.1 - T.arc i' q.2‖ :=
      (((T.arc_contDiff i).continuous.comp continuous_fst).sub
        ((T.arc_contDiff i').continuous.comp continuous_snd)).norm
    obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn
      ⟨(0, 0), by rw [hK]; simp⟩ hc.continuousOn
    rw [hK] at hq₀
    have hpos : 0 < ‖T.arc i q₀.1 - T.arc i' q₀.2‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => hii (T.arc_injective i i' _ hq₀.1 _ hq₀.2 h).1)
    filter_upwards [Ioc_mem_nhdsGT hpos] with κ hκ q hq using hκ.2.trans (hmin hq)
  obtain ⟨κ, hκ, h1, h2⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((eventually_all.2 key).and (eventually_all.2 fun i => eventually_all.2 fun i' =>
      show ∀ᶠ κ in 𝓝[>] (0 : ℝ), i ≠ i' → ∀ q ∈ K, κ ≤ ‖T.arc i q.1 - T.arc i' q.2‖ from
        Filter.eventually_imp_distrib_left.2 (key2 i i')))).exists
  refine ⟨κ, hκ, fun i i' t ht t' ht' => ⟨?_, fun hii => h2 i i' hii (t, t')
    (by rw [hK]; exact ⟨ht, ht'⟩), ?_⟩⟩
  · rintro rfl
    rw [← sub_smul_dslope (T.arc i) t' t, norm_smul, Real.norm_eq_abs, mul_comm κ]
    exact mul_le_mul_of_nonneg_left (h1 i (t', t) (by rw [hK]; exact ⟨ht', ht⟩)) (abs_nonneg _)
  · simpa [dslope_same] using h1 i (t, t) (by rw [hK]; exact ⟨ht, ht⟩)

namespace IsStringLink

variable {p : Fin n → ℝ} {L : TangleB n 0}

/-- **A Morse string link near a string link**, with the same end points and the same height. -/
theorem exists_isMorse_near (hL : L.IsStringLink p) {η : ℝ} (hη : 0 < η) :
    ∃ T : TangleB n 0, T.IsStringLink p ∧ T.height = L.height ∧ T.IsMorse ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, dist (T.arc i t) (L.arc i t) ≤ η ∧
        dist (deriv (T.arc i) t) (deriv (L.arc i) t) ≤ η := by
  obtain ⟨κ, hκ, hsep⟩ := L.exists_arc_separation
  have hzc : ∀ i, Continuous (L.arcHeight i) := fun i => (L.contDiff_arcHeight i).continuous
  have hz0 : ∀ i, L.arcHeight i 0 = L.height ∧ L.arcHeight i 1 = 0 := fun i =>
    ⟨by simp [arcHeight, (hL.2 i).1], by simp [arcHeight, (hL.2 i).2]⟩
  have hzI : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, L.arcHeight i t ∈ Ioo 0 L.height := fun i t ht =>
    ⟨(L.arc_mem_openBox i t ht).2.2.2.2.1, (L.arc_mem_openBox i t ht).2.2.2.2.2⟩
  -- the distance of the middle parts of the strings to the faces
  obtain ⟨m, hm, hlo, hhi⟩ : ∃ m : ℝ, 0 < m ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) (3 / 4), m ≤ L.arcHeight i t) ∧
      ∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) 1, L.arcHeight i t ≤ L.height - m := by
    have h1 : ∀ i, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) (3 / 4), m ≤ L.arcHeight i t := by
      intro i
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.2 (by norm_num : (0 : ℝ) ≤ 3 / 4)) (hzc i).continuousOn
      have hpos : 0 < L.arcHeight i t₀ := by
        rcases ht₀.1.eq_or_lt with h | h
        · rw [← h, (hz0 i).1]; exact L.height_pos
        · exact (hzI i t₀ ⟨h, by linarith [ht₀.2]⟩).1
      filter_upwards [Ioc_mem_nhdsGT hpos] with κ hκ t ht using hκ.2.trans (hmin ht)
    have h2 : ∀ i, ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (1 / 4 : ℝ) 1,
        L.arcHeight i t ≤ L.height - m := by
      intro i
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.2 (by norm_num : (1 / 4 : ℝ) ≤ 1)) (hzc i).continuousOn
      have hpos : 0 < L.height - L.arcHeight i t₀ := by
        rcases ht₀.2.eq_or_lt with h | h
        · rw [h, (hz0 i).2, sub_zero]; exact L.height_pos
        · linarith [(hzI i t₀ ⟨by linarith [ht₀.1], h⟩).2]
      filter_upwards [Ioc_mem_nhdsGT hpos] with κ hκ t ht
      linarith [hκ.2, show L.arcHeight i t ≤ L.arcHeight i t₀ from hmax ht]
    obtain ⟨m, hm, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_all.2 h1).and (eventually_all.2 h2))).exists
    exact ⟨m, hm, h⟩
  obtain ⟨η', hη', hη'η, hη'm, hη'κ⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η / 2 ∧ η' ≤ m / 3 ∧ η' ≤ κ / 5 :=
    ⟨min (η / 2) (min (m / 3) (κ / 5)), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ε, b, N, hε, hεη, hb, hd, hnd⟩ :=
    exists_heightPert_nondegenerate L.arcHeight L.contDiff_arcHeight hη'
  let γ : Fin n → ℝ → ℝ × ℝ × ℝ := fun i t => L.arc i t + (0, 0, heightPert ε b N t)
  have hδ : ∀ t ∈ Icc (0 : ℝ) 1, ‖((0, 0, heightPert ε b N t) : ℝ × ℝ × ℝ)‖ ≤ 2 * η' := by
    intro t ht
    have := abs_heightPert_le ε b N ht
    rw [abs_of_pos hε] at this
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  have hγd : ∀ i t, HasDerivAt (γ i)
      (deriv (L.arc i) t + (0, 0, deriv (heightPert ε b N) t)) t := fun i t =>
    (((L.arc_contDiff i).differentiable (by simp)) t).hasDerivAt.add
      ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
        (hasDerivAt_heightPert ε b N t).differentiableAt.hasDerivAt))
  have hδd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖((0, 0, deriv (heightPert ε b N) t) : ℝ × ℝ × ℝ)‖ ≤ η' := by
    intro t ht
    have := abs_deriv_heightPert_le ε b N ht
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs]
    exact max_le hη'.le (max_le hη'.le (this.trans hd))
  have hinj : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      γ i t = γ i' t' → i = i' ∧ t = t' := by
    intro i i' t ht t' ht' heq
    have hsub : L.arc i t - L.arc i' t' =
        (0, 0, heightPert ε b N t') - (0, 0, heightPert ε b N t) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm ((0, 0, _) : ℝ × ℝ × ℝ)]
      exact heq
    have hii : i = i' := by
      by_contra hii
      have h1 := (hsep i i' t ht t' ht').2.1 hii
      rw [hsub] at h1
      linarith [norm_sub_le ((0, 0, heightPert ε b N t') : ℝ × ℝ × ℝ) (0, 0, heightPert ε b N t),
        hδ t ht, hδ t' ht']
    refine ⟨hii, ?_⟩
    have h1 := (hsep i i' t ht t' ht').1 hii
    have h2 : |heightPert ε b N t' - heightPert ε b N t| ≤ η' * |t' - t| :=
      (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun s _ => (hasDerivAt_heightPert ε b N s).differentiableAt)
        (fun s hs => (abs_deriv_heightPert_le ε b N hs).trans hd) ht ht'
    rw [hsub] at h1
    simp only [Prod.norm_def, Prod.mk_sub_mk, sub_zero, norm_zero, Real.norm_eq_abs] at h1
    have h3 : κ * |t - t'| ≤ η' * |t' - t| :=
      h1.trans (max_le (by positivity) (max_le (by positivity) h2))
    rw [abs_sub_comm t' t] at h3
    by_contra hne
    have := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith
  have hbox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ openBox 1 L.height := by
    intro i t ht
    obtain ⟨a1, a2, a3, a4, -, -⟩ := L.arc_mem_openBox i t ht
    obtain ⟨a5, a6⟩ := add_heightPert_mem_Ioo (N := N) (hzI i) (hlo i) (hhi i) hε
      (by linarith) hb ht
    rw [hL.1] at a2
    simpa [γ, openBox, arcHeight] using ⟨a1, a2, a3, a4, a5, a6⟩
  have hend : ∀ i, γ i 0 = (p i, 0, L.height) ∧ γ i 1 = (p i, 0, 0) := fun i => by
    constructor <;> simp [γ, heightPert, (hL.2 i).1, (hL.2 i).2]
  have hmem : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := fun i => by
    have := L.arc_zero_mem i
    rw [(hL.2 i).1, hL.1] at this
    exact ⟨this.1, this.2.1⟩
  refine ⟨ofStrands 1 L.height one_pos L.height_pos γ
    (fun i => (L.arc_contDiff i).add (contDiff_const.prodMk
      (contDiff_const.prodMk (contDiff_heightPert ε b N))))
    (fun i t ht h0 => ?_) hinj hbox
    (fun i => by rw [(hend i).1]; exact ⟨(hmem i).1, (hmem i).2, rfl, Or.inr rfl⟩)
    (fun i => by rw [(hend i).2]; exact ⟨(hmem i).1, (hmem i).2, rfl, Or.inl rfl⟩),
    ⟨rfl, hend⟩, rfl, ⟨fun i s hs => ?_, fun j => j.elim0⟩, fun i t ht => ?_⟩
  · rw [(hγd i t).deriv, add_eq_zero_iff_eq_neg] at h0
    have := (hsep i i t ht t ht).2.2
    rw [h0, norm_neg] at this
    linarith [hδd t ht]
  · exact hnd i s hs
  · constructor
    · show dist (γ i t) (L.arc i t) ≤ η
      rw [dist_eq_norm, add_sub_cancel_left]
      linarith [hδ t ht]
    · show dist (deriv (γ i) t) _ ≤ η
      rw [(hγd i t).deriv, dist_eq_norm, add_sub_cancel_left]
      linarith [hδd t ht]

/-- **A string link is the limit of Morse string links** over the same end points and of the same
height, uniformly on `[0, 1]` together with the velocities of the strings. -/
theorem exists_seq_isMorse (hL : L.IsStringLink p) :
    ∃ T : ℕ → TangleB n 0,
      (∀ k, (T k).IsStringLink p ∧ (T k).height = L.height ∧ (T k).IsMorse) ∧
      ∀ η > 0, ∀ᶠ k in atTop, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        dist ((T k).arc i t) (L.arc i t) < η ∧
          dist (deriv ((T k).arc i) t) (deriv (L.arc i) t) < η := by
  choose T h1 h2 h3 h4 using fun k : ℕ =>
    hL.exists_isMorse_near (η := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨T, fun k => ⟨h1 k, h2 k, h3 k⟩, fun η hη => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hη] with k hk i t ht
  exact ⟨((h4 k i t ht).1).trans_lt hk, ((h4 k i t ht).2).trans_lt hk⟩

end IsStringLink

end TangleB

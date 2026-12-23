/-
A tube between two sheets of the zero set of a map in normal form.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A tube along a chord

Let `q` be a smooth map on `ℝ × (ℝᵏ × V)` which near the ends of the chord `[-1, 1] × 0` is
`(u, t, v) ↦ (1 - u ^ 2, v)` and whose first component is positive between them.  Its zero set has
two sheets `u = ± 1`, `v = 0`.  It is changed near the chord such that the two sheets are joined by
the tube `u ^ 2 + c t = 1`, `v = 0`, where `c` is a bump with values greater than `1`.

## Main results

* `HandleCalculus.Gompf.tubeProfile`: the bump, as a function of the norm.
* `HandleCalculus.Gompf.exists_tube_model`: the changed map.
-/

open Set Metric Function Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus.Gompf

/-- A bump as a function of the norm: it decreases from `2` to `0`, which it reaches at `r`. -/
def tubeProfile (r x : ℝ) : ℝ := 2 * Real.smoothTransition (2 * (1 - x ^ 2 / r ^ 2))

/-- The bump is continuous. -/
theorem continuous_tubeProfile (r : ℝ) : Continuous (tubeProfile r) :=
  continuous_const.mul (Real.smoothTransition.continuous.comp (by fun_prop))

/-- The bump is nonnegative. -/
theorem tubeProfile_nonneg (r x : ℝ) : 0 ≤ tubeProfile r x :=
  mul_nonneg zero_le_two (Real.smoothTransition.nonneg _)

/-- The bump is `2` at the origin. -/
theorem tubeProfile_zero (r : ℝ) : tubeProfile r 0 = 2 := by
  simp [tubeProfile, Real.smoothTransition.one_of_one_le]

/-- The bump is `0` from `r` on. -/
theorem tubeProfile_of_le {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) : tubeProfile r x = 0 := by
  rw [tubeProfile, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : 1 ≤ x ^ 2 / r ^ 2 := (one_le_div (by positivity)).2 (pow_le_pow_left₀ hr.le hx 2)
  linarith

/-- The bump decreases. -/
theorem antitoneOn_tubeProfile (r : ℝ) : AntitoneOn (tubeProfile r) (Ici 0) := fun x hx y _ hxy =>
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by
    have := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) (sq_nonneg r)
    linarith)) zero_le_two

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The bump is a smooth function of a vector. -/
theorem contDiff_tubeProfile_norm (r : ℝ) :
    ContDiff ℝ ∞ fun t : EuclideanSpace ℝ (Fin k) => tubeProfile r ‖t‖ :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))))

/-- The bump is not stationary where it is `1`. -/
theorem fderiv_tubeProfile_norm_ne_zero {r : ℝ} (hr : 0 < r) {t : EuclideanSpace ℝ (Fin k)}
    (ht : tubeProfile r ‖t‖ = 1) :
    fderiv ℝ (fun t : EuclideanSpace ℝ (Fin k) => tubeProfile r ‖t‖) t t ≠ 0 := by
  have h1 : 2 * (1 - ‖t‖ ^ 2 / r ^ 2) = 1 / 2 := by
    rw [← Real.smoothTransition_eq_half_iff]
    have h : 2 * Real.smoothTransition (2 * (1 - ‖t‖ ^ 2 / r ^ 2)) = 1 := ht
    linarith
  have h2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin k) => 2 * (1 - ‖t‖ ^ 2 / r ^ 2))
      (-(2 / r ^ 2) • (2 • innerSL ℝ t)) t := by
    have h3 := ((hasStrictFDerivAt_norm_sq t).hasFDerivAt.const_mul (r ^ 2)⁻¹).const_sub 1
      |>.const_mul 2
    refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · ext x
      simp
      ring
    · simp only [div_eq_inv_mul]
  have h3 := (Real.smoothTransition_hasDerivAt_half.comp_hasFDerivAt_of_eq t h2 h1.symm).const_mul 2
  have h4 : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin k) => tubeProfile r ‖t‖) t = _ := h3.fderiv
  have ht0 : ‖t‖ ^ 2 ≠ 0 := fun h => by
    rw [h] at h1
    norm_num at h1
  rw [h4]
  simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, nsmul_eq_mul]
  have : r ^ 2 ≠ 0 := by positivity
  simp [ht0, this]

/-- **The tube.**  A map with two sheets is changed near the chord between them such that they are
joined by a tube. -/
theorem exists_tube_model {q : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V} (hq : ContDiff ℝ ∞ q)
    (he : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ᶠ w in 𝓝 (ε, 0), q w = (1 - w.1 ^ 2, w.2.2))
    (hc : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 < (q (u, 0)).1)
    {O : Set (ℝ × (EuclideanSpace ℝ (Fin k) × V))} (hO : IsOpen O)
    (hI : ∀ u ∈ Icc (-1 : ℝ) 1, (u, 0) ∈ O) :
    ∃ (η ρ r : ℝ) (q' : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V), 0 < η ∧ 0 < r ∧ r < ρ ∧
      closedBall 0 (1 + η) ×ˢ closedBall 0 ρ ⊆ O ∧ ContDiff ℝ ∞ q' ∧
      (∀ w ∉ closedBall 0 (1 + η) ×ˢ closedBall 0 ρ, q' w = q w) ∧
      ∀ w ∈ closedBall 0 (1 + η) ×ˢ closedBall 0 ρ, (q w = 0 ↔ w.1 ^ 2 = 1 ∧ w.2.2 = 0) ∧
        (q' w = 0 ↔ w.1 ^ 2 + tubeProfile r ‖w.2.1‖ = 1 ∧ w.2.2 = 0) ∧
        (q' w = 0 → Surjective (fderiv ℝ q' w)) := by
  -- the neighbourhood
  let N : Set (ℝ × (EuclideanSpace ℝ (Fin k) × V)) := interior {w | q w = (1 - w.1 ^ 2, w.2.2)}
  let N' : Set (ℝ × (EuclideanSpace ℝ (Fin k) × V)) := {w | |w.1| < 1 ∧ 0 < (q w).1}
  have hN : ∀ w ∈ N, q w = (1 - w.1 ^ 2, w.2.2) := fun w hw =>
    show w ∈ {w | q w = (1 - w.1 ^ 2, w.2.2)} from interior_subset hw
  have hN' : IsOpen N' := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_const (continuous_fst.comp hq.continuous))
  obtain ⟨A, B, hA, hB, hIA, h0B, hAB⟩ := generalized_tube_lemma (isCompact_Icc (a := (-1 : ℝ))
    (b := 1)) (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin k) × V)))
    (hO.inter (isOpen_interior.union hN')) (n := O ∩ (N ∪ N')) (by
      rintro ⟨u, x⟩ ⟨hu, rfl⟩
      refine ⟨hI u hu, ?_⟩
      by_cases hu1 : u ^ 2 = 1
      · exact Or.inl (mem_interior_iff_mem_nhds.2 (he u hu1))
      · have hu' : |u| < 1 := (abs_le.2 hu).lt_of_ne fun h => hu1 (by rw [← sq_abs, h, one_pow])
        exact Or.inr ⟨hu', hc u (abs_lt.1 hu')⟩)
  obtain ⟨η, hη, hηA⟩ : ∃ η > 0, closedBall (0 : ℝ) (1 + η) ⊆ A := by
    obtain ⟨η, hη, h⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_cthickening_subset_open hA (by
      rwa [Real.closedBall_eq_Icc, zero_sub, zero_add])
    rw [cthickening_closedBall hη.le zero_le_one, add_comm] at h
    exact ⟨η, hη, h⟩
  obtain ⟨ρ, hρ, hρB⟩ := nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (h0B rfl))
  have hK : ∀ w ∈ closedBall (0 : ℝ) (1 + η) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin k) × V) ρ,
      w ∈ O ∩ (N ∪ N') := fun w hw => hAB ⟨hηA hw.1, hρB hw.2⟩
  -- the changed map
  let β : ContDiffBump (0 : ℝ) := ⟨1 + η / 2, 1 + η, by positivity, by linarith⟩
  let l : ContDiffBump (0 : EuclideanSpace ℝ (Fin k) × V) :=
    ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let ψ : ContDiffBump (0 : V) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  let c : EuclideanSpace ℝ (Fin k) → ℝ := fun t => tubeProfile (ρ / 2) ‖t‖
  have hcs : ContDiff ℝ ∞ c := contDiff_tubeProfile_norm _
  let q' : ℝ × (EuclideanSpace ℝ (Fin k) × V) → ℝ × V := fun w =>
    q w + (β w.1 * l w.2) • ((1 - w.1 ^ 2, w.2.2) - q w) - (β w.1 * ψ w.2.2 * c w.2.1) • (1, 0)
  have hq' : ContDiff ℝ ∞ q' :=
    (hq.add (((β.contDiff.comp contDiff_fst).mul (l.contDiff.comp contDiff_snd)).smul
      (((contDiff_const.sub (contDiff_fst.pow 2)).prodMk (contDiff_snd.comp contDiff_snd)).sub
        hq))).sub
      ((((β.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
        (hcs.comp (contDiff_fst.comp contDiff_snd))).smul contDiff_const)
  have hβ1 : ∀ u : ℝ, |u| ≤ 1 → β u = 1 := fun u hu => β.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hu.trans (by show 1 ≤ 1 + η / 2; linarith))
  have hc0 : ∀ t : EuclideanSpace ℝ (Fin k), ρ / 2 ≤ ‖t‖ → c t = 0 := fun t ht =>
    tubeProfile_of_le (by positivity) ht
  have hψ0 : ∀ v : V, ρ / 2 ≤ ‖v‖ → ψ v = 0 := fun v hv =>
    ψ.zero_of_le_dist (by rwa [dist_zero_right])
  -- the values where the sheets are standard
  have hval : ∀ w : ℝ × (EuclideanSpace ℝ (Fin k) × V), (w ∈ N ∨ |w.1| ≤ 1 ∧ ‖w.2‖ ≤ ρ / 2) →
      q' w = (1 - w.1 ^ 2 - β w.1 * ψ w.2.2 * c w.2.1, w.2.2) := by
    rintro w (hw | ⟨hw1, hw2⟩)
    · simp [q', hN w hw]
    · have h1 : l w.2 = 1 := l.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw2)
      simp [q', h1, hβ1 _ hw1]
  have hzero : ∀ w ∈ closedBall (0 : ℝ) (1 + η) ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin k) × V) ρ,
      q' w = 0 ↔ w.1 ^ 2 + c w.2.1 = 1 ∧ w.2.2 = 0 := by
    intro w hw
    have hcn : 0 ≤ c w.2.1 := tubeProfile_nonneg _ _
    by_cases hg : w ∈ N ∨ |w.1| ≤ 1 ∧ ‖w.2‖ ≤ ρ / 2
    · rw [hval w hg, Prod.mk_eq_zero]
      refine and_congr_left fun hv => ?_
      rw [hv, ψ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), mul_one]
      by_cases hu : |w.1| ≤ 1
      · rw [hβ1 _ hu, one_mul]
        constructor <;> intro h <;> linarith
      · have h1 : 1 < w.1 ^ 2 := by
          rw [← sq_abs]
          nlinarith [not_le.1 hu]
        have h2 : 0 ≤ β w.1 * c w.2.1 := mul_nonneg β.nonneg hcn
        constructor <;> intro h <;> linarith
    · have hw' : w ∈ N' := (hK w hw).2.resolve_left fun h => hg (Or.inl h)
      have hn : ρ / 2 < ‖w.2‖ := not_le.1 fun h => hg (Or.inr ⟨hw'.1.le, h⟩)
      have hu : w.1 ^ 2 < 1 := by
        rw [← sq_abs]
        nlinarith [hw'.1, abs_nonneg w.1]
      have h0 : ψ w.2.2 * c w.2.1 = 0 := by
        rcases le_max_iff.1 (show ρ / 2 ≤ max ‖w.2.1‖ ‖w.2.2‖ from hn.le) with h | h
        · rw [hc0 _ h, mul_zero]
        · rw [hψ0 _ h, zero_mul]
      refine iff_of_false (fun h => ?_) fun ⟨h1, h2⟩ => ?_
      · have h1 := congrArg Prod.fst h
        simp only [q', hβ1 _ hw'.1.le, one_mul, h0, zero_smul, sub_zero, Prod.fst_add,
          Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero] at h1
        have h2 := hw'.2
        rcases le_total (q w).1 (1 - w.1 ^ 2) with h3 | h3
        · linarith [mul_nonneg (l.nonneg (x := w.2)) (sub_nonneg.2 h3)]
        · linarith [mul_nonneg (sub_nonneg.2 (l.le_one (x := w.2))) (sub_nonneg.2 h3)]
      · have h3 : ρ / 2 < ‖w.2.1‖ := by
          have h4 : ρ / 2 < max ‖w.2.1‖ ‖w.2.2‖ := hn
          rwa [h2, norm_zero, max_eq_left (norm_nonneg _)] at h4
        rw [hc0 _ h3.le] at h1
        linarith
  refine ⟨η, ρ, ρ / 2, q', hη, by positivity, by linarith, fun w hw => (hK w hw).1, hq',
    fun w hw => ?_, fun w hw => ⟨?_, hzero w hw, fun h0 => ?_⟩⟩
  · rw [mem_prod, not_and_or, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le,
      not_le] at hw
    rcases hw with h | h
    · have : β w.1 = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact h.le)
      simp [q', this]
    · have h1 : l w.2 = 0 := l.zero_of_le_dist (by rw [dist_zero_right]; exact h.le)
      have h2 : ψ w.2.2 * c w.2.1 = 0 := by
        rcases le_max_iff.1 (show ρ / 2 ≤ max ‖w.2.1‖ ‖w.2.2‖ from
          (by linarith : ρ / 2 ≤ ρ).trans h.le) with h | h
        · rw [hc0 _ h, mul_zero]
        · rw [hψ0 _ h, zero_mul]
      simp [q', h1, mul_assoc, h2]
  · rcases (hK w hw).2 with h | h
    · rw [hN w h, Prod.mk_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
    · refine iff_of_false (fun h0 => ?_) fun h1 => ?_
      · have h2 := h.2
        rw [h0] at h2
        exact lt_irrefl _ h2
      · have h2 := h.1
        rw [(sq_eq_sq_iff_abs_eq_abs w.1 1).1 (by rw [h1.1, one_pow]), abs_one] at h2
        exact lt_irrefl _ h2
  · obtain ⟨h1, h2⟩ := (hzero w hw).1 h0
    have hcn : 0 ≤ c w.2.1 := tubeProfile_nonneg _ _
    have hu : |w.1| ≤ 1 := by
      rw [← abs_one (α := ℝ), ← sq_le_sq, one_pow]
      linarith
    -- the map near a point of the tube
    have hloc : q' =ᶠ[𝓝 w] fun w => (1 - w.1 ^ 2 - c w.2.1, w.2.2) := by
      have hg : ∀ᶠ x in 𝓝 w, x ∈ N ∨ ‖x.2‖ ≤ ρ / 2 := by
        rcases (hK w hw).2 with h | h
        · filter_upwards [isOpen_interior.mem_nhds h] with x hx using Or.inl hx
        · have h3 : ‖w.2‖ < ρ / 2 := by
            show max ‖w.2.1‖ ‖w.2.2‖ < ρ / 2
            rw [h2, norm_zero, max_eq_left (norm_nonneg _)]
            by_contra h4
            rw [hc0 _ (not_lt.1 h4), add_zero] at h1
            have h5 := h.1
            rw [(sq_eq_sq_iff_abs_eq_abs w.1 1).1 (by rw [h1, one_pow]), abs_one] at h5
            exact lt_irrefl _ h5
          filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const h3] with x hx
          exact Or.inr hx.le
      have hβ : ∀ᶠ x in 𝓝 w, β x.1 = 1 := continuous_fst.continuousAt.eventually
        (β.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 (by
          rw [Real.norm_eq_abs]
          exact hu.trans_lt (by show 1 < 1 + η / 2; linarith))))
      have hψ : ∀ᶠ x in 𝓝 w, ψ x.2.2 = 1 :=
        (continuous_snd.comp continuous_snd).continuousAt.eventually
          (ψ.eventuallyEq_one_of_mem_ball (by
            show w.2.2 ∈ _
            rw [h2]
            exact mem_ball_self (by positivity)))
      filter_upwards [hg, hβ, hψ] with x hx h3 h4
      rcases hx with hx | hx
      · rw [hval x (Or.inl hx), h3, h4, one_mul, one_mul]
      · have h5 : l x.2 = 1 := l.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)
        simp [q', h3, h4, h5]
    rw [hloc.fderiv_eq]
    have hd : HasFDerivAt (fun w : ℝ × (EuclideanSpace ℝ (Fin k) × V) =>
        ((1 - w.1 ^ 2 - c w.2.1, w.2.2) : ℝ × V))
        ((-((2 * w.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k) × V)) -
          (fderiv ℝ c w.2.1).comp ((ContinuousLinearMap.fst ℝ _ V).comp
            (ContinuousLinearMap.snd ℝ ℝ _))).prod
          ((ContinuousLinearMap.snd ℝ _ V).comp (ContinuousLinearMap.snd ℝ ℝ _))) w := by
      refine HasFDerivAt.prodMk (HasFDerivAt.sub ?_ ?_) (hasFDerivAt_snd.comp w hasFDerivAt_snd)
      · exact ((hasFDerivAt_fst.pow 2).const_sub 1).congr_fderiv (by ext <;> simp)
      · exact (hcs.differentiable (by simp) _).hasFDerivAt.comp w
          (hasFDerivAt_fst.comp w hasFDerivAt_snd)
    rw [hd.fderiv]
    rintro ⟨s, y⟩
    by_cases hw0 : w.1 = 0
    · have hc1 : c w.2.1 = 1 := by
        rw [hw0] at h1
        linarith
      have hne := fderiv_tubeProfile_norm_ne_zero (by positivity) hc1
      refine ⟨(0, (-(s / fderiv ℝ c w.2.1 w.2.1)) • w.2.1, y), Prod.ext ?_ rfl⟩
      show -(2 * w.1 * 0) - fderiv ℝ c w.2.1 ((-(s / fderiv ℝ c w.2.1 w.2.1)) • w.2.1) = s
      rw [map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hne]
      ring
    · refine ⟨(-(s / (2 * w.1)), 0, y), Prod.ext ?_ rfl⟩
      show -(2 * w.1 * -(s / (2 * w.1))) - fderiv ℝ c w.2.1 0 = s
      rw [map_zero]
      field_simp
      ring

end HandleCalculus.Gompf

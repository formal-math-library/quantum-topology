/-
Problems with one end that are put in near a puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds

/-!
# Planted pieces

A problem with one end is put in near a puncture of a problem that tends to this end there.  Where
the piece is near its end, it is near the problem.

## Main results

* `KnotContact.DiscProblem.HasEnd.exists_near_piece`

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

/-- The end of a term of order zero is continuous at all scales at once. -/
theorem EndOperator.IsStatic.exists_potential_near {C : EndOperator} {R η : ℝ} (hR : C.IsStatic R)
    (hC : ContinuousOn C.potential upperHalf) (hη : 0 < η) :
    ∃ c > 0, ∀ z ∈ upperHalf, ∀ w ∈ upperHalf, 2 * R ≤ ‖z‖ → ‖w - z‖ ≤ c * ‖z‖ →
      ‖z‖ * ‖C.potential w - C.potential z‖ ≤ η := by
  have h0 := hR.1
  let K : Set ℂ := upperHalf ∩ (Metric.closedBall 0 (3 * R) ∩ {z | R ≤ ‖z‖})
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)).inter_left
      (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous (hC.mono inter_subset_left)) (η / (2 * R)) (by positivity)
  refine ⟨min (1 / 2) (δ / (2 * R)), by positivity, fun z hz w hw hzR hwz => ?_⟩
  have hz0 : 0 < ‖z‖ := by linarith
  set t : ℝ := 2 * R / ‖z‖
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hz0).2 hzR
  have htz : t * ‖z‖ = 2 * R := div_mul_cancel₀ _ hz0.ne'
  have hnorm (v : ℂ) : ‖(t : ℂ) * v‖ = t * ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hmem {v : ℂ} (hv : v ∈ upperHalf) : (t : ℂ) * v ∈ upperHalf := by
    simpa [upperHalf] using mul_nonneg ht.le hv
  have hst {v : ℂ} (hv : v ∈ upperHalf) (hv' : R ≤ t * ‖v‖) :
      C.potential v = t • C.potential (t * v) := by
    have := hR.2.2.2 (t * v) (hmem hv) (by rwa [hnorm]) t⁻¹ ((one_le_inv₀ ht).2 ht1)
    rw [← this, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
  have h1 : t * ‖w - z‖ ≤ min R δ := by
    refine (mul_le_mul_of_nonneg_left hwz ht.le).trans (le_min ?_ ?_)
    · calc t * (min (1 / 2) (δ / (2 * R)) * ‖z‖) ≤ t * (1 / 2 * ‖z‖) := by
            gcongr
            exact min_le_left _ _
        _ = R := by linarith
    · calc t * (min (1 / 2) (δ / (2 * R)) * ‖z‖) ≤ t * (δ / (2 * R) * ‖z‖) := by
            gcongr
            exact min_le_right _ _
        _ = δ := by
          rw [mul_left_comm, htz, div_mul_cancel₀ _ (by positivity)]
  have h2 : ‖(t : ℂ) * w - t * z‖ ≤ min R δ := by rwa [← mul_sub, hnorm]
  have h3 := abs_le.1 ((abs_norm_sub_norm_le ((t : ℂ) * w) (t * z)).trans
    (h2.trans (min_le_left _ _)))
  rw [hnorm, hnorm, htz] at h3
  have h4 := h (t * w) ⟨hmem hw, by rw [mem_closedBall_zero_iff, hnorm]; linarith, by
    show R ≤ _
    rw [hnorm]
    linarith⟩ (t * z) ⟨hmem hz, by rw [mem_closedBall_zero_iff, hnorm]; linarith, by
    show R ≤ _
    rw [hnorm]
    linarith⟩ (by rw [dist_eq_norm]; exact h2.trans (min_le_right _ _))
  have h5 : C.potential w - C.potential z = t • (C.potential (t * w) - C.potential (t * z)) := by
    rw [smul_sub, ← hst hz (by linarith), ← hst hw (by linarith)]
  rw [h5, norm_smul, Real.norm_of_nonneg ht.le, ← mul_assoc, mul_comm ‖z‖, htz, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))

/-- Beyond its radius the frame of a static operator does not change. -/
theorem EndOperator.IsStatic.deriv_frame {C : EndOperator} {R s : ℝ} (hR : C.IsStatic R)
    (hs : R < |s|) : deriv C.frame s = 0 := by
  rcases lt_abs.1 hs with h | h
  · have h1 : C.frame =ᶠ[𝓝 s] fun _ => C.frame R := by
      filter_upwards [eventually_gt_nhds h] with u hu using hR.2.1 u hu.le
    rw [h1.deriv_eq, deriv_const]
  · have h1 : C.frame =ᶠ[𝓝 s] fun _ => C.frame (-R) := by
      filter_upwards [eventually_lt_nhds (lt_neg_of_lt_neg h)] with u hu using hR.2.2.1 u hu.le
    rw [h1.deriv_eq, deriv_const]

private theorem norm_le_scale {z : ℂ} (hz : z ∈ upperHalf) : ‖z‖ ≤ scale {-Complex.I} z := by
  have h0 : 0 ≤ z.im := hz
  have h1 : scale {-Complex.I} z = ‖z + Complex.I‖ := by
    simp [scale, ScaledHalfPlane.density]
  rw [h1, Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- A problem that is near its end, put in near a puncture where this end is seen, is near the
problem there. -/
theorem DiscProblem.HasEnd.exists_near_piece {P : DiscProblem} {C : EndOperator} {x η : ℝ}
    (h : P.HasEnd x (-1) C) (hC : ContinuousOn C.potential upperHalf) (hη : 0 < η) :
    ∃ c > 0, ∀ (Z : EndProblem) (y lam d : ℝ), 0 < lam → lam ≤ c * d → |y - x| ≤ c * d →
      IsClose {-Complex.I} {z | d ≤ 2 * lam * ‖z‖} c C.frame Z.frame C.potential Z.potential →
      (∀ s : ℝ, d < |s - x| → |s - x| ≤ c → ‖Z.frame ((s - y) / lam) - P.frame s‖ ≤ η ∧
        |s - x| * ‖deriv (fun s => Z.frame ((s - y) / lam)) s - deriv P.frame s‖ ≤ η) ∧
      ∀ z ∈ upperHalf, d < ‖z - x‖ → ‖z - x‖ ≤ c →
        ‖z - x‖ * ‖lam⁻¹ • Z.potential ((z - y) / lam) - P.potential z‖ ≤ η := by
  obtain ⟨R, hR, -⟩ := id h
  obtain ⟨r, hr, hs, hz⟩ := h.exists_near_puncture (div_pos hη four_pos)
  obtain ⟨c₁, hc₁, hpot⟩ := hR.exists_potential_near hC (div_pos hη four_pos)
  have hR0 := hR.1
  obtain ⟨c, hc, hcr, hcc, hcR, hc2, hcη⟩ :
      ∃ c > 0, c ≤ r ∧ c ≤ c₁ ∧ c * (4 * R) ≤ 1 ∧ c ≤ 1 / 2 ∧ c ≤ η / 8 := by
    refine ⟨min r (min c₁ (min (1 / (4 * R)) (min (1 / 2) (η / 8)))), by positivity, ?_⟩
    refine ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
  refine ⟨c, hc, fun Z y lam d hlam hd hy hZ => ?_⟩
  have hd0 : 0 < d := pos_of_mul_pos_right (hlam.trans_le hd) hc.le
  -- the point in the coordinate of the piece
  have key {z : ℂ} (hzd : d < ‖z - x‖) : ‖z - x‖ ≤ 2 * ‖z - y‖ ∧ 4 * R < ‖z - x‖ / lam := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub z y x
    rw [← Complex.ofReal_sub y, Complex.norm_real, Real.norm_eq_abs] at h1
    constructor
    · nlinarith
    · rw [lt_div_iff₀ hlam]
      nlinarith
  have hreal (s u : ℝ) : ‖(s : ℂ) - u‖ = |s - u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hI {z : ℂ} (hz : z ∈ upperHalf) : z ∉ ({-Complex.I} : Finset ℂ) := fun h => by
    rw [Finset.mem_singleton.1 h] at hz
    norm_num [upperHalf] at hz
  refine ⟨fun s hsd hsc => ?_, fun z hz' hzd hzc => ?_⟩
  · obtain ⟨h1, h2⟩ := key (z := s) (by rwa [hreal])
    rw [hreal, hreal] at h1
    rw [hreal] at h2
    have hs0 : s ≠ x := by
      rintro rfl
      simp at hsd
      linarith
    obtain ⟨h3, h4⟩ := hs s hs0 (hsc.trans hcr)
    have hu : |s - x| / lam ≤ 2 * |(s - y) / lam| := by
      rw [abs_div, abs_of_pos hlam, ← mul_div_assoc]
      gcongr
    have huR : 2 * R < |(s - y) / lam| := by linarith
    have hO : (((s - y) / lam : ℝ) : ℂ) ∈
        {z : ℂ | d ≤ 2 * lam * ‖z‖} \ ({-Complex.I} : Finset ℂ) := by
      refine ⟨?_, hI (by simp [upperHalf])⟩
      show d ≤ 2 * lam * _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hlam, mul_assoc,
        mul_div_cancel₀ _ hlam.ne']
      linarith
    have hsame : C.frame ((s - y) / lam) = C.frame (lam⁻¹ * (s - x)) := by
      have h5 : R ≤ |lam⁻¹ * (s - x)| := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hlam), inv_mul_eq_div]
        linarith
      have h6 := abs_le.1 (hy.trans (mul_le_mul_of_nonneg_right hc2 hd0.le))
      rcases lt_abs.1 hsd with h7 | h7
      · have h8 : 0 < lam⁻¹ * (s - x) := mul_pos (inv_pos.2 hlam) (by linarith)
        have h9 : 0 < (s - y) / lam := div_pos (by linarith) hlam
        rw [abs_of_pos h8] at h5
        rw [abs_of_pos h9] at huR
        exact (hR.2.1 _ (by linarith)).trans (hR.2.1 _ h5).symm
      · have h8 : lam⁻¹ * (s - x) < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hlam) (by linarith)
        have h9 : (s - y) / lam < 0 := div_neg_of_neg_of_pos (by linarith) hlam
        rw [abs_of_neg h8] at h5
        rw [abs_of_neg h9] at huR
        exact (hR.2.2.1 _ (by linarith)).trans (hR.2.2.1 _ (by linarith)).symm
    constructor
    · have h5 := hZ.frame _ hO
      have h6 := h4 lam⁻¹ (hR.mono (by rw [inv_mul_eq_div]; linarith))
      rw [← hsame, norm_sub_rev] at h6
      have := norm_sub_le_norm_sub_add_norm_sub (Z.frame ((s - y) / lam)) (C.frame ((s - y) / lam))
        (P.frame s)
      linarith
    · have h5 := hZ.deriv _ hO
      rw [hR.deriv_frame (by linarith), sub_zero] at h5
      have h6 : |(s - y) / lam| * ‖deriv Z.frame ((s - y) / lam)‖ ≤ c := by
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans h5
        have h7 := norm_le_scale (z := ((s - y) / lam : ℝ)) (by simp [upperHalf])
        rwa [Complex.norm_real, Real.norm_eq_abs] at h7
      have h7 : deriv (fun s => Z.frame ((s - y) / lam)) s =
          lam⁻¹ • deriv Z.frame ((s - y) / lam) := by
        simp only [div_eq_inv_mul]
        rw [deriv_comp_sub_const (f := fun v => Z.frame (lam⁻¹ * v)), deriv_comp_mul_left]
      rw [h7]
      have h8 := norm_sub_le (lam⁻¹ • deriv Z.frame ((s - y) / lam)) (deriv P.frame s)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam).le] at h8
      calc _ ≤ |s - x| / lam * ‖deriv Z.frame ((s - y) / lam)‖ + |s - x| * ‖deriv P.frame s‖ := by
            refine (mul_le_mul_of_nonneg_left h8 (abs_nonneg _)).trans_eq ?_
            ring
        _ ≤ 2 * |(s - y) / lam| * ‖deriv Z.frame ((s - y) / lam)‖ + η / 4 :=
          add_le_add (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) h3
        _ ≤ η := by
          rw [mul_assoc]
          linarith
  · obtain ⟨h1, h2⟩ := key hzd
    have hzx : z ≠ x := by
      rintro rfl
      rw [sub_self, norm_zero] at hzd
      linarith
    have hmem (u : ℝ) : (z - u) / lam ∈ upperHalf := by
      rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im,
        sub_zero]
      exact div_nonneg hz' hlam.le
    have hnorm (u : ℝ) : ‖(z - u) / lam‖ = ‖z - u‖ / lam := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have h3 := hZ.potential ((z - y) / lam) ⟨⟨?_, hmem y⟩, hI (hmem y)⟩
    have h4 := hpot ((z - x) / lam) (hmem x) ((z - y) / lam) (hmem y) (by rw [hnorm]; linarith) ?_
    have h5 := hz z hz' hzx (hzc.trans hcr) lam⁻¹ (hR.mono (by rw [inv_mul_eq_div]; linarith))
    · rw [show ((lam⁻¹ : ℝ) : ℂ) * (z - x) = (z - x) / lam by push_cast; ring] at h5
      have h6 : lam⁻¹ • Z.potential ((z - y) / lam) - P.potential z =
          lam⁻¹ • (Z.potential ((z - y) / lam) - C.potential ((z - y) / lam)) +
            lam⁻¹ • (C.potential ((z - y) / lam) - C.potential ((z - x) / lam)) -
              (P.potential z - lam⁻¹ • C.potential ((z - x) / lam)) := by module
      have h7 : ‖z - x‖ / lam ≤ 2 * scale {-Complex.I} ((z - y) / lam) := by
        have := norm_le_scale (hmem y)
        rw [hnorm] at this
        have h8 : ‖z - x‖ / lam ≤ 2 * (‖z - y‖ / lam) := by
          rw [← mul_div_assoc]
          gcongr
        linarith
      rw [hnorm] at h4
      rw [h6]
      calc _ ≤ ‖z - x‖ * (lam⁻¹ * ‖Z.potential ((z - y) / lam) - C.potential ((z - y) / lam)‖ +
            lam⁻¹ * ‖C.potential ((z - y) / lam) - C.potential ((z - x) / lam)‖ +
              ‖P.potential z - lam⁻¹ • C.potential ((z - x) / lam)‖) := by
            gcongr
            refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans_eq ?_) _)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam).le]
        _ = ‖z - x‖ / lam * ‖Z.potential ((z - y) / lam) - C.potential ((z - y) / lam)‖ +
            ‖z - x‖ / lam * ‖C.potential ((z - y) / lam) - C.potential ((z - x) / lam)‖ +
              ‖z - x‖ * ‖P.potential z - lam⁻¹ • C.potential ((z - x) / lam)‖ := by ring
        _ ≤ η := by
          have := mul_le_mul_of_nonneg_right h7
            (norm_nonneg (Z.potential ((z - y) / lam) - C.potential ((z - y) / lam)))
          linarith
    · rw [← sub_div, sub_sub_sub_cancel_left, norm_div, hreal, Complex.norm_real,
        Real.norm_of_nonneg hlam.le, hnorm, abs_sub_comm, ← mul_div_assoc]
      have h6 : c * d ≤ c₁ * ‖z - x‖ := mul_le_mul hcc hzd.le hd0.le hc₁.le
      gcongr
      exact hy.trans h6
    · show d ≤ 2 * lam * _
      rw [hnorm, mul_assoc, mul_div_cancel₀ _ hlam.ne']
      linarith

end KnotContact

end

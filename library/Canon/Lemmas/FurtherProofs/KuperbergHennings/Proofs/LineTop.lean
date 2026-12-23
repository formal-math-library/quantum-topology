/-
The lines of the page above and below the holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineGap
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineSmooth

/-!
# The lines of the page above and below the holes

Above a hole the function of the page decreases along the lines when one goes up.  Below a hole the
lines do not come nearer to the slit.

## Main results

* `FurtherProofs.KuperbergHennings.fderiv_discFun_linePos_nonpos`
* `FurtherProofs.KuperbergHennings.mul_fderiv_linePos_nonneg`
-/

open scoped Topology
open Filter Set Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- At a positive height only lines beside a hole come near to it. -/
theorem abs_slotPos_rayPos_le {q : ℝ × ℝ} (hy : 0 < q.2) {k : Fin n}
    (hk : ‖expand n ⟨linePos n q, q.2⟩ - k.val‖ ^ 2 < 3 / 800) :
    |slotPos n k (rayPos q)| ≤ 9 ∧ q.2 ≤ 1 / 200 := by
  have h1 := norm_expand_sub_eq k (linePos n q) q.2
  have hη : 0 < q.2 / holeRadius n := div_pos hy (holeRadius_pos n)
  rcases near_or_isStraight n q with ⟨j, hj, hj'⟩ | h
  · obtain rfl : j = k := by
      by_contra hjk
      have h2 := slotPos_linePos_of_near (q := q) (hj.trans (by norm_num))
      have h3 : |slotPos n j (linePos n q)| ≤ 10 := by
        rw [h2]
        exact (abs_slotBend_le (by linarith)).trans (hj.trans (by norm_num))
      have h4 := lt_abs_slotPos (Ne.symm hjk) h3
      nlinarith [sq_abs (slotPos n k (linePos n q)), sq_nonneg (q.2 / holeRadius n)]
    exact ⟨hj, hj'⟩
  · rw [h.linePos_eq] at h1 hk
    rcases h with h | h
    · nlinarith [h k, sq_abs (slotPos n k (rayPos q)), sq_nonneg (q.2 / holeRadius n)]
    · nlinarith [two_lt_div (n := n) h, sq_nonneg (slotPos n k (rayPos q))]

/-- **Above a hole the function of the page decreases** along the lines. -/
theorem fderiv_discFun_linePos_nonpos {q : ℝ × ℝ} (h₀ : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ < 0) (hy : 0 < q.2) {k : Fin n}
    (hk : ‖expand n ⟨linePos n q, q.2⟩ - k.val‖ ^ 2 < 3 / 800) :
    fderiv ℝ (fun q => discFun n ⟨linePos n q, q.2⟩) q (0, 1) ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ (fun q => discFun n ⟨linePos n q, q.2⟩) q
  · obtain ⟨hX, hy'⟩ := abs_slotPos_rayPos_le hy hk
    have hρ := holeRadius_pos n
    have hp := isSlotPoint_of_near (hX.trans (by norm_num)) h₀ hf.le fun ⟨j, hj⟩ => by
      have h1 : q.2 = -holeRadius n := congrArg (fun p : Plane => p 1) hj
      linarith
    set X := slotPos n k (rayPos q)
    have hη : ContinuousAt (fun y : ℝ => y / holeRadius n) q.2 := by fun_prop
    have hroot : HasDerivAt (fun y => slotRoot (holeRadius n) X (y / holeRadius n)) _ q.2 :=
      HasDerivAt.comp (h := fun y => y / holeRadius n) (h₂ := fun η => slotRoot (holeRadius n) X η)
        q.2 (hp.hasDerivAt hρ) ((hasDerivAt_id' q.2).div_const _)
    have hline := ((hroot.fun_pow 2).fun_add (((hasDerivAt_id' q.2).div_const
      (holeRadius n)).fun_pow 2))
    have hsq : ∀ᶠ y in 𝓝 q.2, slotBend (holeRadius n) X (y / holeRadius n) ^ 2 =
        slotRoot (holeRadius n) X (y / holeRadius n) ^ 2 := by
      rcases hp.cases hρ with h1 | h1
      · filter_upwards [hη.eventually_const_lt h1] with y h using slotBend_sq (Or.inr h.le)
      · exact .of_forall fun y => slotBend_sq (Or.inl h1.1)
    have key : ∀ᶠ y in 𝓝 q.2, 400 * ‖expand n ⟨linePos n (q.1, y), y⟩ - k.val‖ ^ 2 =
        slotRoot (holeRadius n) X (y / holeRadius n) ^ 2 + (y / holeRadius n) ^ 2 := by
      filter_upwards [hsq, Iio_mem_nhds (show q.2 < 1 / 100 by linarith)] with y h1 h2
      have h3 : slotPos n k (rayPos (q.1, y)) = X := by
        rw [rayPos_eq_of_slotPos_le (l := q.1) (hy'.trans (by norm_num)) (le_of_lt h2) hX]
      rw [norm_expand_sub_eq, slotPos_linePos_of_near (by rw [h3]; exact hX.trans (by norm_num)),
        h3, h1]
    have hlt : slotRoot (holeRadius n) X (q.2 / holeRadius n) ^ 2 + (q.2 / holeRadius n) ^ 2 <
        3 / 2 := by
      rw [← key.self_of_nhds]
      linarith
    have h0 : (fun y => discFun n ⟨linePos n (q.1, y), y⟩) =ᶠ[𝓝 q.2] fun y => 9 / 25 *
        (1 - (slotRoot (holeRadius n) X (y / holeRadius n) ^ 2 + (y / holeRadius n) ^ 2)) := by
      filter_upwards [key, hline.continuousAt.eventually_lt_const hlt] with y h2 h3
      rw [← h2] at h3 ⊢
      rw [discFun_of_near (k := k) (by nlinarith [norm_nonneg (expand n ⟨linePos n (q.1, y), y⟩ -
        k.val)]), holeBump_of_le h3.le]
      ring
    have h1 := ((hline.const_sub 1).const_mul (9 / 25)).congr_of_eventuallyEq h0
    have h2 : HasDerivAt (fun y => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h3 := HasFDerivAt.comp_hasDerivAt (f := fun y => (q.1, y)) q.2 hd.hasFDerivAt h2
    rw [h3.unique h1]
    have h4 := hp.slotRoot_nonneg hρ
    have h5 := slotSpeed_nonneg (X := X) (η := q.2 / holeRadius n) hρ
    have h6 : 0 < q.2 / holeRadius n := div_pos hy hρ
    refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.2 (add_nonneg ?_ ?_)) <;>
      positivity
  · rw [fderiv_zero_of_not_differentiableAt hd]
    exact le_rfl

/-- **Beside a slit the lines do not come nearer to the slit** when one goes up. -/
theorem mul_fderiv_linePos_nonneg {q : ℝ × ℝ} {k : Fin n} (h₀ : 0 ≤ lineGap n q)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) (hb : (!₂[linePos n q, q.2] : Plane) ∉ slitBase n)
    (hy : q.2 < 0) (hk : |slotPos n k (linePos n q)| < 9) :
    0 ≤ (linePos n q - holeCentre n k) * fderiv ℝ (linePos n) q (0, 1) := by
  have hρ := holeRadius_pos n
  rcases near_or_isStraight n q with ⟨j, hj, -⟩ | h
  · have hj' := hj.trans (by norm_num : (9 : ℝ) ≤ 10)
    have hp := isSlotPoint_of_near hj' h₀ hf hb
    have h1 := slotPos_linePos_of_near hj'
    obtain rfl : j = k := by
      by_contra hjk
      have h2 := lt_abs_slotPos hjk (hk.le.trans (by norm_num))
      have h3 : |slotPos n j (linePos n q)| ≤ 9 := by
        rw [h1]
        refine (sq_le_sq.1 (slotBend_sq_le _ _ _)).trans ?_
        rw [abs_of_nonneg (hp.slotRoot_nonneg hρ)]
        exact (slotRoot_le hρ).trans hj
      linarith
    set X := slotPos n j (rayPos q) with hX
    have h2 : HasDerivAt (fun y => holeCentre n j + holeRadius n *
        (SignType.sign X * slotRoot (holeRadius n) X (y / holeRadius n))) _ q.2 :=
      ((HasDerivAt.comp (h := fun y => y / holeRadius n)
        (h₂ := fun η => slotRoot (holeRadius n) X η) q.2 (hp.hasDerivAt hρ)
          ((hasDerivAt_id' q.2).div_const _)).const_mul _ |>.const_mul _).const_add _
    have h3 : (fun y => linePos n (q.1, y)) =ᶠ[𝓝 q.2] fun y => holeCentre n j + holeRadius n *
        (SignType.sign X * slotRoot (holeRadius n) X (y / holeRadius n)) := by
      filter_upwards [Iio_mem_nhds hy] with y hy'
      have h4 : rayPos (q.1, y) = rayPos q :=
        rayPos_eq_of_slotPos_le (k := j) (hy.le.trans (by norm_num))
          ((le_of_lt hy').trans (by norm_num)) hj
      rw [linePos_of_near (k := j) (by rw [h4]; exact hj'), h4]
      rfl
    have h4 := HasFDerivAt.comp_hasDerivAt (f := fun y => (q.1, y)) q.2
      ((contDiffAt_linePos h₀ hf hb).differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    rw [h4.unique (h2.congr_of_eventuallyEq h3), linePos_of_near hj', add_sub_cancel_left, slotBend,
      ← hX]
    have h5 := mul_nonneg (hp.slotRoot_nonneg hρ)
      (slotSpeed_nonneg (X := X) (η := q.2 / holeRadius n) hρ)
    refine (mul_nonneg (mul_nonneg hρ.le (sq_nonneg (SignType.sign X : ℝ))) h5).trans_eq ?_
    field_simp
  · rcases h.imp_right fun h => hy.not_ge (by linarith) with h1 | h1
    · rw [h.linePos_eq] at hk
      exact absurd (h1 k) hk.not_gt
    · exact h1.elim

end FurtherProofs.KuperbergHennings

end

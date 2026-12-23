/-
Smooth square roots on the line.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.LensBoundary

/-!
# Roots of folds

The depth below the maximum of a fold is the square of a coordinate of the line. A smooth function
on the line with simple zeros at the ends of an interval, and positive inside, is a positive
multiple of the quadratic one.

## Main results

* `FurtherProofs.FloerNaturality.IsFold.exists_root`: the coordinate of a fold;
* `FurtherProofs.FloerNaturality.exists_eq_mul_mul`: functions with two simple zeros.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- A smooth function of the line that vanishes at a point is a smooth multiple of the distance. -/
theorem exists_eq_sub_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : f c = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, f x = (x - c) * g x) ∧ g c = deriv f c := by
  have hF : ContDiff ℝ ∞ fun x => f (x + c) := hf.comp (contDiff_id.add contDiff_const)
  refine ⟨fun x => Hadamard.meanFDeriv (fun x => f (x + c)) (x - c) 1,
    ((Hadamard.contDiff_meanFDeriv hF).comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const, fun x => ?_, ?_⟩
  · have h := Hadamard.meanFDeriv_apply hF (x - c)
    rw [sub_add_cancel, zero_add, hc, sub_zero] at h
    rw [← h, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · simp only [sub_self, Hadamard.meanFDeriv_zero, fderiv_apply_one_eq_deriv, deriv_comp_add_const,
      zero_add]

/-- **Functions with two simple zeros.** -/
theorem exists_eq_mul_mul {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {b : ℝ} (hb : 0 < b) (h0 : r 0 = 0)
    (h1 : r b = 0) (hd0 : deriv r 0 ≠ 0) (hd1 : deriv r b ≠ 0) (hpos : ∀ s ∈ Ioo 0 b, 0 < r s) :
    ∃ W : ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ s, r s = s * (b - s) * W s) ∧ ∀ s ∈ Icc 0 b, 0 < W s := by
  obtain ⟨g, hg, hrg, hg0⟩ := exists_eq_sub_mul hr h0
  simp only [sub_zero] at hrg
  have hgb : g b = 0 := (mul_eq_zero.1 ((hrg b).symm.trans h1)).resolve_left hb.ne'
  obtain ⟨k, hk, hgk, hkb⟩ := exists_eq_sub_mul hg hgb
  have hrk : ∀ s, r s = s * (b - s) * -k s := fun s => by rw [hrg, hgk]; ring
  refine ⟨fun s => -k s, hk.neg, hrk, ?_⟩
  have h2 : ∀ s ∈ Ioo 0 b, 0 ≤ -k s := fun s hs =>
    ((pos_iff_pos_of_mul_pos (hrk s ▸ hpos s hs)).1 (mul_pos hs.1 (sub_pos.2 hs.2))).le
  have h3 : Icc 0 b ⊆ {s | 0 ≤ -k s} := closure_Ioo hb.ne ▸
    closure_minimal h2 (isClosed_le continuous_const hk.neg.continuous)
  intro s hs
  refine (h3 hs).lt_of_ne fun h => ?_
  have hks : k s = 0 := by linarith
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact hd0 (by rw [← hg0, hgk, hks, mul_zero])
  rcases hs.2.eq_or_lt with rfl | hsb
  · refine hd1 ?_
    rw [funext hrg, ((hasDerivAt_id' s).fun_mul (hg.differentiable (by simp) s).hasDerivAt).deriv,
      ← hkb, hks, hgb, mul_zero, mul_zero, add_zero]
  · exact (hpos s ⟨hs0, hsb⟩).ne' (by rw [hrk, hks, neg_zero, mul_zero])

/-- **The coordinate of a fold**: the depth below the maximum is its square. -/
theorem IsFold.exists_root {a : ℝ → ℝ} (ha : IsFold a) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧
    StrictMono w ∧ w 0 = 0 ∧ 0 < deriv w 0 ∧ (∀ v, a (1 + w v) = a 1 - v ^ 2) ∧
      ∀ u, ∃ v, w v = u := by
  have hd : ∀ s, HasDerivAt a (deriv a s) s := fun s =>
    (ha.contDiff.differentiable (by simp) s).hasDerivAt
  have hsym : ∀ s, deriv a (2 - s) = -deriv a s := fun s => by
    have h := ((hd (2 - s)).comp_const_sub 2 s).congr_of_eventuallyEq
      (.of_forall fun s => (ha.apply_two_sub s).symm)
    rw [h.deriv, neg_neg]
  have h1 : deriv a 1 = 0 := by linarith [hsym 1, show (2 - 1 : ℝ) = 1 by norm_num ▸ hsym 1]
  set Q : ℝ → ℝ := fun u => a 1 - a (1 + u) with hQdef
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.sub (ha.contDiff.comp (contDiff_const.add contDiff_id))
  have hQd : ∀ u, deriv Q u = -deriv a (1 + u) := fun u => by
    rw [hQdef, deriv_const_sub, deriv_comp_const_add]
  have hQpos : ∀ u ≠ 0, 0 < Q u := fun u hu => sub_pos.2 <| by
    rcases hu.lt_or_gt with h | h
    · exact ha.strictMonoOn (by simp only [mem_Iic]; linarith) self_mem_Iic (by linarith)
    · exact ha.strictAntiOn self_mem_Ici (by simp only [mem_Ici]; linarith) (by linarith)
  obtain ⟨g, hg, hQg, hg0⟩ := exists_eq_sub_mul hQ (c := 0) (by simp [hQdef])
  rw [hQd, add_zero, h1, neg_zero] at hg0
  obtain ⟨k, hk, hgk, hk0⟩ := exists_eq_sub_mul hg hg0
  simp only [sub_zero] at hQg hgk
  have hQk : ∀ u, Q u = u ^ 2 * k u := fun u => by rw [hQg, hgk]; ring
  have hgd : ∀ u, HasDerivAt g (deriv g u) u := fun u =>
    (hg.differentiable (by simp) u).hasDerivAt
  have hkpos : ∀ u, 0 < k u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · have h2 : deriv Q = fun u => g u + u * deriv g u := funext fun u => by
        rw [funext hQg, ((hasDerivAt_id' u).fun_mul (hgd u)).deriv, one_mul]
      have h3 : HasDerivAt (fun u => g u + u * deriv g u)
          (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 :=
        (hgd 0).fun_add ((hasDerivAt_id' 0).fun_mul
          ((contDiff_infty_iff_deriv.1 hg).2.differentiable (by simp) 0).hasDerivAt)
      have h4 : HasDerivAt (deriv Q) (-deriv (deriv a) (1 + 0)) 0 := by
        rw [funext hQd]
        exact (((contDiff_infty_iff_deriv.1 ha.contDiff).2.differentiable (by simp)
          (1 + 0)).hasDerivAt.comp_const_add 1 0).neg
      rw [add_zero] at h4
      have h5 := h4.unique (h2 ▸ h3)
      rw [hk0]
      linarith [ha.deriv_deriv_neg]
    · exact (pos_iff_pos_of_mul_pos (hQk u ▸ hQpos u hu)).1 (by positivity)
  -- the root and its inverse
  set w : ℝ → ℝ := fun u => u * √(k u) with hwdef
  have hw : ContDiff ℝ ∞ w := contDiff_id.mul (hk.sqrt fun u => (hkpos u).ne')
  have hw2 : ∀ u, w u ^ 2 = Q u := fun u => by
    rw [hwdef, mul_pow, Real.sq_sqrt (hkpos u).le, hQk]
  have hwd : ∀ u, HasDerivAt w (deriv w u) u := fun u =>
    (hw.differentiable (by simp) u).hasDerivAt
  have hwpos : ∀ u, 0 < deriv w u := fun u => by
    have h2 : 2 * w u * deriv w u = -deriv a (1 + u) := by
      rw [← hQd, ← funext hw2]
      simpa using ((hwd u).fun_pow 2).deriv.symm
    have hk' := Real.sqrt_pos.2 (hkpos u)
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have h3 := ha.deriv_pos (1 + u) (by linarith)
      have h4 : w u < 0 := mul_neg_of_neg_of_pos hu hk'
      by_contra! h5
      linarith [mul_nonneg_of_nonpos_of_nonpos h4.le h5]
    · rw [((hasDerivAt_id' (0 : ℝ)).fun_mul
        ((hk.sqrt fun u => (hkpos u).ne').differentiable (by simp) 0).hasDerivAt).deriv]
      linarith
    · have h3 := ha.deriv_pos (1 - u) (by linarith)
      have h6 := hsym (1 - u)
      rw [show 2 - (1 - u) = 1 + u by ring] at h6
      have h4 : 0 < w u := mul_pos hu hk'
      by_contra! h5
      linarith [mul_nonpos_of_nonneg_of_nonpos h4.le h5]
  have hmono : StrictMono w := strictMono_of_deriv_pos hwpos
  have hw0 : w 0 = 0 := zero_mul _
  have ha1 : 1 / 2 < a 1 := by
    have h := ha.strictMonoOn (show (1 / 2 : ℝ) ∈ Iic 1 by norm_num) self_mem_Iic (by norm_num)
    rwa [ha.apply_of_le _ le_rfl] at h
  have hsurj : Surjective w := by
    refine hw.continuous.surjective (tendsto_atTop.2 fun M => ?_) (tendsto_atBot.2 fun M => ?_)
    · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (M ^ 2 + 1)] with u hu hM
      have h2 : w u ^ 2 = a 1 - (2 - (1 + u)) := by
        rw [hw2, ← ha.apply_of_le (2 - (1 + u)) (by linarith), ha.apply_two_sub]
      have h3 := hw0 ▸ hmono (by linarith : 0 < u)
      nlinarith
    · filter_upwards [eventually_le_atBot (-1), eventually_le_atBot (-(M ^ 2 + 1))] with u hu hM
      have h2 : w u ^ 2 = a 1 - (1 + u) := by
        rw [hw2, ← ha.apply_of_le (1 + u) (by linarith)]
      have h3 := hw0 ▸ hmono (by linarith : u < 0)
      nlinarith
  let e := (hmono.orderIsoOfSurjective w hsurj).toHomeomorph
  have he : ∀ v, w (e.symm v) = v := e.apply_symm_apply
  have hes : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun u => (hwpos u).ne') hwd hw
  have he0 : e.symm 0 = 0 := hmono.injective ((he 0).trans hw0.symm)
  refine ⟨e.symm, hes, (hmono.orderIsoOfSurjective w hsurj).symm.strictMono, he0, ?_, fun v => ?_,
    e.symm.surjective⟩
  · have h := (hwd (e.symm 0)).comp 0 (hes.differentiable (by simp) 0).hasDerivAt
    have h1 := h.unique ((hasDerivAt_id' 0).congr_of_eventuallyEq (.of_forall he))
    exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).1 (hwpos _)
  · have := hw2 (e.symm v)
    rw [he] at this
    linarith

end FurtherProofs.FloerNaturality

end

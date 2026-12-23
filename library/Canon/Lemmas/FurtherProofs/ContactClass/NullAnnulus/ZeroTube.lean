/-
Tubes about circles in the coordinates around the binding of an open book.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPoint
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tubes about two circles

The coordinates about a point of the binding contain a tube about each of the two circles over the
zeros of the pair function.  In these tubes the disc coordinate is that in which the pair function
turns like the plane.

## Main results

* `FurtherProofs.ContactClass.exists_turnedSqueeze`: a squeeze of the plane into a disc.
* `FurtherProofs.ContactClass.exists_thinTube`: the solid tori become thin away from the link.
* `FurtherProofs.ContactClass.exists_leftTube`, `exists_rightTube`: the tubes about the circles.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A squeeze that commutes with the rotations.**  The plane is carried into a disc by a smooth
map that multiplies with a positive function of the norm and is the identity near the centre. -/
theorem exists_turnedSqueeze {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∃ (q : ℝ → ℝ) (g : ℂ → ℂ), ContDiff ℝ ∞ (fun w : ℂ => (q ‖w‖ : ℂ) * w) ∧
      (∀ r, 0 < q r) ∧ (∀ r ≤ c, q r = 1) ∧ ∀ w : ℂ, ‖(q ‖w‖ : ℂ) * w‖ < b ∧
        DifferentiableAt ℝ g (q ‖w‖ * w) ∧ g (q ‖w‖ * w) = w := by
  obtain ⟨ψ, s, hψ, hs, hψb, hsψ, -, hψc, hψr⟩ := Manifold.exists_radialSqueeze (E := ℝ) hc.le hcb
  have hpos : ∀ r, 0 < r → 0 < ψ r := fun r hr => by
    obtain ⟨k, hk, h⟩ := hψr r
    rw [h]
    exact mul_pos hk hr
  have hψid : ∀ r, 0 ≤ r → r ≤ c → ψ r = r := fun r h0 h => hψc r (by rwa [Real.norm_of_nonneg h0])
  set q : ℝ → ℝ := fun r => if r ≤ c then 1 else ψ r / r with hq
  have hq1 : ∀ r ≤ c, q r = 1 := fun r hr => if_pos hr
  have hqr : ∀ r, 0 ≤ r → q r * r = ψ r := fun r hr => by
    rcases le_or_gt r c with h | h
    · rw [hq1 r h, one_mul, hψid r hr h]
    · rw [hq]
      simp only [if_neg h.not_ge]
      exact div_mul_cancel₀ _ (hc.trans h).ne'
  have hqpos : ∀ r, 0 < q r := fun r => by
    rcases le_or_gt r c with h | h
    · rw [hq1 r h]
      exact one_pos
    · exact pos_of_mul_pos_left ((hqr r (hc.trans h).le).symm ▸ hpos r (hc.trans h)) (hc.trans h).le
  have hn : ∀ w : ℂ, ‖(q ‖w‖ : ℂ) * w‖ = ψ ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_of_nonneg (hqpos _).le, hqr _ (norm_nonneg w)]
  refine ⟨q, fun y => (s ‖y‖ / ‖y‖ : ℝ) * y, contDiff_iff_contDiffAt.2 fun w => ?_, hqpos, hq1,
    fun w => ⟨?_, ?_, ?_⟩⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hc] with y hy
      rw [hq1 _ (mem_ball_zero_iff.1 hy).le, Complex.ofReal_one, one_mul, id]
    · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ((ψ ‖w‖ / ‖w‖ : ℝ) : ℂ) * w) w :=
        (Complex.ofRealCLM.contDiff.contDiffAt.comp w ((hψ.contDiffAt.comp w
          (contDiffAt_id.norm ℝ hw)).div (contDiffAt_id.norm ℝ hw) (norm_ne_zero_iff.2 hw))).mul
          contDiffAt_id
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      rw [← hqr _ (norm_nonneg y), mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hy)]
  · rw [hn]
    exact (le_abs_self _).trans_lt (hψb _)
  · rcases eq_or_ne w 0 with rfl | hw
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      rw [mul_zero]
      filter_upwards [ball_mem_nhds (0 : ℂ) hc] with y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · simp
      · have h1 := hsψ ‖y‖
        rw [hψid _ (norm_nonneg y) (mem_ball_zero_iff.1 hy).le] at h1
        rw [h1, div_self (norm_ne_zero_iff.2 hy0), Complex.ofReal_one, one_mul, id]
    · have hy : (q ‖w‖ : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hqpos _).ne') hw
      have h0 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) (q ‖w‖ * w) := contDiffAt_id.norm ℝ hy
      have h1 : ContDiffAt ℝ ∞ s ‖(q ‖w‖ : ℂ) * w‖ := by
        refine hs.contDiffAt (isOpen_ball.mem_nhds ?_)
        rw [hn]
        exact mem_ball_zero_iff.2 (hψb _)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((h1.comp _ h0).div h0
        (norm_ne_zero_iff.2 hy))).mul contDiffAt_id).differentiableAt (by simp)
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp only [hn, hsψ]
      have h1 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
      have h2 : (q ‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos _).ne'
      rw [← hqr _ (norm_nonneg w)]
      push_cast
      field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {j : Fin n}
  {t₀ σ s : ℝ} {o : Manifold.Orientation (𝓡 3) M}

/-- The solid tori are squeezed into thin ones, near the link they do not change. -/
theorem exists_thinTube (hT : T.PreservesOrientation o) {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∃ (T' : Knot.Tube L) (q : ℝ → ℝ), T'.PreservesOrientation o ∧ (∀ r, 0 < q r) ∧
      (∀ r ≤ c, q r = 1) ∧ ∀ w : ℂ, ‖(q ‖w‖ : ℂ) * w‖ < b ∧
        ∀ i t, T' i (t, w) = T i (t, q ‖w‖ * w) := by
  obtain ⟨q, g, hq, hqpos, hq1, hqg⟩ := exists_turnedSqueeze hc hcb
  set D : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, q ‖p.2‖ * p.2) with hD
  have hDs : ContDiff ℝ ∞ D := contDiff_fst.prodMk (hq.comp contDiff_snd)
  have hd : ∀ p, Injective (fderiv ℝ D p) := fun p => (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 := (hDs.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (g ∘ Prod.snd) _ (D p) :=
      (hqg p.2).2.1.hasFDerivAt.comp (D p) hasFDerivAt_snd
    have h3 := h2.comp p h1
    rw [show (g ∘ Prod.snd) ∘ D = Prod.snd from funext fun p => (hqg p.2).2.2] at h3
    have h4 := DFunLike.congr_fun (h3.unique hasFDerivAt_snd) v
    have h5 := DFunLike.congr_fun
      (((hasFDerivAt_fst (p := D p)).comp p h1).unique hasFDerivAt_fst) v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h4 h5
    exact Prod.ext h5.symm h4.symm
  refine ⟨{
    toFun := fun i => T i ∘ D
    contMDiff' := fun i => by
      have h := (T.contMDiff_self i).comp hDs.contMDiff
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    periodic' := fun i t w => T.periodic i t _
    mfderiv_injective' := fun i p => by
      have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ D) p) := by
        rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
          (hDs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        exact (T.mfderiv_self_injective i _).comp (hd p)
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      exact h
    injective' := fun i j s t w w' e => by
      obtain ⟨rfl, hw, hk⟩ := T.injective e
      exact ⟨rfl, (hqg w).2.2.symm.trans ((congrArg g hw).trans (hqg w').2.2), hk⟩
    core' := fun i t => ?_ }, q, fun i => Knot.Tube.preserves_of_preservesAt _ i (x₀ := 0) ?_,
      hqpos, hq1, fun w => ⟨(hqg w).1, fun _ _ => rfl⟩⟩
  · simp [hD, T.core]
  · refine Manifold.Orientation.PreservesAt.comp (f := D) (g := T i) (hT i (D 0))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hDs.contMDiff.mdifferentiableAt (by simp))
    have h1 : D =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℝ × ℂ) hc] with p hp
      rw [hD]
      simp only
      rw [hq1 _ ((norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le), Complex.ofReal_one, one_mul,
        id]
    rw [h1.fderiv_eq, fderiv_id]
    exact lt_of_lt_of_eq one_pos (LinearMap.det_id (A := ℝ) (M := ℝ × ℂ)).symm

/-- The point of the conjugate. -/
theorem conj_pairPoint (m : ℂ) : conj (pairPoint m) = -pairPoint (conj m) := by
  simp [pairPoint, neg_div]

/-- Near the centre the point stays in a disc. -/
theorem norm_pairPoint_lt {m : ℂ} (h : ‖m‖ < 1 / 2) : ‖pairPoint m‖ < 3 := by
  have h1 : ‖m + 1‖ < 3 / 2 := (norm_add_le _ _).trans_lt (by rw [norm_one]; linarith)
  have h2 : 1 / 2 < ‖m - 1‖ := by
    have := norm_sub_norm_le 1 m
    rw [norm_one, norm_sub_rev] at this
    exact (lt_sub_comm.1 (h.trans_le (by norm_num))).trans_le this
  rw [pairPoint, norm_div, norm_mul, Complex.norm_I, one_mul, div_lt_iff₀
      (lt_of_le_of_lt (by norm_num) h2)]
  linarith

/-- A tube about the circle over the zero `-i` if `s = 1`, and about the circle over the zero `i`,
with the opposite direction, if `s = -1`. -/
theorem exists_ringTube (hT : T.PreservesOrientation o) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1)
    (hs : s = 1 ∨ s = -1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K), U.PreservesOrientation o ∧
      ∀ t (w : ℂ), ∃ k : ℝ, 0 < k ∧ (‖w‖ ≤ 1 → k = 1) ∧ ‖(k : ℂ) * w‖ < 2 ∧
        ∀ ζ, ζ = pairPoint (1 / 4 * (k * w) * Complex.exp (-(s * t : ℝ) * Complex.I)) →
          U 0 (t, w) = T j (t₀ + σ * ζ.re,
            ((σ * (40 + s * ζ.im) : ℝ) : ℂ) * Complex.exp ((s * t : ℝ) * Complex.I)) := by
  obtain ⟨q, g, hq, hqpos, hq1, hqg⟩ := exists_turnedSqueeze (b := 2) one_pos one_lt_two
  set m : ℝ × ℂ → ℂ := fun p =>
    1 / 4 * (q ‖p.2‖ * p.2) * Complex.exp (-(s * p.1 : ℝ) * Complex.I) with hm
  set G : ℝ × ℂ → ℝ × ℂ := fun p => (t₀ + σ * (pairPoint (m p)).re,
    ((σ * (40 + s * (pairPoint (m p)).im) : ℝ) : ℂ) *
      Complex.exp ((s * p.1 : ℝ) * Complex.I)) with hG
  have hmn : ∀ p, ‖m p‖ < 1 / 2 := fun p => by
    have h1 := (hqg p.2).1
    rw [hm]
    simp only
    rw [norm_mul, norm_mul (1 / 4 : ℂ), ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      mul_one, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    linarith
  have hm1 : ∀ p, m p ≠ 1 := fun p h => by
    have := hmn p
    rw [h] at this
    norm_num at this
  have hm' : ContDiff ℝ ∞ m := by
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (-(s * p.1 : ℝ) : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).neg
    exact (contDiff_const.mul (hq.comp contDiff_snd)).mul (h3.mul contDiff_const).cexp
  have hZ : ContDiff ℝ ∞ fun p => pairPoint (m p) := contDiff_iff_contDiffAt.2 fun p =>
    (contDiffAt_pairPoint (hm1 p)).comp p hm'.contDiffAt
  have hG' : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun p => (pairPoint (m p)).re := Complex.reCLM.contDiff.comp hZ
    have h2 : ContDiff ℝ ∞ fun p => (pairPoint (m p)).im := Complex.imCLM.contDiff.comp hZ
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((s * p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    exact (contDiff_const.add (contDiff_const.mul h1)).prodMk ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul h2)))).mul
        (h3.mul contDiff_const).cexp)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr : ∀ p, 0 < σ * (40 + s * (pairPoint (m p)).im) := fun p => by
    have h1 := abs_le.1 (Complex.abs_im_le_norm (pairPoint (m p)))
    have h2 := norm_pairPoint_lt (hmn p)
    refine mul_pos hσ ?_
    rcases hs with rfl | rfl <;> linarith
  have hGn : ∀ p, ‖(G p).2‖ = σ * (40 + s * (pairPoint (m p)).im) := fun p => by
    rw [hG]
    simp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (hr p).le]
  have hG0 : ∀ p, (G p).2 ≠ 0 := fun p => norm_ne_zero_iff.1 (by rw [hGn]; exact (hr p).ne')
  -- a differentiable left inverse
  set Z : ℝ × ℂ → ℂ := fun y =>
    ((y.1 - t₀) / σ : ℝ) + (s * (‖y.2‖ / σ - 40) : ℝ) * Complex.I with hZd
  set D : ℝ × ℂ → ℂ := fun y => y.2 * (‖y.2‖ : ℂ)⁻¹ with hD
  have hGD : ∀ p, D (G p) = Complex.exp ((s * p.1 : ℝ) * Complex.I) := fun p => by
    rw [hD]
    simp only
    rw [hGn, hG]
    simp only
    rw [mul_comm, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (hr p).ne')]
  have hGZ : ∀ p, Z (G p) = pairPoint (m p) := fun p => by
    rw [hZd]
    simp only
    rw [hGn, hG]
    simp only
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hσ.ne', mul_div_cancel_left₀ _ hσ.ne',
      add_sub_cancel_left, ← mul_assoc, hss, one_mul, Complex.re_add_im]
  set Q : ℝ × ℂ → ℂ := fun y => 4 * ((Z y + Complex.I) * (Z y - Complex.I)⁻¹) * D y with hQ
  have hGQ : ∀ p, Q (G p) = q ‖p.2‖ * p.2 := fun p => by
    rw [hQ]
    simp only
    rw [hGD, hGZ, pairPoint_add_I (hm1 p), mul_inv_cancel_right₀
      (sub_ne_zero.2 (pairPoint_ne_I (hm1 p))), hm]
    simp only
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    ring
  have hQd : ∀ p, DifferentiableAt ℝ D (G p) ∧ DifferentiableAt ℝ Q (G p) := fun p => by
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ‖y.2‖) (G p) := contDiffAt_snd.norm ℝ (hG0 p)
    have h2 : ContDiffAt ℝ ∞ D (G p) := contDiffAt_snd.mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h1).inv
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hG0 p))))
    have h3 : ContDiffAt ℝ ∞ Z (G p) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_fst.sub contDiffAt_const).div_const σ)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.mul
          ((h1.div_const σ).sub contDiffAt_const))).mul contDiffAt_const)
    have h4 : ContDiffAt ℝ ∞ Q (G p) := (contDiffAt_const.mul ((h3.add contDiffAt_const).mul
      ((h3.sub contDiffAt_const).inv (by
        rw [hGZ]
        exact sub_ne_zero.2 (pairPoint_ne_I (hm1 p)))))).mul h2
    exact ⟨h2.differentiableAt (by simp), h4.differentiableAt (by simp)⟩
  have hd : ∀ p, Injective (fderiv ℝ G p) := fun p => (injective_iff_map_eq_zero _).2 fun v hv => by
    have hGp := (hG'.differentiable (by simp) p).hasFDerivAt
    have h1 := (hQd p).1.hasFDerivAt.comp p hGp
    have h2 := ((hGQ p ▸ (hqg p.2).2.1).hasFDerivAt.comp _ (hQd p).2.hasFDerivAt).comp p hGp
    rw [show (g ∘ Q) ∘ G = Prod.snd from funext fun p => by
      rw [comp_apply, comp_apply, hGQ, (hqg p.2).2.2]] at h2
    rw [show D ∘ G = fun p => Complex.exp ((s * p.1 : ℝ) * Complex.I) from funext hGD] at h1
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => Complex.exp ((s * p.1 : ℝ) * Complex.I)) _ p :=
      ((Complex.ofRealCLM.hasFDerivAt.comp p
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).const_mul s)).mul_const Complex.I).cexp
    have h4 := DFunLike.congr_fun (h1.unique h3) v
    have h5 := DFunLike.congr_fun (h2.unique hasFDerivAt_snd) v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h4 h5
    refine Prod.ext ?_ h5.symm
    have h6 : 0 = Complex.exp ((s * p.1 : ℝ) * Complex.I) * (Complex.I * ((s * v.1 : ℝ) : ℂ)) := h4
    have h7 := (mul_eq_zero.1 ((mul_eq_zero.1 h6.symm).resolve_left
      (Complex.exp_ne_zero _))).resolve_left Complex.I_ne_zero
    have h8 : s * (s * v.1) = 0 := by rw [Complex.ofReal_eq_zero.1 h7, mul_zero]
    rwa [← mul_assoc, hss, one_mul] at h8
  have hinj : ∀ t t' w w', T j (G (t, w)) = T j (G (t', w')) →
      w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := fun t t' w w' h => by
    obtain ⟨-, h1, k, hk⟩ := T.injective (h : T j ((G (t, w)).1, (G (t, w)).2) =
      T j ((G (t', w')).1, (G (t', w')).2))
    have h2 : ∀ p, |(G p).1 - t₀| ≤ 3 * σ := fun p => by
      rw [hG]
      simp only
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Complex.abs_re_le_norm _).trans (norm_pairPoint_lt (hmn p)).le) hσ.le
    have h3 := abs_le.1 (h2 (t, w))
    have h4 := abs_le.1 (h2 (t', w'))
    have h5 : k = 0 := by
      have h6 : |(k : ℝ) * (2 * π)| < 2 * π := by
        rw [← hk, abs_lt]
        constructor <;> linarith [Real.pi_gt_three]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h6
      have h7 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
    rw [h5, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    have h6 : G (t, w) = G (t', w') := Prod.ext hk h1
    have h7 := hGD (t, w)
    have h8 := hGQ (t, w)
    rw [h6, hGD] at h7
    rw [h6, hGQ] at h8
    refine ⟨?_, ?_⟩
    · rw [← (hqg w).2.2, ← (hqg w').2.2, ← h8]
    · obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 h7
      have h9 : s * t' = s * t + i * (2 * π) := by
        have : ((s * t' : ℝ) : ℂ) * Complex.I = ((s * t + i * (2 * π) : ℝ) : ℂ) * Complex.I := by
          rw [hi]
          push_cast
          ring
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
      rcases hs with rfl | rfl
      · exact ⟨-i, by push_cast; linarith⟩
      · exact ⟨i, by linarith⟩
  have hper : ∀ t w, G (t + 2 * π, w) = G (t, w) := fun t w => by
    have h1 : ∀ x : ℝ, x = s ∨ x = -s → Complex.exp ((x * (t + 2 * π) : ℝ) * Complex.I) =
        Complex.exp ((x * t : ℝ) * Complex.I) := fun x hx => by
      refine Complex.exp_eq_exp_iff_exists_int.2 ?_
      have h2 : x = 1 ∨ x = -1 := by
        rcases hx with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
      rcases h2 with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩
    have h2 : m (t + 2 * π, w) = m (t, w) := by
      have h3 := h1 (-s) (Or.inr rfl)
      rw [neg_mul, neg_mul, Complex.ofReal_neg, Complex.ofReal_neg] at h3
      rw [hm]
      simp only
      rw [h3]
    rw [hG]
    simp only
    rw [h2, h1 s (Or.inl rfl)]
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T j ∘ G) := (T.contMDiff_self j).comp hG'.contMDiff
  have hdT : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j ∘ G) p) := fun p => by
    rw [mfderiv_comp p ((T.contMDiff_self j).mdifferentiableAt (by simp))
      (hG'.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (T.mfderiv_self_injective j _).comp (hd p)
  have hf' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T j ∘ G) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hf
    exact hf
  have hdT' : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j ∘ G) p) := fun p => by
    have := hdT p
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  let K : Knot.Link (𝓡 3) M 1 :=
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun _ t => (T j ∘ G) (t, 0)
      contMDiff' := fun _ => hf.comp (contDiff_id.prodMk contDiff_const).contMDiff
      periodic' := fun _ t => congrArg (T j) (hper t 0)
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hf' (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hdT' (t, 0))
      injective' := fun i j t t' he => ⟨Subsingleton.elim i j, (hinj t t' 0 0 he).2⟩ }
  let U : Knot.Tube K :=
    { toFun := fun _ => T j ∘ G
      contMDiff' := fun _ => hf'
      periodic' := fun _ t w => congrArg (T j) (hper t w)
      mfderiv_injective' := fun _ => hdT'
      injective' := fun i j t t' z z' he => ⟨Subsingleton.elim i j, hinj t t' z z' he⟩
      core' := fun _ _ => rfl }
  refine ⟨K, U, fun i => U.preserves_of_preservesAt i (x₀ := 0) ?_, fun t w =>
    ⟨q ‖w‖, hqpos _, hq1 _, (hqg w).1, ?_⟩⟩
  · refine Manifold.Orientation.PreservesAt.comp (f := G) (g := T j) (hT j (G 0))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      ((T.contMDiff_self j).mdifferentiableAt (by simp)) (hG'.contMDiff.mdifferentiableAt (by simp))
    have hm0 : m 0 = 0 := by simp [hm]
    have e0 : HasFDerivAt (fun w : ℂ => (q ‖w‖ : ℂ) * w) (ContinuousLinearMap.id ℝ ℂ)
        (0 : ℝ × ℂ).2 := by
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with y hy
      rw [hq1 _ (mem_ball_zero_iff.1 hy).le, Complex.ofReal_one, one_mul, id]
    have e1 : HasFDerivAt (fun p : ℝ × ℂ => ((s * p.1 : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (s • ContinuousLinearMap.fst ℝ ℝ ℂ)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp 0 (hasFDerivAt_fst.const_mul s)
    have e2 : HasFDerivAt m ((1 / 4 : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ) 0 := by
      refine (((e0.comp 0 hasFDerivAt_snd).const_mul (1 / 4 : ℂ)).mul
        ((e1.neg.mul_const Complex.I).cexp)).congr_fderiv ?_
      ext v <;> simp
    have e4 := (hasDerivAt_pairPoint (hm1 0)).comp_hasFDerivAt (0 : ℝ × ℂ) e2
    have e5 := ((Complex.reCLM.hasFDerivAt.comp (0 : ℝ × ℂ) e4).const_mul σ).const_add t₀
    have e6 := (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℝ × ℂ)
      ((((Complex.imCLM.hasFDerivAt.comp (0 : ℝ × ℂ) e4).const_mul s).const_add 40).const_mul
        σ)).mul (e1.mul_const Complex.I).cexp
    have e7 : HasFDerivAt G _ 0 := e5.prodMk e6
    rw [e7.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Manifold3.realComplexBasis,
      Matrix.det_fin_three]
    rcases hs with rfl | rfl <;>
    · norm_num [LinearMap.toMatrix_apply, Manifold3.realComplexBasis_zero, div_neg,
        Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
        Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
        Manifold3.realComplexBasis_repr_two, hm0, pairPoint]
      positivity
  · rintro _ rfl
    rfl

/-- The tube about the circle over the zero `-i`. -/
theorem exists_leftTube (hT : T.PreservesOrientation o) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K), U.PreservesOrientation o ∧
      ∀ t (w : ℂ), ∃ k : ℝ, 0 < k ∧ (‖w‖ ≤ 1 → k = 1) ∧ ‖(k : ℂ) * w‖ < 2 ∧ U 0 (t, w) =
        roundMap T j t₀ σ (pairPoint (1 / 4 * (k * w) * Complex.exp (-t * Complex.I))) t := by
  obtain ⟨K, U, hU, h⟩ := exists_ringTube (j := j) (t₀ := t₀) hT hσ hσ1 (Or.inl rfl)
  refine ⟨K, U, hU, fun t w => ?_⟩
  obtain ⟨k, hk, hk1, hk2, h1⟩ := h t w
  refine ⟨k, hk, hk1, hk2, (h1 _ rfl).trans ?_⟩
  rw [roundMap, one_mul, one_mul]

/-- The tube about the circle over the zero `i`. -/
theorem exists_rightTube (hT : T.PreservesOrientation o) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K), U.PreservesOrientation o ∧
      ∀ t (w : ℂ), ∃ k : ℝ, 0 < k ∧ (‖w‖ ≤ 1 → k = 1) ∧ ‖(k : ℂ) * w‖ < 2 ∧ U 0 (t, w) =
        roundMap T j t₀ σ (-pairPoint (1 / 4 * conj (k * w) * Complex.exp (-t * Complex.I)))
          (-t) := by
  obtain ⟨K, U, hU, h⟩ := exists_ringTube (j := j) (t₀ := t₀) hT hσ hσ1 (Or.inr rfl)
  refine ⟨K, U, hU, fun t w => ?_⟩
  obtain ⟨k, hk, hk1, hk2, h1⟩ := h t w
  refine ⟨k, hk, hk1, hk2, (h1 _ rfl).trans ?_⟩
  have h2 : -pairPoint (1 / 4 * conj (k * w) * Complex.exp (-t * Complex.I)) =
      conj (pairPoint (1 / 4 * (k * w) * Complex.exp (-(-1 * t : ℝ) * Complex.I))) := by
    rw [conj_pairPoint, map_mul, map_mul, ← Complex.exp_conj]
    simp [Complex.conj_ofNat]
  rw [h2, roundMap, Complex.conj_re, Complex.conj_im, neg_one_mul, neg_one_mul]

end FurtherProofs.ContactClass

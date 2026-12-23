/-
The disc between the folded surfaces in the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SquareRing
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftPath
import Mathlib.Data.Real.Sign

/-!
# The disc between the folded surfaces

The folded surfaces in the ring do not meet the disc on which the logarithm of `|q.1|` vanishes.
Near this disc `foldHole` has two square roots, and on the covering one of them is distinguished.
So there is a map of the covering to the circle which is `1` off a neighbourhood of the disc and
which goes once round the circle when the disc is crossed.

## Main definitions

* `FurtherProofs.PropertyP.holeRoot`: a square root of the function whose zeros are the holes.
* `FurtherProofs.PropertyP.foldAngle`: the map to the circle.

## Main results

* `FurtherProofs.PropertyP.exists_foldTorus`, `FurtherProofs.PropertyP.exists_foldPath`: the two
  sides of the disc, and a path across it.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Root

variable {F : RingHole} {m : ℕ}

theorem RingHole.root_zero_sq (x : F.piece m) :
    F.root m 0 x ^ 2 = (F.base m x).1 ^ m * F (F.base m x) := IsLabelling.root_sq 0 x

theorem RingHole.root_one_sq (x : F.piece m) : F.root m 1 x ^ 2 = (F.base m x).1 :=
  IsLabelling.root_sq 1 x

theorem RingHole.root_smul (g : Fin 2 → ℤˣ) (i : Fin 2) (x : F.piece m) :
    F.root m i (g • x) = (g i : ℤ) * F.root m i x := IsLabelling.root_smul g i x

theorem RingHole.eq_of_root_eq {x y : F.piece m} (h : F.base m x = F.base m y)
    (h0 : F.root m 0 x = F.root m 0 y) (h1 : F.root m 1 x = F.root m 1 y) : x = y :=
  IsLabelling.ext h (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem RingHole.contMDiff_ringLog_base :
    ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x : F.piece m => ringLog (F.base m x) := fun x =>
  (contDiffOn_log_norm.contDiffAt ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds
    (F.base_mem x).1.1)).contMDiffAt.comp x (F.contMDiff_base x)

theorem RingHole.exists_root_eq {q : ℂ × ℂ} (hq : q ∈ F.part) {r : Fin 2 → ℂ}
    (h : ∀ i, r i ^ 2 = F.label m i q) :
    ∃ x : F.piece m, F.base m x = q ∧ ∀ i, F.root m i x = r i :=
  IsLabelling.exists_root_eq _ _ _ hq h

/-- A square root of the function whose zeros are the holes. -/
def holeRoot (x : F.piece m) : ℂ := F.root m 0 x * (F.root m 1 x ^ m)⁻¹

theorem continuous_holeRoot : Continuous (holeRoot : F.piece m → ℂ) :=
  (F.continuous_root m 0).mul (((F.continuous_root m 1).pow m).inv₀ fun x =>
    pow_ne_zero m (IsLabelling.root_ne_zero 1 x))

theorem holeRoot_sq (x : F.piece m) : holeRoot x ^ 2 = F (F.base m x) := by
  rw [holeRoot, mul_pow, RingHole.root_zero_sq, inv_pow, pow_right_comm, RingHole.root_one_sq,
    mul_comm ((F.base m x).1 ^ m), mul_inv_cancel_right₀ (pow_ne_zero m (F.base_mem x).1.1)]

theorem holeRoot_ne_zero (x : F.piece m) : holeRoot x ≠ 0 := fun h =>
  (F.base_mem x).2 (by rw [← holeRoot_sq, h, zero_pow two_ne_zero])

theorem holeRoot_smul (g : Fin 2 → ℤˣ) (x : F.piece m) :
    holeRoot (g • x) = ((g 0 * g 1 ^ m : ℤˣ) : ℤ) * holeRoot x := by
  have h1 : ((((g 1 ^ m : ℤˣ) : ℤ) : ℂ))⁻¹ = ((g 1 ^ m : ℤˣ) : ℤ) := by
    rcases Int.units_eq_one_or (g 1 ^ m) with h | h <;> simp [h]
  rw [holeRoot, RingHole.root_smul, RingHole.root_smul, mul_pow, mul_inv, Units.val_mul,
    Int.cast_mul, ← h1, holeRoot]
  push_cast
  ring

end Root

variable {m : ℕ}

/-- The holes are away from the disc. -/
theorem le_re_foldRing {q : ℂ × ℂ} (hq : |ringLog q| ≤ 1 / 2) : 1 / 4 ≤ (foldRing q).re := by
  have h1 : (foldRing q).re = ‖q.2‖ ^ 2 - ringLog q ^ 2 + ringBump q / 2 := by
    show (foldHole q).re = _
    rw [foldHole, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im]
    simp [ringLog]
  have h2 : ringLog q ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (ringLog q)]
  have h3 : 0 ≤ ringBump q := Real.smoothTransition.nonneg _
  rw [h1]
  rcases le_or_gt (‖q.2‖ ^ 2) (3 / 4) with h4 | h4
  · have h5 : ringBump q = 1 := Real.smoothTransition.one_of_one_le (by
      show 1 ≤ 2 - ringLog q ^ 2 - ‖q.2‖ ^ 2
      linarith)
    rw [h5]
    linarith [sq_nonneg ‖q.2‖]
  · linarith

/-- Near the disc the real part of the root does not vanish. -/
theorem re_holeRoot_ne_zero {x : foldRing.piece m} (hx : |ringLog (foldRing.base m x)| ≤ 1 / 2) :
    (holeRoot x).re ≠ 0 := fun h => by
  have h1 := le_re_foldRing hx
  rw [← holeRoot_sq, sq, Complex.mul_re, h] at h1
  nlinarith [sq_nonneg (holeRoot x).im]

/-- **The map to the circle** which goes once round the circle at the disc between the surfaces. -/
def foldAngle (x : foldRing.piece m) : ℂ :=
  Complex.exp (2 * Real.pi * (Real.sign (holeRoot x).re *
    Real.smoothTransition (ringLog (foldRing.base m x) + 1 / 2) : ℝ) * Complex.I)

theorem norm_foldAngle (x : foldRing.piece m) : ‖foldAngle x‖ = 1 := by
  rw [foldAngle, Complex.norm_exp]
  simp

/-- The map is `1` off a neighbourhood of the disc. -/
theorem foldAngle_of_le {x : foldRing.piece m} (hx : 1 / 2 ≤ |ringLog (foldRing.base m x)|) :
    foldAngle x = 1 := by
  have h1 (s t : ℝ) (hs : s = -1 ∨ s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
      Complex.exp (2 * Real.pi * (s * t : ℝ) * Complex.I) = 1 := by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, s * t = n := by
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]
    rw [hn, Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  refine h1 _ _ (Real.sign_apply_eq _) ?_
  rcases le_abs.1 hx with h | h
  · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))
  · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))

theorem contMDiff_foldAngle : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ (foldAngle : foldRing.piece m → ℂ) := by
  have hl := foldRing.contMDiff_ringLog_base (m := m)
  intro x
  by_cases hx : (holeRoot x).re = 0
  · have h1 : 1 / 2 < |ringLog (foldRing.base m x)| := by
      by_contra! h1
      exact re_holeRoot_ne_zero h1 hx
    refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(hl.continuous.abs.continuousAt).eventually (lt_mem_nhds h1)] with y hy
    exact foldAngle_of_le hy.le
  · have h1 : ∀ᶠ y in 𝓝 x, Real.sign (holeRoot y).re = Real.sign (holeRoot x).re := by
      have h2 : ContinuousAt (fun y : foldRing.piece m => (holeRoot y).re) x :=
        (Complex.continuous_re.comp continuous_holeRoot).continuousAt
      rcases lt_or_gt_of_ne hx with h3 | h3
      · filter_upwards [h2.eventually (gt_mem_nhds h3)] with y hy
        rw [Real.sign_of_neg hy, Real.sign_of_neg h3]
      · filter_upwards [h2.eventually (lt_mem_nhds h3)] with y hy
        rw [Real.sign_of_pos hy, Real.sign_of_pos h3]
    have h4 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * Real.pi * (Real.sign (holeRoot x).re *
        Real.smoothTransition (t + 1 / 2) : ℝ) * Complex.I) :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))))).mul
          contDiff_const).cexp
    refine (h4.comp_contMDiff hl x).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy
    rw [foldAngle, hy]
    rfl

theorem foldAngle_smul (g : Fin 2 → ℤˣ) (x : foldRing.piece m) :
    g 0 * g 1 ^ m = 1 ∧ foldAngle (g • x) = foldAngle x ∨
      g 0 * g 1 ^ m = -1 ∧ foldAngle (g • x) = conj (foldAngle x) := by
  have h1 := holeRoot_smul g x
  refine (Int.units_eq_one_or (g 0 * g 1 ^ m)).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
  · rw [h, Units.val_one, Int.cast_one, one_mul] at h1
    rw [foldAngle, h1, RingHole.base_smul, foldAngle]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
    rw [foldAngle, h1, RingHole.base_smul, foldAngle, ← Complex.exp_conj, Complex.neg_re,
      Real.sign_neg]
    congr 1
    simp [Complex.conj_ofNat]

/-! ### Tori around the surfaces and a path between them -/

/-- A part of the ring in coordinates. -/
private theorem foldRing_apply {w z : ℂ} (hw : ‖w‖ ≤ 1) (hz : ‖z‖ = Real.exp w.re) :
    (z, (w.im : ℂ)) ∈ ring 3 ∧ ringLog (z, (w.im : ℂ)) = w.re ∧
      ringHeight (z, (w.im : ℂ)) = ‖w‖ ^ 2 ∧ foldRing (z, (w.im : ℂ)) = 1 / 2 - w ^ 2 := by
  have h1 : ringLog (z, (w.im : ℂ)) = w.re := by
    show Real.log ‖z‖ = _
    rw [hz, Real.log_exp]
  have h2 : ringHeight (z, (w.im : ℂ)) = ‖w‖ ^ 2 := by
    show ringLog (z, (w.im : ℂ)) ^ 2 + ‖(w.im : ℂ)‖ ^ 2 = _
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  have h4 : ringBump (z, (w.im : ℂ)) = 1 := Real.smoothTransition.one_of_one_le (by
    have h5 : ringLog (z, (w.im : ℂ)) ^ 2 + ‖(w.im : ℂ)‖ ^ 2 = ‖w‖ ^ 2 := h2
    show 1 ≤ 2 - ringLog (z, (w.im : ℂ)) ^ 2 - ‖(w.im : ℂ)‖ ^ 2
    linarith)
  refine ⟨⟨fun h => ?_, h2.trans_lt (by linarith)⟩, h1, h2, ?_⟩
  · have h5 : z = 0 := h
    rw [h5, norm_zero] at hz
    exact (Real.exp_pos _).ne hz
  · have h5 : Real.log ‖z‖ = w.re := h1
    show foldHole (z, (w.im : ℂ)) = _
    rw [foldHole, h4, h5]
    apply Complex.ext <;> simp [sq] <;> ring

/-- **A torus around one of the surfaces.**  Its part of the covering is connected. -/
theorem exists_foldTorus (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ∃ S : Set (foldRing.piece m),
    IsPreconnected S ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S, g • x ∈ S) ∧
      (∀ x ∈ S, 1 / 2 < ε * ringLog (foldRing.base m x) ∧ ringHeight (foldRing.base m x) < 1 ∧
        1 / 10 ≤ ‖foldRing (foldRing.base m x)‖) ∧
      ∀ x, foldRing.base m x = (Complex.exp (ε * (3 / 5) : ℝ), 0) → x ∈ S := by
  have hε1 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨s, hs, hs1, hs2⟩ : ∃ s : ℝ, s ^ 2 = 1 / 2 ∧ 7 / 10 ≤ s ∧ s ≤ 71 / 100 :=
    ⟨√(1 / 2), Real.sq_sqrt (by norm_num), Real.le_sqrt_of_sq_le (by norm_num),
      Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = s - 3 / 5 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by linarith
  let e (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
  have he (t : ℝ) : ‖e t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let w (t : ℝ) : ℂ := ε * (s + ρ * e t)
  have hw (t : ℝ) : ‖w t‖ ≤ 9 / 10 := by
    have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, h1, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, he, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg hρ0.le]
    linarith
  have hwre (t : ℝ) : 1 / 2 < ε * (w t).re := by
    have h1 := Complex.abs_re_le_norm (e t)
    rw [he, abs_le] at h1
    have h2 : ε * (w t).re = s + ρ * (e t).re := by
      simp only [w, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      rw [← mul_assoc, ← sq, hε1, one_mul]
    rw [h2]
    nlinarith
  have hwsq (t : ℝ) : 1 / 2 - w t ^ 2 = -(ρ * e t * (2 * s + ρ * e t)) := by
    have h1 : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε1
    have h2 : (s : ℂ) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_pow, hs]
      simp
    simp only [w, mul_pow, h1, one_mul]
    linear_combination -h2
  have h2s (t : ℝ) : 1 ≤ (2 * s + ρ * e t).re := by
    have h1 := Complex.abs_re_le_norm (e t)
    rw [he, abs_le] at h1
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith
  have h2s0 (t : ℝ) : (2 * s + ρ * e t : ℂ) ∈ Complex.slitPlane :=
    .inl (zero_lt_one.trans_le (h2s t))
  let z (p : ℝ × ℝ) : ℂ := (w p.2).re + p.1 * Complex.I
  let b (p : ℝ × ℝ) : ℂ × ℂ := (Complex.exp (z p), (w p.2).im)
  have hb (p : ℝ × ℝ) := foldRing_apply (w := w p.2) (z := Complex.exp (z p))
    ((hw p.2).trans (by norm_num)) (by simp [Complex.norm_exp, z])
  have hb0 (p : ℝ × ℝ) : b p ∈ foldRing.part := ⟨(hb p).1, by
    rw [(hb p).2.2.2, hwsq]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne')
      (Complex.exp_ne_zero _)) (Complex.slitPlane_ne_zero (h2s0 _)))⟩
  let r (p : ℝ × ℝ) : Fin 2 → ℂ := ![Complex.exp (z p / 2) ^ m * (√ρ * Complex.I *
    Complex.exp (p.2 / 2 * Complex.I) * Complex.exp (Complex.log (2 * s + ρ * e p.2) / 2)),
      Complex.exp (z p / 2)]
  have hexp (a : ℂ) : Complex.exp (a / 2) ^ 2 = Complex.exp a := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hr (p : ℝ × ℝ) (i : Fin 2) : r p i ^ 2 = foldRing.label m i (b p) := by
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, hexp _⟩
    have h1 : (√ρ : ℂ) ^ 2 = ρ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hρ0.le]
    have h2 : Complex.exp (p.2 / 2 * Complex.I) ^ 2 = e p.2 := by
      rw [div_mul_eq_mul_div, hexp]
    have h3 : Complex.exp (Complex.log (2 * s + ρ * e p.2) / 2) ^ 2 = 2 * s + ρ * e p.2 := by
      rw [hexp, Complex.exp_log (Complex.slitPlane_ne_zero (h2s0 _))]
    show (Complex.exp (z p / 2) ^ m * _) ^ 2 = Complex.exp (z p) ^ m * foldRing (b p)
    rw [(hb p).2.2.2, hwsq, mul_pow, pow_right_comm, hexp, mul_pow, mul_pow, mul_pow, h1, h2, h3,
      Complex.I_sq]
    ring
  choose f hf hfr using fun p => RingHole.exists_root_eq (hb0 p) (hr p)
  have hec : Continuous e := by fun_prop
  have hwc : Continuous fun p : ℝ × ℝ => w p.2 :=
    (continuous_const.add (continuous_const.mul (hec.comp continuous_snd))).const_mul _
  have hz : Continuous z :=
    (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hwc)).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul_const _)
  have hz2 : Continuous fun p => Complex.exp (z p / 2) := (hz.div_const 2).cexp
  have hfc : Continuous f := IsLabelling.continuous_of_root
    ((hz.cexp.prodMk (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hwc))).congr
      fun p => (hf p).symm) (Fin.forall_fin_two.2 ⟨((hz2.pow m).mul ((continuous_const.mul
        (by fun_prop)).mul (((continuous_const.add (continuous_const.mul (hec.comp
          continuous_snd))).clog fun p => h2s0 _).div_const 2).cexp)).congr fun p =>
            (hfr p 0).symm, hz2.congr fun p => (hfr p 1).symm⟩)
  -- the elements of the group are given by translations
  have hσ (u : ℤˣ) : ∃ τ : ℝ, Complex.exp (τ * Complex.I) = 1 ∧
      Complex.exp (τ / 2 * Complex.I) = (u : ℤ) := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨2 * Real.pi, ?_, ?_⟩
      · push_cast
        exact Complex.exp_two_pi_mul_I
      · push_cast
        rw [mul_div_cancel_left₀ _ two_ne_zero]
        exact Complex.exp_pi_mul_I
  have hg (g : Fin 2 → ℤˣ) (p : ℝ × ℝ) : g • f p ∈ range f := by
    obtain ⟨τ₀, h0, h0'⟩ := hσ (g 0 * g 1 ^ m)
    obtain ⟨τ₁, h1, h1'⟩ := hσ (g 1)
    let p' : ℝ × ℝ := (p.1 + τ₁, p.2 + τ₀)
    have h2 : e p'.2 = e p.2 := by
      simp only [e, p', Complex.ofReal_add, add_mul, Complex.exp_add, h0, mul_one]
    have h3 : w p'.2 = w p.2 := by simp only [w, h2]
    have h4 : z p' = z p + τ₁ * Complex.I := by
      simp only [z, h3, p', Complex.ofReal_add, add_mul, add_assoc]
    have h5 : Complex.exp (z p' / 2) = (g 1 : ℤ) * Complex.exp (z p / 2) := by
      rw [h4, add_div, Complex.exp_add, ← h1', div_mul_eq_mul_div, mul_comm]
    have h6 : Complex.exp (p'.2 / 2 * Complex.I) =
        ((g 0 * g 1 ^ m : ℤˣ) : ℤ) * Complex.exp (p.2 / 2 * Complex.I) := by
      rw [← h0', ← Complex.exp_add]
      congr 1
      simp only [p', Complex.ofReal_add]
      ring
    refine ⟨p', RingHole.eq_of_root_eq ?_ ?_ ?_⟩
    · refine (hf p').trans (Eq.trans ?_ ((RingHole.base_smul _ _).trans (hf p)).symm)
      show (Complex.exp (z p'), ((w p'.2).im : ℂ)) = (Complex.exp (z p), ((w p.2).im : ℂ))
      rw [h3, h4, Complex.exp_add, h1, mul_one]
    · rw [RingHole.root_smul]
      refine (hfr p' 0).trans (Eq.trans ?_ (congrArg _ (hfr p 0).symm))
      have h7 : ((g 1 : ℤ) : ℂ) ^ m * ((g 0 * g 1 ^ m : ℤˣ) : ℤ) = (g 0 : ℤ) := by
        have h7 : g 1 ^ m * (g 0 * g 1 ^ m) = g 0 := by
          rw [mul_left_comm, Int.units_mul_self, mul_one]
        exact_mod_cast congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) h7
      show Complex.exp (z p' / 2) ^ m * _ = (g 0 : ℤ) * (Complex.exp (z p / 2) ^ m * _)
      rw [h2, h5, h6, mul_pow, ← h7]
      ring
    · rw [RingHole.root_smul]
      exact (hfr p' 1).trans (h5.trans (congrArg _ (hfr p 1).symm))
  refine ⟨range f, isPreconnected_range hfc, ?_, ?_, fun x hx => ?_⟩
  · rintro g _ ⟨p, rfl⟩
    exact hg g p
  · rintro _ ⟨p, rfl⟩
    have h1 : foldRing.base m (f p) = b p := hf p
    rw [h1, (hb p).2.1, (hb p).2.2.1, (hb p).2.2.2]
    refine ⟨hwre _, ?_, ?_⟩
    · have h2 := hw p.2
      nlinarith [norm_nonneg (w p.2)]
    · have h2 := (h2s p.2).trans (Complex.re_le_norm _)
      rw [hwsq, norm_neg, norm_mul, norm_mul, he, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        mul_one]
      nlinarith
  · have h1 : foldRing.base m (f (0, Real.pi)) = foldRing.base m x := by
      rw [hx]
      refine (hf _).trans ?_
      have h2 : w Real.pi = (ε * (3 / 5) : ℝ) := by
        simp only [w, e, Complex.exp_pi_mul_I, hρ]
        push_cast
        ring
      show (Complex.exp (z (0, Real.pi)), ((w Real.pi).im : ℂ)) = _
      simp only [z, h2, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul,
        add_zero]
    obtain ⟨g, rfl⟩ := RingHole.base_eq_iff.1 h1
    exact hg g _

/-- **A path from one of the tori to the other one**, which goes once round the circle. -/
theorem exists_foldPath (m : ℕ) : ∃ (c : ℝ → foldRing.piece m) (b y : ℝ → ℝ),
    ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c ∧ ContDiff ℝ ∞ b ∧ b 0 = 0 ∧ b 1 = 1 ∧ y 0 = -(3 / 5) ∧
      y 1 = 3 / 5 ∧ ∀ s, foldRing.base m (c s) = (Complex.exp (y s), 0) ∧
        ringHeight (foldRing.base m (c s)) < 1 ∧ 1 / 10 ≤ ‖foldRing (foldRing.base m (c s))‖ ∧
          foldAngle (c s) = Complex.exp (2 * Real.pi * b s * Complex.I) := by
  let y (s : ℝ) : ℝ := 3 / 5 * (2 * Real.smoothTransition s - 1)
  have hy : ContDiff ℝ ∞ y := contDiff_const.mul
    ((contDiff_const.mul Real.smoothTransition.contDiff).sub contDiff_const)
  have hy1 (s) : |y s| ≤ 3 / 5 := by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    rw [abs_le]
    constructor <;> simp only [y] <;> linarith
  let b (s : ℝ) : ℝ := Real.smoothTransition (y s + 1 / 2)
  let q (s : ℝ) : ℂ × ℂ := (Complex.exp (y s), 0)
  have hq (s) := foldRing_apply (w := y s) (z := Complex.exp (y s))
    (by rw [Complex.norm_real]; exact (hy1 s).trans (by norm_num)) (by simp [Complex.norm_exp])
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hq
  have hy2 (s) : 0 < 1 / 2 - y s ^ 2 := by
    have h1 := hy1 s
    rw [← sq_abs]
    nlinarith [abs_nonneg (y s)]
  have hF (s) : foldRing (q s) = (√(1 / 2 - y s ^ 2) : ℂ) ^ 2 := by
    have h1 : (√(1 / 2 - y s ^ 2) : ℂ) ^ 2 = (1 / 2 - y s ^ 2 : ℝ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (hy2 s).le]
    rw [(hq s).2.2.2, h1]
    push_cast
    rfl
  have h0 (s) : 0 < √(1 / 2 - y s ^ 2) := Real.sqrt_pos.2 (hy2 s)
  have hq0 (s) : q s ∈ foldRing.part :=
    ⟨(hq s).1, hF s ▸ pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (h0 s).ne')⟩
  obtain ⟨x₀, -⟩ := (RingHole.range_base (m := m)).ge (hq0 0)
  have : Nonempty ((foldRing.isLabelling m).piece RingHole.finrank_ring isLocalFrameOn_ringFrame) :=
    ⟨x₀⟩
  have hyc : Continuous fun s => Complex.exp (y s / 2) :=
    ((Complex.continuous_ofReal.comp hy.continuous).div_const 2).cexp
  have hexp (s) : Complex.exp (y s / 2) ^ 2 = Complex.exp (y s) := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hrc : Continuous fun s => Complex.exp (y s / 2) ^ m * (√(1 / 2 - y s ^ 2) : ℂ) := by
    have := hy.continuous
    fun_prop
  let ρ : Fin 2 → ℝ → ℂ := ![fun s => Complex.exp (y s / 2) ^ m * √(1 / 2 - y s ^ 2),
    fun s => Complex.exp (y s / 2)]
  obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ → foldRing.piece m, ContMDiffOn 𝓘(ℝ) (𝓡 4) ∞ c univ ∧
      ∀ s ∈ univ, foldRing.base m (c s) = q s ∧ ∀ i, foldRing.root m i (c s) = ρ i s :=
    IsLabelling.exists_lift (hA := foldRing.isLabelling m) (hE := RingHole.finrank_ring)
      (he := isLocalFrameOn_ringFrame) (J := 𝓘(ℝ)) (g := q) (ρ := ρ) isOpen_univ
      (((Complex.ofRealCLM.contDiff.comp hy).cexp.prodMk contDiff_const).contMDiff.contMDiffOn)
      (fun s _ => hq0 s) (Fin.forall_fin_two.2 ⟨hrc.continuousOn, hyc.continuousOn⟩)
      (Fin.forall_fin_two.2 ⟨fun s _ => by
        show (Complex.exp (y s / 2) ^ m * (√(1 / 2 - y s ^ 2) : ℂ)) ^ 2 =
          Complex.exp (y s) ^ m * foldRing (q s)
        rw [mul_pow, pow_right_comm, hexp, hF], fun s _ => hexp s⟩)
  refine ⟨c, b, y, contMDiffOn_univ.1 hc, Real.smoothTransition.contDiff.comp
    (hy.add contDiff_const), ?_, ?_, ?_, ?_, fun s => ?_⟩
  · refine Real.smoothTransition.zero_of_nonpos ?_
    simp only [y, Real.smoothTransition.zero]
    norm_num
  · refine Real.smoothTransition.one_of_one_le ?_
    simp only [y, Real.smoothTransition.one]
    norm_num
  · simp only [y, Real.smoothTransition.zero]
    norm_num
  · simp only [y, Real.smoothTransition.one]
    norm_num
  obtain ⟨h1, h2⟩ := hc' s trivial
  have h3 : holeRoot (c s) = √(1 / 2 - y s ^ 2) := by
    rw [holeRoot, h2, h2]
    show Complex.exp (y s / 2) ^ m * (√(1 / 2 - y s ^ 2) : ℂ) * (Complex.exp (y s / 2) ^ m)⁻¹ = _
    rw [mul_comm, inv_mul_cancel_left₀ (pow_ne_zero m (Complex.exp_ne_zero _))]
  have h4 := hy2 s
  have h5 := hy1 s
  rw [h1, foldAngle, h1, h3, Complex.ofReal_re, Real.sign_of_pos (h0 s), one_mul, (hq s).2.1,
    (hq s).2.2.1, hF, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0 s).le,
    Real.sq_sqrt h4.le]
  refine ⟨rfl, by linarith, ?_, rfl⟩
  rw [← sq_abs]
  nlinarith [abs_nonneg (y s)]

end FurtherProofs.PropertyP

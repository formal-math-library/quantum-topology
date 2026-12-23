/-
The covering of the ring off two surfaces is pushed to the boundary of the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftHomotopy

/-!
# Pushes to the boundary of the ring

Across the ring the zeros of `crossingHole`, `smoothHole` and `foldHole` are two arcs along which
one coordinate increases.  So the ball without the arcs can be pushed to the part near its boundary
in which this coordinate is positive, and the push lifts to the covering of the ring.

## Main definitions

* `FurtherProofs.PropertyP.IsRingPush`: the push of a covering of the ring.

## Main results

* `FurtherProofs.PropertyP.RingHole.exists_homotopy`: homotopies of the ring lift to the covering.
* `FurtherProofs.PropertyP.exists_isRingPush_crossing_log`,
  `FurtherProofs.PropertyP.exists_isRingPush_smooth`: pushes along the axis.
* `FurtherProofs.PropertyP.exists_isRingPush_crossing_im`,
  `FurtherProofs.PropertyP.exists_isRingPush_fold`: pushes across the axis.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Homotopies of the ring -/

/-- **Homotopies of the ring** which do not touch the zeros lift to the covering. -/
theorem RingHole.exists_homotopy {F : RingHole} (m : ℕ) {f : ℝ × (ℂ × ℂ) → ℂ × ℂ}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ F.part)) (h0 : ∀ q ∈ F.part, f (0, q) = q)
    (hF : ∀ s, ∀ q ∈ F.part, f (s, q) ∈ F.part) :
    ∃ H : ℝ × F.piece m → F.piece m, ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ H ∧
      (∀ x, H (0, x) = x) ∧ (∀ s (g : Fin 2 → ℤˣ) x, H (s, g • x) = g • H (s, x)) ∧
      (∀ s x, F.base m (H (s, x)) = f (s, F.base m x)) ∧
        ∀ x, (∀ s, f (s, F.base m x) = F.base m x) → ∀ s, H (s, x) = x := by
  obtain ⟨H, hH, hH0, hHb, hHg, hHc⟩ := IsLabelling.exists_homotopy (hA := F.isLabelling m)
    (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame) (J := 𝓡 4) (φ := id)
    contMDiff_id (f := fun p => f (p.1, F.base m p.2))
    ((contMDiffOn_time_prod_iff.2 hf).comp_contMDiff (contMDiff_fst.prodMk
      (F.contMDiff_base.comp contMDiff_snd)) fun p => ⟨trivial, F.base_mem p.2⟩)
    (fun p => hF _ _ (F.base_mem p.2)) fun x => h0 _ (F.base_mem x)
  exact ⟨H, hH, hH0, fun s g x => hHg g x (g • x) rfl (fun s => by rw [F.base_smul]) s,
    fun s x => hHb (s, x), fun x hx => hHc x fun s => (hx s).trans (hx 0).symm⟩

/-! ### Two arcs in the ball -/

theorem ballHeight_smul (k : ℝ) (v : ℝ × ℂ) :
    ballHeight (k • v) = k ^ 2 * ballHeight v := by
  simp only [ballHeight, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- The squares of the distances to the centre are divided by these numbers. -/
private theorem squeeze_spec {t N : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    let d := 1 + t * Real.smoothTransition (N - 3) * (N / 6 - 1)
    0 < d ∧ (d = 1 ∨ 3 ≤ N ∧ 3 ≤ d⁻¹ * N) ∧ (N < 9 ∨ t = 1 → d⁻¹ * N < 9) ∧
      (t = 1 → 4 < N → 4 < d⁻¹ * N) := by
  set c := t * Real.smoothTransition (N - 3) with hc
  have h2 : 0 ≤ c := mul_nonneg h0 (Real.smoothTransition.nonneg _)
  have h3 : c ≤ 1 :=
    mul_le_one₀ h1 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have h6 : t = 1 → 4 < N → c = 1 := fun h6 h7 => by
    rw [hc, h6, one_mul, Real.smoothTransition.one_of_one_le (by linarith)]
  rcases le_or_gt N 3 with h4 | h4
  · have h5 : c = 0 := by rw [hc, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    simp only [h5, zero_mul, add_zero, inv_one, one_mul, zero_lt_one, true_or, true_and]
    exact ⟨fun _ => by linarith, fun _ h => h⟩
  · have h5 : 0 < 1 + c * (N / 6 - 1) := by nlinarith
    refine ⟨h5, .inr ⟨h4.le, (le_inv_mul_iff₀ h5).2 (by nlinarith)⟩,
      fun h => (inv_mul_lt_iff₀ h5).2 ?_, fun h7 h8 => (lt_inv_mul_iff₀ h5).2 ?_⟩
    · rcases lt_or_ge N 9 with h7 | h7
      · nlinarith
      · rw [h6 (h.resolve_left h7.not_gt) (by linarith)]
        linarith
    · rw [h6 h7 h8]
      linarith

/-- The graphs of `p` and `-p` are two arcs which are straight near the boundary of the ball. -/
private structure IsArc (p : ℝ → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ p
  ne_zero (h : ℝ) : p h ≠ 0
  sq_mul (k h : ℝ) : 2 ≤ ballHeight (h, p h) → 2 ≤ k ^ 2 * ballHeight (h, p h) →
    p (k * h) ^ 2 = k ^ 2 * p h ^ 2

/-- **A push of the ball along two arcs.** -/
private theorem IsArc.exists_ballPush {p : ℝ → ℂ} (hp : IsArc p) {D : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ}
    (hD : ∀ v, ballHeight (D v) = ballHeight v) {a : ℝ} (ha : 5 ≤ |a|) :
    ∃ f : ℝ → ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => f p.1 p.2) ∧ (∀ v, f 0 v = v) ∧
      (∀ s v, (D (f s v)).2 ^ 2 = p (D (f s v)).1 ^ 2 → (D v).2 ^ 2 = p (D v).1 ^ 2) ∧
        ∀ v, ballHeight v < 9 → (∀ s, ballHeight (f s v) < 9) ∧ 4 < ballHeight (f 1 v) ∧
          0 < a * (D (f 1 v)).1 := by
  let α (s : ℝ) : ℝ := Real.smoothTransition (3 * s)
  let β (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 1) * a
  let P (s : ℝ) (v : ℝ × ℂ) : ℝ × ℂ :=
    ((D v).1 + β s, (D v).2 * (p ((D v).1 + β s) * (p (D v).1)⁻¹))
  let δ (s : ℝ) (v : ℝ × ℂ) : ℝ := 1 + α s * Real.smoothTransition (ballHeight (P s v) - 3) *
    (ballHeight (P s v) / 6 - 1)
  have h1 (s : ℝ) (v : ℝ × ℂ) := squeeze_spec (t := α s) (N := ballHeight (P s v))
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  let f (s : ℝ) (v : ℝ × ℂ) : ℝ × ℂ := (√(δ s v))⁻¹ • D.symm (P s v)
  have h2 (s : ℝ) (v : ℝ × ℂ) : D (f s v) = (√(δ s v))⁻¹ • P s v := by
    rw [map_smul, D.apply_symm_apply]
  have h3 (s : ℝ) (v : ℝ × ℂ) : ballHeight (f s v) = (δ s v)⁻¹ * ballHeight (P s v) := by
    rw [← hD, h2, ballHeight_smul, inv_pow, Real.sq_sqrt (h1 s v).1.le]
  have hP0 {s : ℝ} (hs : 3 * s ≤ 1) (v : ℝ × ℂ) : P s v = D v := by
    have h4 : β s = 0 := by simp [β, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
    simp only [P, h4, add_zero, mul_inv_cancel₀ (hp.ne_zero _), mul_one]
  have hα {s : ℝ} (hs : 1 ≤ 3 * s) : α s = 1 := Real.smoothTransition.one_of_one_le hs
  have hP1 (v : ℝ × ℂ) : (P 1 v).1 = (D v).1 + a := by
    simp only [P, β, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * 1 - 1 by norm_num),
      one_mul]
  have h4 {v : ℝ × ℂ} (hv : ballHeight v < 9) : 2 * |a| < a * (P 1 v).1 := by
    have h5 : |(D v).1| < 3 := abs_lt_of_sq_lt_sq (by
      rw [← hD, ballHeight] at hv
      linarith [sq_nonneg ‖(D v).2‖]) (by norm_num)
    rw [hP1, mul_add, ← sq, ← sq_abs]
    have h6 := neg_abs_le (a * (D v).1)
    rw [abs_mul] at h6
    nlinarith
  refine ⟨f, ?_, fun v => ?_, fun s v h => ?_, fun v hv => ⟨fun s => ?_, ?_, ?_⟩⟩
  · have hα' : ContDiff ℝ ∞ α :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hβ' : ContDiff ℝ ∞ β := (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const
    have hD' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => D p.2 := D.contDiff.comp contDiff_snd
    have hP' : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => P p.1 p.2 :=
      (hD'.fst.add (hβ'.comp contDiff_fst)).prodMk (hD'.snd.mul ((hp.contDiff.comp
        (hD'.fst.add (hβ'.comp contDiff_fst))).mul ((hp.contDiff.comp hD'.fst).inv
          fun _ => hp.ne_zero _)))
    have hN : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => ballHeight (P p.1 p.2) :=
      (hP'.fst.pow 2).add (hP'.snd.norm_sq ℝ)
    have hδ : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => δ p.1 p.2 :=
      contDiff_const.add (((hα'.comp contDiff_fst).mul (Real.smoothTransition.contDiff.comp
        (hN.sub contDiff_const))).mul ((hN.div_const 6).sub contDiff_const))
    exact ((hδ.sqrt fun p => (h1 _ _).1.ne').inv fun p => (Real.sqrt_pos.2 (h1 _ _).1).ne').smul
      (D.symm.contDiff.comp hP')
  · have h5 : δ 0 v = 1 := by simp [δ, α]
    show (√(δ 0 v))⁻¹ • D.symm (P 0 v) = v
    rw [h5, hP0 (by norm_num), D.symm_apply_apply, Real.sqrt_one, inv_one, one_smul]
  · have h5 : (P s v).2 ^ 2 = p (P s v).1 ^ 2 := by
      rw [h2] at h
      rcases (h1 s v).2.1 with h6 | ⟨h6, h7⟩
      · change δ s v = 1 at h6
        rwa [h6, Real.sqrt_one, inv_one, one_smul] at h
      · set k := (√(δ s v))⁻¹ with hk'
        have h8 : k ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (h1 s v).1).ne'
        change (k • (P s v).2) ^ 2 = p (k * (P s v).1) ^ 2 at h
        have h9 : ballHeight (k * (P s v).1, p (k * (P s v).1)) = k ^ 2 * ballHeight (P s v) := by
          rw [← ballHeight_smul]
          exact congrArg (_ + ·) (by rw [← norm_pow, ← h, norm_pow]; rfl)
        have h10 : k ^ 2 * ballHeight (P s v) = (δ s v)⁻¹ * ballHeight (P s v) := by
          rw [hk', inv_pow, Real.sq_sqrt (h1 s v).1.le]
        have h11 := hp.sq_mul k⁻¹ (k * (P s v).1)
          (by rw [h9, h10]; exact (by norm_num : (2 : ℝ) ≤ 3).trans h7)
          (by rw [h9, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 h8)]; linarith)
        rw [inv_mul_cancel_left₀ h8, ← h] at h11
        rw [h11, Complex.real_smul, Complex.ofReal_inv, inv_pow, mul_pow (k : ℂ),
          inv_mul_cancel_left₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 h8))]
    have h6 : (D v).2 ^ 2 * (p ((D v).1 + β s) * (p (D v).1)⁻¹) ^ 2 =
        p ((D v).1 + β s) ^ 2 := by
      rw [← mul_pow]
      exact h5
    have h7 := pow_ne_zero 2 (hp.ne_zero ((D v).1 + β s))
    have h8 := pow_ne_zero 2 (hp.ne_zero (D v).1)
    rw [mul_pow, mul_left_comm, mul_eq_left₀ h7, inv_pow, mul_inv_eq_one₀ h8] at h6
    exact h6
  · rw [h3]
    refine (h1 s v).2.2.1 ?_
    rcases le_total (3 * s) 1 with h5 | h5
    · exact .inl (by rwa [hP0 h5, hD])
    · exact .inr (hα h5)
  · rw [h3]
    refine (h1 1 v).2.2.2 (hα (by norm_num)) ?_
    have h5 : 2 < |(P 1 v).1| := by
      have h6 := (h4 hv).trans_le (le_abs_self _)
      rw [abs_mul, mul_comm] at h6
      exact lt_of_mul_lt_mul_left h6 (abs_nonneg a)
    have h6 : (4 : ℝ) < (P 1 v).1 ^ 2 := by
      rw [← sq_abs]
      nlinarith
    exact h6.trans_le (le_add_of_nonneg_right (sq_nonneg _))
  · rw [h2]
    show 0 < a * ((√(δ 1 v))⁻¹ * (P 1 v).1)
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (h1 1 v).1))
      ((by positivity : 0 ≤ 2 * |a|).trans_lt (h4 hv))

/-- The solutions of an equation depend smoothly on the parameter. -/
private theorem exists_solution {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ha : Antitone ψ)
    (h0 : ∀ t, 0 ≤ ψ t) (h1 : ∀ t, ψ t ≤ 1) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ ∀ s t, t = s + ψ t ↔ t = w s := by
  let v (t : ℝ) : ℝ := t - ψ t
  have hv : ContDiff ℝ ∞ v := contDiff_id.sub hψ
  have hd : ∀ t, 0 < deriv v t := fun t => by
    have h2 : HasDerivAt v (1 - deriv ψ t) t :=
      (hasDerivAt_id t).sub (hψ.differentiable (by simp) t).hasDerivAt
    rw [h2.deriv]
    linarith [ha.deriv_nonpos (x := t)]
  have hs : Function.Surjective v := hv.continuous.surjective
    (Filter.tendsto_atTop_mono (fun t => sub_le_sub_left (h1 t) t)
      (Filter.tendsto_atTop_add_const_right _ (-1) Filter.tendsto_id))
    (Filter.tendsto_atBot_mono (fun t => sub_le_self t (h0 t)) Filter.tendsto_id)
  let e := (strictMono_of_deriv_pos hd).orderIsoOfSurjective v hs
  refine ⟨e.symm, e.toHomeomorph.contDiff_symm_deriv (f' := deriv v) (fun t => (hd t).ne')
    (fun t => (hv.differentiable (by simp) t).hasDerivAt) hv, fun s t => ?_⟩
  rw [e.eq_symm_apply, ← sub_eq_iff_eq_add]
  rfl

/-- The zeros of `crossingHole` are two arcs. -/
private theorem exists_crossingArc : ∃ p, IsArc p ∧
    ∀ q, crossingHole q = 0 ↔ (ballPoint q).2 ^ 2 = p (ballPoint q).1 ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_solution (ψ := fun t => Real.smoothTransition (2 - t) ^ 2)
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).pow 2)
    (fun s t h => pow_le_pow_left₀ (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.monotone (by linarith)) 2) (fun t => sq_nonneg _)
    fun t => pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  let b (h : ℝ) : ℝ := Real.smoothTransition (2 - w (2 * h ^ 2))
  have hb (h c : ℝ) : c = Real.smoothTransition (2 - (2 * h ^ 2 + c ^ 2)) ↔ c = b h := by
    constructor
    · intro h1
      have h2 : 2 * h ^ 2 + c ^ 2 = w (2 * h ^ 2) := (hw' _ _).1 (by rw [← h1])
      rw [h1, h2]
    · rintro rfl
      have h1 : w (2 * h ^ 2) = 2 * h ^ 2 + b h ^ 2 := (hw' _ _).2 rfl
      rw [← h1]
  let p (h : ℝ) : ℂ := b h + h * Complex.I
  have hp (h : ℝ) : ‖p h‖ ^ 2 = b h ^ 2 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have hcut {t : ℝ} (ht : 2 ≤ t) : Real.smoothTransition (2 - t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨p, ⟨?_, fun h h1 => ?_, fun k h h1 h2 => ?_⟩, fun q => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (hw.comp (contDiff_const.mul (contDiff_id.pow 2)))))).add
        (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · have h2 := hp h
    rw [h1, norm_zero] at h2
    obtain rfl : h = 0 := by nlinarith
    have h3 : b 0 = 0 := by nlinarith
    have h4 := (hb 0 (b 0)).2 rfl
    rw [h3, Real.smoothTransition.one_of_one_le (by norm_num)] at h4
    exact zero_ne_one h4
  · rw [ballHeight, hp] at h1 h2
    have h3 : b h = 0 := ((hb h _).2 rfl).trans (hcut (by linarith))
    have h4 : b (k * h) = 0 := ((hb _ 0).1 (hcut (by rw [h3] at h2; linarith)).symm).symm
    simp only [p, h3, h4]
    push_cast
    ring
  · set z := (ballPoint q).2
    set x := (ballPoint q).1
    have h1 : ringBump q = Real.smoothTransition (2 - (x ^ 2 + ‖z‖ ^ 2)) := by
      rw [← sub_sub]
      rfl
    have h2 : crossingHole q = z ^ 2 - (ringBump q + x * Complex.I) ^ 2 := by
      show z ^ 2 + (x - ringBump q * Complex.I) ^ 2 = _
      linear_combination (x ^ 2 + (ringBump q : ℂ) ^ 2) * Complex.I_sq
    rw [h2, sub_eq_zero]
    have h3 {c : ℝ} (h : z ^ 2 = (c + x * Complex.I) ^ 2) :
        x ^ 2 + ‖z‖ ^ 2 = 2 * x ^ 2 + c ^ 2 := by
      rw [← norm_pow, h, norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
      ring
    exact ⟨fun h => by rw [h, (hb _ _).1 (h1.trans (by rw [h3 h]))],
      fun h => by rw [h1, h3 h, ← (hb x _).2 rfl, h]⟩

/-- The zeros of `smoothHole` are two arcs. -/
private theorem exists_smoothArc : ∃ p, IsArc p ∧
    ∀ q, smoothHole q = 0 ↔ (ballPoint q).2 ^ 2 = p (ballPoint q).1 ^ 2 := by
  obtain ⟨w, hw, hw'⟩ := exists_solution (ψ := fun t => Real.smoothTransition (2 - t) / 2)
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).div_const 2)
    (fun s t h => div_le_div_of_nonneg_right (Real.smoothTransition.monotone (by linarith))
      zero_le_two) (fun t => div_nonneg (Real.smoothTransition.nonneg _) zero_le_two)
    fun t => by linarith [Real.smoothTransition.le_one (2 - t)]
  let a (h : ℝ) : ℝ := h ^ 2 + Real.smoothTransition (2 - w (2 * h ^ 2)) / 2
  have ha (h c : ℝ) : c = h ^ 2 + Real.smoothTransition (2 - (h ^ 2 + c)) / 2 ↔ c = a h := by
    constructor
    · intro h1
      have h2 : h ^ 2 + c = w (2 * h ^ 2) := (hw' _ _).1 (by linarith)
      rw [h1, h2]
    · rintro rfl
      have h1 : w (2 * h ^ 2) = h ^ 2 + a h := ((hw' _ _).2 rfl).trans (by simp only [a]; ring)
      rw [← h1]
  have ha0 (h : ℝ) : 0 < a h := by
    by_contra! h1
    have h2 : h ^ 2 ≤ a h :=
      le_add_of_nonneg_right (div_nonneg (Real.smoothTransition.nonneg _) zero_le_two)
    have h3 := (ha h _).2 rfl
    rw [Real.smoothTransition.one_of_one_le (by linarith)] at h3
    linarith [sq_nonneg h]
  let p (h : ℝ) : ℂ := √(a h) * Complex.I
  have hp (h : ℝ) : p h ^ 2 = -a h := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (ha0 h).le, mul_neg_one]
  have hp' (h : ℝ) : ‖p h‖ ^ 2 = a h := by
    rw [← norm_pow, hp, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ha0 h).le]
  have hcut {t : ℝ} (ht : 2 ≤ t) : Real.smoothTransition (2 - t) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨p, ⟨?_, fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (ha0 h)).ne')
    Complex.I_ne_zero, fun k h h1 h2 => ?_⟩, fun q => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (((contDiff_id.pow 2).add
      ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (hw.comp
        (contDiff_const.mul (contDiff_id.pow 2))))).div_const 2)).sqrt fun h => (ha0 h).ne')).mul
          contDiff_const
  · rw [ballHeight, hp'] at h1 h2
    have h3 : a h = h ^ 2 := ((ha h _).2 rfl).trans (by rw [hcut (by linarith)]; ring)
    have h4 : a (k * h) = (k * h) ^ 2 :=
      ((ha _ _).1 (by rw [hcut (by rw [h3] at h2; linarith)]; ring)).symm
    rw [hp, hp, h3, h4]
    push_cast
    ring
  · set z := (ballPoint q).2
    set x := (ballPoint q).1
    have h1 : ringBump q = Real.smoothTransition (2 - (x ^ 2 + ‖z‖ ^ 2)) := by
      rw [← sub_sub]
      rfl
    have h2 : smoothHole q = z ^ 2 - -(x ^ 2 + ringBump q / 2 : ℝ) := by
      show z ^ 2 + x ^ 2 + (ringBump q : ℂ) / 2 = _
      push_cast
      ring
    have h3 {c : ℝ} (hc : 0 ≤ c) (h : z ^ 2 = -c) : ‖z‖ ^ 2 = c := by
      rw [← norm_pow, h, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc]
    rw [h2, sub_eq_zero, hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h4 : ‖z‖ ^ 2 = x ^ 2 + ringBump q / 2 := h3 (add_nonneg (sq_nonneg _)
        (div_nonneg (Real.smoothTransition.nonneg _) zero_le_two)) h
      have h5 : ‖z‖ ^ 2 = a x := (ha x _).1 (by rw [← h1, h4])
      rw [h, ← h4, h5]
    · rw [h, h1, h3 (ha0 x).le h, ← (ha x _).2 rfl]

/-! ### The pushes -/

/-- The covering of the ring is pushed to the boundary, into the part in which `h` is positive. -/
structure IsRingPush {F : RingHole} {m : ℕ} (h : ℂ × ℂ → ℝ) (H : ℝ × F.piece m → F.piece m) :
    Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ H
  apply_zero (x : F.piece m) : H (0, x) = x
  apply_smul (s : ℝ) (g : Fin 2 → ℤˣ) (x : F.piece m) : H (s, g • x) = g • H (s, x)
  lt_ringHeight (x : F.piece m) : 4 < ringHeight (F.base m (H (1, x)))
  pos (x : F.piece m) : 0 < h (F.base m (H (1, x)))

private theorem IsArc.exists_isRingPush {p : ℝ → ℂ} (hp : IsArc p) {F : RingHole} (m : ℕ)
    {D : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ} (hD : ∀ v, ballHeight (D v) = ballHeight v)
    (hF : ∀ q, F q = 0 ↔ (D (ballPoint q)).2 ^ 2 = p (D (ballPoint q)).1 ^ 2) {a : ℝ}
    (ha : a ≠ 0) : ∃ H : ℝ × F.piece m → F.piece m,
      IsRingPush (fun q => a * (D (ballPoint q)).1) H := by
  obtain ⟨f, hf, h0, h1, h2⟩ := hp.exists_ballPush hD (a := 5 / |a| * a) (by
    rw [abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ (abs_ne_zero.2 ha)]
    exact le_abs_self 5)
  obtain ⟨H, hH, hH0, hHg, hHb, -⟩ := RingHole.exists_homotopy (F := F) m
    ((contDiffOn_ringLift hf).mono (prod_mono subset_rfl fun q hq => hq.1.1))
    (fun q _ => ringLift_of_eq (h0 _)) fun s q hq => by
    refine ⟨⟨ringLift_ne_zero _ hq.1.1, ?_⟩, fun h3 => hq.2 ((hF q).2 (h1 s _ ?_))⟩
    · show ballHeight (ballPoint (ringLift (f s) q)) < 3 ^ 2
      rw [ballPoint_ringLift _ hq.1.1]
      exact ((h2 _ (hq.1.2.trans_eq (by norm_num))).1 s).trans_eq (by norm_num)
    · rw [← ballPoint_ringLift (f s) hq.1.1]
      exact (hF _).1 h3
  have h3 (x : F.piece m) := h2 (ballPoint (F.base m x)) ((F.base_mem x).1.2.trans_eq (by norm_num))
  have h4 (x : F.piece m) : ballPoint (F.base m (H (1, x))) = f 1 (ballPoint (F.base m x)) := by
    rw [hHb, ballPoint_ringLift _ (F.base_mem x).1.1]
  refine ⟨H, hH, hH0, hHg, fun x => ?_, fun x => ?_⟩
  · exact (h3 x).2.1.trans_eq (congrArg ballHeight (h4 x).symm)
  · have h5 := (h3 x).2.2
    rw [mul_assoc] at h5
    show 0 < a * (D (ballPoint (F.base m (H (1, x))))).1
    rw [h4]
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h5

/-- The coordinate along the axis and the last one are exchanged. -/
private def ballSwap : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  let T : ℝ × ℂ →L[ℝ] ℝ × ℂ := (Complex.imCLM ∘L .snd ℝ ℝ ℂ).prod
    (Complex.equivRealProdCLM.symm ∘L (Complex.reCLM ∘L .snd ℝ ℝ ℂ).prod (.fst ℝ ℝ ℂ))
  .equivOfInverse T T (fun _ => rfl) fun _ => rfl

private theorem ballHeight_ballSwap (v : ℝ × ℂ) : ballHeight (ballSwap v) = ballHeight v := by
  show v.2.im ^ 2 + ‖(⟨v.2.re, v.1⟩ : ℂ)‖ ^ 2 = v.1 ^ 2 + ‖v.2‖ ^ 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- A point of the ring over the exchanged coordinates. -/
private theorem exists_ballSwap (q : ℂ × ℂ) : ∃ q' : ℂ × ℂ, ballPoint q' = ballSwap (ballPoint q) ∧
    ringBump q' = ringBump q ∧ Real.log ‖q'.1‖ = q.2.im ∧ q'.2 = ⟨q.2.re, Real.log ‖q.1‖⟩ := by
  have h1 : Real.log ‖(Real.exp q.2.im : ℂ)‖ = q.2.im := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
  have h2 : ballPoint (Real.exp q.2.im, ⟨q.2.re, Real.log ‖q.1‖⟩) = ballSwap (ballPoint q) :=
    Prod.ext h1 rfl
  refine ⟨_, h2, ?_, h1, rfl⟩
  have h3 := (congrArg ballHeight h2).trans (ballHeight_ballSwap _)
  rw [ringBump, ringBump, sub_sub, sub_sub]
  exact congrArg (fun t => Real.smoothTransition (2 - t)) h3

private theorem crossing_eq_zero_iff (r v x b : ℝ) :
    (⟨r, v⟩ : ℂ) ^ 2 + (x - b * Complex.I) ^ 2 = 0 ↔ r = b ∧ v = x ∨ r = -b ∧ v + x = 0 := by
  have h1 : (⟨r, v⟩ : ℂ) ^ 2 + (x - b * Complex.I) ^ 2 =
      (⟨r, v⟩ - ⟨b, x⟩) * (⟨r, v⟩ - -⟨b, x⟩) := by
    apply Complex.ext <;> simp [sq] <;> ring
  rw [h1, mul_eq_zero, sub_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero]
  simp [Complex.ext_iff]

variable (m : ℕ) {a : ℝ} (ha : a ≠ 0)

include ha

/-- The ring off the crossing surfaces is pushed along the axis. -/
theorem exists_isRingPush_crossing_log :
    ∃ H : ℝ × crossingRing.piece m → crossingRing.piece m,
      IsRingPush (fun q => a * Real.log ‖q.1‖) H := by
  obtain ⟨p, hp, h⟩ := exists_crossingArc
  exact hp.exists_isRingPush m (D := .refl ℝ _) (fun _ => rfl) h ha

/-- The ring off the joined surfaces is pushed along the axis. -/
theorem exists_isRingPush_smooth :
    ∃ H : ℝ × smoothRing.piece m → smoothRing.piece m,
      IsRingPush (fun q => a * Real.log ‖q.1‖) H := by
  obtain ⟨p, hp, h⟩ := exists_smoothArc
  exact hp.exists_isRingPush m (D := .refl ℝ _) (fun _ => rfl) h ha

/-- The ring off the crossing surfaces is pushed across the axis. -/
theorem exists_isRingPush_crossing_im :
    ∃ H : ℝ × crossingRing.piece m → crossingRing.piece m, IsRingPush (fun q => a * q.2.im) H := by
  obtain ⟨p, hp, h⟩ := exists_crossingArc
  refine hp.exists_isRingPush m ballHeight_ballSwap (fun q => ?_) ha
  obtain ⟨q', h1, h2, h3, h4⟩ := exists_ballSwap q
  rw [← h1, ← h q']
  show q.2 ^ 2 + (Real.log ‖q.1‖ - ringBump q * Complex.I) ^ 2 = 0 ↔
    q'.2 ^ 2 + (Real.log ‖q'.1‖ - ringBump q' * Complex.I) ^ 2 = 0
  rw [h2, h3, h4, crossing_eq_zero_iff, crossing_eq_zero_iff, eq_comm (a := q.2.im),
    add_comm q.2.im]

/-- The ring off the folded surfaces is pushed across the axis. -/
theorem exists_isRingPush_fold :
    ∃ H : ℝ × foldRing.piece m → foldRing.piece m, IsRingPush (fun q => a * q.2.im) H := by
  obtain ⟨p, hp, h⟩ := exists_smoothArc
  refine hp.exists_isRingPush m ballHeight_ballSwap (fun q => ?_) ha
  obtain ⟨q', h1, h2, h3, h4⟩ := exists_ballSwap q
  have h5 : foldHole q = (starRingEnd ℂ) (smoothHole q') := by
    have h6 : (ringBump q : ℂ) / 2 = (ringBump q / 2 : ℝ) := by push_cast; rfl
    rw [foldHole, smoothHole, h2, h3, h4, h6, ← Complex.ofReal_pow, Complex.sq_norm,
      Complex.normSq_apply]
    generalize ringBump q / 2 = b
    apply Complex.ext <;> simp [sq] <;> ring
  rw [← h1, ← h q', ← map_eq_zero (starRingEnd ℂ) (a := smoothHole q'), ← h5]
  rfl

end FurtherProofs.PropertyP

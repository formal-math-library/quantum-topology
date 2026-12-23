/-
The lines of the page with holes leave the page transversally.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineSmooth

/-!
# The rise along the lines of the page

The function which tells when the lines of the page with holes end is increasing along the lines.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsHoleBound κ`: a number which bounds the loss near a hole.

## Main results

* `FurtherProofs.KuperbergHennings.exists_hasDerivAt_rise`: the derivative is positive.
-/

open scoped ContDiff Topology
open Filter Set Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The number `κ` is so large that, near a hole, the growth of the distance from the slit by which
the spread is corrected outweighs the decrease of the distance from the hole. -/
def IsHoleBound (κ : ℝ) : Prop :=
  ∀ ε X η : ℝ, 0 < ε → ε ≤ 1 → IsSlotPoint ε X η →
    0 ≤ -deriv holeBump (slotRoot ε X η ^ 2 + η ^ 2) *
        (2 * slotRoot ε X η * slotSpeed ε X η + 2 * η) +
      κ * slotSpeed ε X η * (1 - holeBump (slotRoot ε X η ^ 2 + η ^ 2)) ∧
    (slotRoot ε X η ^ 2 + η ^ 2 = 1 → 0 < 2 * slotRoot ε X η * slotSpeed ε X η + 2 * η)

/-- The growth of the function of the disc along a line which moves away from a slit slowly. -/
theorem disc_growth_pos {ε x y s v : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 400) (hx : |x - 4 / 5| ≤ 1 / 20)
    (hy : y ≤ 1 / 200) (hA : 0 ≤ 1 - x ^ 2 - y ^ 2) (hs : |s| ≤ 1) (hv : 0 ≤ v)
    (hv' : y / ε ≤ -3 → v ≤ ε) :
    0 < -(2 * x * (s * v)) - 2 * y + 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) +
      (1 - x ^ 2 - y ^ 2) * (v / ε) := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  have h₁ : x * (s * v) ≤ 17 / 20 * v := by
    have h₂ : s * v ≤ v := by
      have := mul_le_mul_of_nonneg_right (abs_le.1 hs).2 hv
      linarith
    nlinarith
  have h₂ : 0 ≤ 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) := div_nonneg (by linarith) (by linarith)
  have h₃ : 0 ≤ (1 - x ^ 2 - y ^ 2) * (v / ε) := mul_nonneg hA (div_nonneg hv hε.le)
  rcases lt_or_ge y (-(1 / 2)) with h | h
  · have h₄ := hv' (by rw [div_le_iff₀ hε]; linarith)
    linarith
  · have hA' : 27 / 1000 ≤ 1 - x ^ 2 - y ^ 2 := by nlinarith
    have h₄ : 400 * v ≤ v / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    have h₅ : 27 / 1000 * (400 * v) ≤ (1 - x ^ 2 - y ^ 2) * (v / ε) :=
      mul_le_mul hA' h₄ (by positivity) hA
    have h₆ : 0 < -(2 * y) + 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) := by
      rcases le_or_gt y 0 with h₇ | h₇
      · have : 0 < 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) := div_pos (by linarith) (by linarith)
        linarith
      · have h₈ : 1 / 2 ≤ 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        linarith
    linarith

theorem differentiable_holeBump : Differentiable ℝ holeBump :=
  ((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
    7 - 4 * t)).differentiable (by simp) |>.mul (by fun_prop)

theorem deriv_holeBump_one : deriv holeBump 1 = -1 := by
  have h : holeBump =ᶠ[𝓝 1] fun t => 2 - t := by
    filter_upwards [Iio_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num)] with t ht
    exact holeBump_of_le (le_of_lt ht)
  rw [h.deriv_eq, ((hasDerivAt_id' (1 : ℝ)).const_sub 2).deriv]

/-- **The rise increases beside a hole.** -/
theorem exists_hasDerivAt_near {κ ε X s c y : ℝ} (hκ : IsHoleBound κ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 400) (h : IsSlotPoint ε X (y / ε)) (hs : |s| ≤ 1)
    (hx : |c + ε * (s * slotRoot ε X (y / ε)) - 4 / 5| ≤ 1 / 20) (hy : y ≤ 1 / 200)
    (hA : 0 ≤ 1 - (c + ε * (s * slotRoot ε X (y / ε))) ^ 2 - y ^ 2) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => (1 - (c + ε * (s * slotRoot ε X (t / ε))) ^ 2 - t ^ 2) *
      (1 - holeBump (slotRoot ε X (t / ε) ^ 2 + (t / ε) ^ 2)) *
        Real.exp (-((κ + 1) * (|X| - slotRoot ε X (t / ε)))) / (1 - t) ^ 2) d y := by
  obtain ⟨h₁, h₂⟩ := hκ ε X (y / ε) hε (by linarith) h
  have hv : 0 ≤ slotSpeed ε X (y / ε) := slotSpeed_nonneg hε
  have hd := disc_growth_pos hε hε' hx hy hA hs hv (slotSpeed_le hε)
  have hU : HasDerivAt (fun t => slotRoot ε X (t / ε)) (slotSpeed ε X (y / ε) * (1 / ε)) y :=
    HasDerivAt.comp (h := fun t => t / ε) (h₂ := fun η => slotRoot ε X η) y (h.hasDerivAt hε)
      ((hasDerivAt_id' y).div_const ε)
  have hη : HasDerivAt (fun t : ℝ => t / ε) (1 / ε) y := (hasDerivAt_id' y).div_const ε
  have hone := h.one_le
  set v := slotSpeed ε X (y / ε) with hv_def
  set U := slotRoot ε X (y / ε) with hU_def
  set x := c + ε * (s * U) with hx_def
  set r := U ^ 2 + (y / ε) ^ 2 with hr_def
  have hx' : HasDerivAt (fun t => c + ε * (s * slotRoot ε X (t / ε))) (s * v) y :=
    (((hU.const_mul s).const_mul ε).const_add c).congr_deriv (by field_simp)
  have hA' := (((hx'.fun_pow 2).const_sub 1).fun_sub (hasDerivAt_pow 2 y))
  have hr := (hU.fun_pow 2).fun_add (hη.fun_pow 2)
  have hB' := ((differentiable_holeBump r).hasDerivAt.comp y hr).const_sub 1
  have hC' := (((hU.const_sub |X|).const_mul (κ + 1)).fun_neg).exp
  have hD' := ((hasDerivAt_id' y).const_sub 1).fun_pow 2
  have hy1 : 1 - y ≠ 0 := by linarith
  have hF := ((hA'.fun_mul hB').fun_mul hC').fun_div hD' (pow_ne_zero 2 hy1)
  have hB : 0 ≤ 1 - holeBump r := sub_nonneg.2 (holeBump_le_one_iff.2 hone)
  refine ⟨Real.exp (-((κ + 1) * (|X| - U))) / (1 - y) ^ 2 * ((1 - holeBump r) *
    (-(2 * x * (s * v)) - 2 * y + 2 * (1 - x ^ 2 - y ^ 2) / (1 - y) +
      (1 - x ^ 2 - y ^ 2) * (v / ε)) + (1 - x ^ 2 - y ^ 2) / ε * (-deriv holeBump r *
        (2 * U * v + 2 * (y / ε)) + κ * v * (1 - holeBump r))), ?_, hF.congr_deriv ?_⟩
  · refine mul_pos (div_pos (Real.exp_pos _) (by positivity)) ?_
    rcases hB.eq_or_lt with hB₀ | hB₀
    · have hr₁ : r = 1 := by
        refine le_antisymm (not_lt.1 fun h => ?_) hone
        linarith [holeBump_lt_one_iff.2 h]
      have h₃ : y ^ 2 ≤ ε ^ 2 := by
        rw [← div_le_one (by positivity), ← div_pow]
        nlinarith [sq_nonneg U]
      obtain ⟨h₄, h₅⟩ := abs_le.1 hx
      have h₆ : 0 < 1 - x ^ 2 - y ^ 2 := by nlinarith
      have h₇ := h₂ hr₁
      rw [← hB₀, hr₁, deriv_holeBump_one]
      have : 0 < (1 - x ^ 2 - y ^ 2) / ε * (2 * U * v + 2 * (y / ε)) := by positivity
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hB₀ hd) (mul_nonneg (div_nonneg hA hε.le) h₁)
  · simp only [Function.comp_apply, ← hU_def, ← hx_def, ← hr_def, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    field_simp
    ring

/-- The domain lies in the unit disc. -/
theorem sq_add_sq_le_one {x y : ℝ} (h : discFun n ⟨x, y⟩ ≤ 0) : x ^ 2 + y ^ 2 ≤ 1 := by
  have h₁ := pow_le_one₀ (n := 2) (norm_nonneg _) (discFun_nonpos_iff.1 h).1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at h₁
  linarith

/-- Near a hole one is near the middle of the cluster. -/
theorem abs_sub_le_of_slotPos {k : Fin n} {x : ℝ} (h : |slotPos n k x| ≤ 10) :
    |x - 4 / 5| ≤ 1 / 20 := by
  have h₁ := abs_le.1 (abs_holeCentre_sub_le k)
  have h₂ := abs_le.1 h
  have h₃ := eq_add_slotPos k x
  have h₄ := holeRadius_le n
  have h₅ := holeRadius_pos n
  rw [abs_le]
  constructor <;> nlinarith

/-- Beside a hole only this hole counts. -/
theorem sum_holeBump_of_slotPos {k : Fin n} {x y : ℝ} (h : |slotPos n k x| ≤ 10) :
    ∑ j : Fin n, holeBump (400 * ‖expand n ⟨x, y⟩ - j.val‖ ^ 2) =
      holeBump (slotPos n k x ^ 2 + (y / holeRadius n) ^ 2) := by
  simp only [norm_expand_sub_eq]
  exact sum_slot_of_near (φ := fun X => holeBump (X ^ 2 + (y / holeRadius n) ^ 2))
    (fun X hX => holeBump_of_ge (by nlinarith [sq_abs X, sq_nonneg (y / holeRadius n)])) h

/-- **The rise increases along the lines.** -/
theorem exists_hasDerivAt_rise {κ : ℝ} (hκ : IsHoleBound κ) {l y : ℝ} (h : y < 1)
    (hg : 0 ≤ lineGap n (l, y)) (hf : discFun n ⟨linePos n (l, y), y⟩ ≤ 0)
    (hb : (!₂[linePos n (l, y), y] : Plane) ∉ slitBase n) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => -discFun n ⟨linePos n (l, t), t⟩ /
      lineSpread (κ + 1) n (l, t) ^ 2) d y := by
  have hlt : ∀ᶠ t in 𝓝 y, t < 1 := Iio_mem_nhds h
  have hdisc := sq_add_sq_le_one hf
  rcases near_or_isStraight n (l, y) with ⟨k, hk, hy⟩ | h'
  · have hε := holeRadius_pos n
    have hp := isSlotPoint_of_near (q := (l, y)) (k := k) (by linarith) hg hf hb
    have hk₁ : |slotPos n k (rayPos (l, y))| ≤ 10 := by linarith
    have hpos := linePos_of_near hk₁
    have hsp := slotPos_linePos_of_near hk₁
    set X := slotPos n k (rayPos (l, y)) with hX
    have hb₁ : ∀ t, |slotBend (holeRadius n) X t| ≤ |slotRoot (holeRadius n) X t| := fun t =>
      sq_le_sq.1 (slotBend_sq_le _ _ _)
    have hr₁ : |slotRoot (holeRadius n) X (y / holeRadius n)| < 10 := by
      rw [abs_of_nonneg (hp.slotRoot_nonneg hε)]
      linarith [slotRoot_le (X := X) (η := y / holeRadius n) hε]
    have hd : ContinuousAt (fun t : ℝ => t / holeRadius n) y := by fun_prop
    have hx : |linePos n (l, y) - 4 / 5| ≤ 1 / 20 := abs_sub_le_of_slotPos (k := k)
      (by rw [hsp]; exact (hb₁ _).trans hr₁.le)
    have hA : 0 ≤ 1 - linePos n (l, y) ^ 2 - y ^ 2 := by linarith
    rw [hpos] at hx hA
    obtain ⟨d, hd₀, hd₁⟩ := exists_hasDerivAt_near (c := holeCentre n k) (s := SignType.sign X) hκ hε
      (holeRadius_le n) hp (by rcases lt_trichotomy X 0 with h | h | h <;> simp [h]) hx hy hA
    refine ⟨d, hd₀, hd₁.congr_of_eventuallyEq ?_⟩
    have hroot : ∀ᶠ t in 𝓝 y, |slotRoot (holeRadius n) X (t / holeRadius n)| < 10 :=
      (ContinuousAt.comp (g := fun η => |slotRoot (holeRadius n) X η|)
        (f := fun t => t / holeRadius n) (hp.hasDerivAt hε).continuousAt.abs
        hd).eventually_lt_const hr₁
    have hsq : ∀ᶠ t in 𝓝 y, slotBend (holeRadius n) X (t / holeRadius n) ^ 2 =
        slotRoot (holeRadius n) X (t / holeRadius n) ^ 2 := by
      rcases hp.cases hε with h₁ | h₁
      · filter_upwards [hd.eventually_const_lt h₁] with t ht using slotBend_sq (Or.inr ht.le)
      · exact .of_forall fun t => slotBend_sq (Or.inl h₁.1)
    filter_upwards [hlt, hroot, hsq, Iio_mem_nhds (show y < 1 / 100 by linarith)]
      with t ht₁ ht₂ ht₃ ht₄
    have hray : rayPos (l, t) = rayPos (l, y) := rayPos_eq_of_near (by linarith) (le_of_lt ht₄)
      (abs_sub_le_of_slotPos hk₁)
    have hk₂ : |slotPos n k (rayPos (l, t))| ≤ 10 := by rwa [hray]
    have h₁ := slotPos_linePos_of_near hk₂
    rw [hray] at h₁
    rw [rise_eq (κ + 1) (q := (l, t)) ht₁, sum_holeBump_of_slotPos (k := k)
      (by rw [h₁]; exact (hb₁ _).trans ht₂.le), h₁, ht₃, lineDrop_of_near hk₂,
      linePos_of_near hk₂, hray]
    rfl
  · rw [h'.linePos_eq] at hdisc
    obtain ⟨d, hd₀, hd₁⟩ := exists_hasDerivAt_rayPos_height h hdisc
    refine ⟨d, hd₀, hd₁.congr_of_eventuallyEq ?_⟩
    have hc : ContinuousAt (fun t : ℝ => (l, t)) y := by fun_prop
    filter_upwards [hlt, hc.eventually h'.eventually] with t ht₁ ht₂
    rw [rise_eq (κ + 1) (q := (l, t)) ht₁, ht₂.sum_holeBump_eq_zero, ht₂.lineDrop_eq,
      ht₂.linePos_eq]
    simp

end FurtherProofs.KuperbergHennings

end

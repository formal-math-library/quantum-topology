/-
A birth and a saddle which cancel each other.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowthLaws

/-!
# Links over profiles

In a chart a link lies over the curve `im² = q(re)` in a plane.  If the profile `q` grows, first a
circle may be born and then a saddle may join it to the curve.  These two cancel each other.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.exists_eq_smul_of_profile`: **a birth and a saddle cancel
  each other**, and so do a saddle and a death.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Functions

variable {p q q' : ℝ → ℝ} {c r : ℝ}

/-- A function whose zeros are the points of the curve `im² = q(re)`.  Far away it is that of the
profile `p`. -/
private def profileFunction (p : ℝ → ℝ) (c : ℝ) (q : ℝ → ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (c + 1 - z.im ^ 2) * (q z.re - p z.re) + p z.re - z.im ^ 2

/-- The function of a profile is smooth. -/
private theorem contDiff_profileFunction (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (profileFunction p c q) := by
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold profileFunction
  fun_prop

/-- A larger profile has a larger function. -/
private theorem profileFunction_mono (hq : q ≤ q') :
    profileFunction p c q ≤ profileFunction p c q' := fun z => by
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right (hq z.re) (p z.re))
    (Real.smoothTransition.nonneg (c + 1 - z.im ^ 2))
  unfold profileFunction
  linarith

/-- Far away the function only depends on the profile `p`. -/
private theorem profileFunction_eventuallyEq (hq : ∀ x, r ≤ |x| → q x = p x) :
    profileFunction p c q =ᶠ[cocompact ℂ] fun z => p z.re - z.im ^ 2 := by
  rw [← Metric.cobounded_eq_cocompact]
  filter_upwards [Bornology.isBounded_def.1 ((Metric.isBounded_Icc (-r) r).reProdIm
    (Metric.isBounded_Icc (-(c + 2)) (c + 2)))] with z hz
  unfold profileFunction
  by_cases h1 : r ≤ |z.re|
  · rw [hq _ h1, sub_self, mul_zero, zero_add]
  · have h2 : c + 1 - z.im ^ 2 ≤ 0 := by
      by_contra! h2
      refine hz ⟨abs_le.1 (not_le.1 h1).le, abs_le.1 ?_⟩
      nlinarith [sq_abs z.im, sq_nonneg (|z.im| - 1), abs_nonneg z.im]
    rw [Real.smoothTransition.zero_of_nonpos h2, zero_mul, zero_add]

/-- The zeros of the function are the points of the curve over the profile. -/
private theorem profileFunction_eq_zero_iff (hp : ∀ x, |x| ≤ r → p x ≤ c) (hq : q ≤ p)
    (hr : ∀ x, r ≤ |x| → q x = p x) {z : ℂ} :
    profileFunction p c q z = 0 ↔ z.im ^ 2 = q z.re := by
  unfold profileFunction
  rcases le_total r |z.re| with h1 | h1
  · rw [hr _ h1, sub_self, mul_zero, zero_add, sub_eq_zero, eq_comm]
  rcases le_or_gt (z.im ^ 2) c with h2 | h2
  · rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, sub_add_cancel, sub_eq_zero,
      eq_comm]
  · have h3 := hp _ h1
    have h4 : q z.re ≤ p z.re := hq z.re
    have h5 := mul_nonneg (Real.smoothTransition.nonneg (c + 1 - z.im ^ 2)) (sub_nonneg.2 h4)
    constructor <;> intro h6 <;> linarith

/-- If the zeros of a profile are simple, those of its function are simple, too. -/
private theorem fderiv_profileFunction_ne_zero (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpc : ∀ x, |x| ≤ r → p x ≤ c) (hqp : q ≤ p) (hr : ∀ x, r ≤ |x| → q x = p x)
    (hd : ∀ x, q x = 0 → deriv q x ≠ 0) {z : ℂ} (hz : profileFunction p c q z = 0) :
    fderiv ℝ (profileFunction p c q) z ≠ 0 := by
  have h0 := (profileFunction_eq_zero_iff hpc hqp hr).1 hz
  have hS := (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have hpd := (hp.differentiable (by simp) z.re).hasDerivAt
  have hqd := (hq.differentiable (by simp) z.re).hasDerivAt
  have hre : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h1 : HasFDerivAt (profileFunction p c q) _ z :=
    ((((hS _).hasDerivAt.comp_hasFDerivAt z ((him.pow 2).const_sub (c + 1))).mul
      ((hqd.comp_hasFDerivAt z hre).sub (hpd.comp_hasFDerivAt z hre))).add
        (hpd.comp_hasFDerivAt z hre)).sub (him.pow 2)
  have h2 : deriv Real.smoothTransition (c + 1 - z.im ^ 2) * (q z.re - p z.re) = 0 ∧
      Real.smoothTransition (c + 1 - z.im ^ 2) * (deriv q z.re - deriv p z.re) + deriv p z.re =
        deriv q z.re := by
    rcases le_total r |z.re| with h2 | h2
    · have h3 : IsLocalMax (fun x => q x - p x) z.re := .of_forall fun x => by
        simpa [hr _ h2] using hqp x
      have h4 := (hqd.sub hpd).deriv.symm.trans h3.deriv_eq_zero
      rw [hr _ h2, h4]
      constructor <;> linarith
    · have h3 : 1 ≤ c + 1 - z.im ^ 2 := by linarith [hpc _ h2, show q z.re ≤ p z.re from hqp z.re]
      have h4 := Real.smoothTransition.one_of_one_le h3
      have h5 : IsLocalMax Real.smoothTransition (c + 1 - z.im ^ 2) := .of_forall fun x =>
        (Real.smoothTransition.le_one x).trans_eq h4.symm
      rw [h5.deriv_eq_zero, h4]
      constructor <;> ring
  intro h3
  have h4 := h1.fderiv.symm.trans h3
  have h5 : -((q z.re - p z.re) * (deriv Real.smoothTransition (c + 1 - z.im ^ 2) *
      (2 * z.im))) - 2 * z.im = 0 := by simpa using DFunLike.congr_fun h4 Complex.I
  have h6 : Real.smoothTransition (c + 1 - z.im ^ 2) * (deriv q z.re - deriv p z.re) +
      deriv p z.re = 0 := by simpa using DFunLike.congr_fun h4 1
  have h7 : z.im = 0 := by linear_combination (-1 / 2) * h5 - z.im * h2.1
  exact hd z.re (by rw [← h0, h7, sq, mul_zero]) (h2.2.symm.trans h6)

/-- A profile with one zero, which is simple. -/
private theorem profile_sign {a : ℝ} (hq : ContDiff ℝ ∞ q) (hd : ∀ x, q x = 0 → deriv q x ≠ 0)
    (ha : ∀ x, 0 < q x ↔ a < x) : q a = 0 ∧ 0 < deriv q a ∧ ∀ x < a, q x < 0 := by
  have h1 : q a = 0 := by
    refine le_antisymm (not_lt.1 fun h => lt_irrefl a ((ha a).1 h)) ?_
    exact ge_of_tendsto (hq.continuous.continuousWithinAt (s := Ioi a) (x := a))
      (eventually_mem_nhdsWithin.mono fun x hx => ((ha x).2 hx).le)
  have h2 : 0 ≤ deriv q a := by
    have h3 := (hq.differentiable (by simp) a).hasDerivAt
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h3) (eventually_mem_nhdsWithin.mono
      fun x hx => ?_)
    rw [slope_def_field, h1, sub_zero]
    rcases lt_or_gt_of_ne (show x ≠ a from hx) with h4 | h4
    · exact div_nonneg_of_nonpos (not_lt.1 fun h => h4.not_gt ((ha x).1 h)) (sub_nonpos.2 h4.le)
    · exact div_nonneg ((ha x).2 h4).le (sub_nonneg.2 h4.le)
  refine ⟨h1, h2.lt_of_ne' (hd a h1), fun x hx => ?_⟩
  refine (not_lt.1 fun h => hx.not_gt ((ha x).1 h)).lt_of_ne fun h3 => hd x h3 ?_
  have h4 : IsLocalMax q x := (eventually_lt_nhds hx).mono fun y hy => by
    rw [h3]
    exact not_lt.1 fun h => hy.not_gt ((ha y).1 h)
  exact h4.deriv_eq_zero

/-- A profile may be changed where it is negative, so that the segment to a larger profile consists
of profiles with simple zeros. -/
private theorem exists_profile {a b : ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hqp : q ≤ p) (hdp : ∀ x, p x = 0 → deriv p x ≠ 0) (hdq : ∀ x, q x = 0 → deriv q x ≠ 0)
    (ha : ∀ x, 0 < p x ↔ a < x) (hb : ∀ x, 0 < q x ↔ b < x) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h ≤ q ∧ (∀ x, q x = h x ∨ q x < 0) ∧
      (∀ x, x ∉ Icc (a - 1) b → h x = q x) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
        (1 - s) * h x + s * p x = 0 → (1 - s) * deriv h x + s * deriv p x ≠ 0 := by
  obtain ⟨hpa, hpa', hpn⟩ := profile_sign hp hdp ha
  obtain ⟨hqb, hqb', hqn⟩ := profile_sign hq hdq hb
  have hab : a ≤ b := not_lt.1 fun h => lt_irrefl a ((ha a).1 (((hb a).2 h).trans_le (hqp a)))
  let k (x : ℝ) : ℝ := expNegInvGlue (b - x) * Real.smoothTransition (x - a + 1)
  have hk : ContDiff ℝ ∞ k := by
    have h1 := Real.smoothTransition.contDiff (n := ⊤)
    have h2 := expNegInvGlue.contDiff (n := ⊤)
    fun_prop
  have hk0 (x : ℝ) : 0 ≤ k x :=
    mul_nonneg (expNegInvGlue.nonneg _) (Real.smoothTransition.nonneg _)
  have hkb {x : ℝ} (hx : b ≤ x) : k x = 0 :=
    mul_eq_zero_of_left (expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx)) _
  have hk' {x : ℝ} (hx : x ∈ Ioo a b) : deriv k x < 0 := by
    have h1 : HasDerivAt expNegInvGlue ((b - x)⁻¹ ^ 2 * expNegInvGlue (b - x)) (b - x) := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (b - x)
    have h2 : k =ᶠ[𝓝 x] fun y => expNegInvGlue (b - y) := by
      filter_upwards [eventually_gt_nhds hx.1] with y hy
      simp only [k, Real.smoothTransition.one_of_one_le (show 1 ≤ y - a + 1 by linarith), mul_one]
    rw [h2.deriv_eq, h1.comp_const_sub.deriv, neg_lt_zero]
    have h3 := sub_pos.2 hx.2
    have h4 := expNegInvGlue.pos_of_pos h3
    positivity
  have hM : ∃ M : ℕ, ∀ x ∈ Ioo a b,
      0 < deriv q x * p x - q x * deriv p x + M * |deriv k x * q x * p x| := by
    rcases hab.eq_or_lt with rfl | hab'
    · exact ⟨0, fun x hx => (lt_irrefl a (hx.1.trans hx.2)).elim⟩
    have h1 := hp.continuous
    have h2 := hq.continuous
    have h3 := hp.continuous_deriv (by simp)
    have h4 := hq.continuous_deriv (by simp)
    have h5 := hk.continuous_deriv (by simp)
    let V (M : ℕ) : Set ℝ :=
      {x | 0 < deriv q x * p x - q x * deriv p x + M * |deriv k x * q x * p x|}
    have h6 : Icc a b ⊆ ⋃ M, V M := fun x hx => by
      rw [mem_iUnion]
      rcases hx.1.eq_or_lt with rfl | hx1
      · exact ⟨0, by simpa [V, hpa] using mul_neg_of_neg_of_pos (hqn _ hab') hpa'⟩
      rcases hx.2.eq_or_lt with rfl | hx2
      · exact ⟨0, by simpa [V, hqb] using mul_pos hqb' ((ha _).2 hab')⟩
      have h7 : 0 < |deriv k x * q x * p x| := abs_pos.2 (mul_ne_zero (mul_ne_zero
        (hk' ⟨hx1, hx2⟩).ne (hqn x hx2).ne) ((ha x).2 hx1).ne')
      obtain ⟨M, hM⟩ := exists_nat_gt (-(deriv q x * p x - q x * deriv p x) /
        |deriv k x * q x * p x|)
      exact ⟨M, neg_lt_iff_pos_add'.1 ((div_lt_iff₀ h7).1 hM)⟩
    have h7 : Monotone V := fun M N hMN x hx => by
      have h8 : (M : ℝ) ≤ N := Nat.cast_le.2 hMN
      exact (show 0 < deriv q x * p x - q x * deriv p x + M * |deriv k x * q x * p x| from
        hx).trans_le (by gcongr)
    obtain ⟨M, hM⟩ := isCompact_Icc.elim_directed_cover V
      (fun M => isOpen_lt continuous_const (by fun_prop)) h6 h7.directed_le
    exact ⟨M, fun x hx => hM (Ioo_subset_Icc_self hx)⟩
  obtain ⟨M, hM⟩ := hM
  have hd (x : ℝ) : deriv (fun x => Real.exp (M * k x) * q x) x =
      Real.exp (M * k x) * (M * deriv k x * q x + deriv q x) := by
    have h1 := (hk.differentiable (by simp) x).hasDerivAt
    have h2 := (hq.differentiable (by simp) x).hasDerivAt
    exact ((h1.const_mul (M : ℝ)).exp.mul h2).deriv.trans (by ring)
  have hE (x : ℝ) := Real.exp_pos (M * k x)
  refine ⟨fun x => Real.exp (M * k x) * q x, by fun_prop, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun s hs x hx => ?_⟩
  · rcases lt_or_ge x b with h1 | h1
    · exact mul_le_of_one_le_left (hqn x h1).le (Real.one_le_exp (mul_nonneg M.cast_nonneg (hk0 x)))
    · simp [hkb h1]
  · exact (lt_or_ge x b).symm.imp (fun h1 => by simp [hkb h1]) (hqn x)
  · have h1 : k x = 0 := by
      by_contra h1
      refine hx ⟨?_, not_lt.1 fun h2 => h1 (hkb h2.le)⟩
      by_contra! h2
      exact h1 (mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith)))
    simp [h1]
  · rw [hd]
    dsimp only at hx
    have hs0 := hs.1
    have hs1 := sub_nonneg.2 hs.2
    have hEx := hE x
    generalize Real.exp (M * k x) = E at hx hEx ⊢
    intro h0
    rcases lt_trichotomy x b with h1 | rfl | h1
    · have h2 : E * q x < 0 := mul_neg_of_pos_of_neg hEx (hqn x h1)
      rcases lt_trichotomy x a with h3 | rfl | h3
      · exact (convex_Iio (0 : ℝ) h2 (hpn x h3) hs1 hs0 (sub_add_cancel 1 s)).ne hx
      · rw [hpa, mul_zero, add_zero] at hx
        have h4 := (mul_eq_zero.1 hx).resolve_right h2.ne
        rw [h4, zero_mul, zero_add, ← sub_eq_zero.1 h4, one_mul] at h0
        exact hpa'.ne' h0
      · have h4 := hM x ⟨h3, h1⟩
        have h5 := (ha x).2 h3
        rw [abs_of_pos (mul_pos (mul_pos_of_neg_of_neg (hk' ⟨h3, h1⟩) (hqn x h1)) h5)] at h4
        have h6 : (1 - s) * (E * (deriv q x * p x - q x * deriv p x +
            M * (deriv k x * q x * p x))) = 0 := by linear_combination p x * h0 - deriv p x * hx
        have h7 := (mul_eq_zero.1 h6).resolve_right (mul_pos hEx h4).ne'
        rw [h7, zero_mul, zero_add, ← sub_eq_zero.1 h7, one_mul] at hx
        exact h5.ne' hx
    · rw [hqb, mul_zero, mul_zero, zero_add] at hx
      rw [hqb, mul_zero, zero_add] at h0
      rcases mul_eq_zero.1 hx with h1 | h1
      · rw [h1, zero_mul, add_zero, sub_zero, one_mul] at h0
        exact (mul_pos hEx hqb').ne' h0
      · obtain rfl := hab.antisymm (not_lt.1 fun h2 => ((ha _).2 h2).ne' h1)
        exact (convex_Ioi (0 : ℝ) (mul_pos hEx hqb') hpa' hs1 hs0 (sub_add_cancel 1 s)).ne' h0
    · exact (convex_Ioi (0 : ℝ) (mul_pos hEx ((hb x).2 h1)) ((ha x).2 (hab.trans_lt h1)) hs1 hs0
        (sub_add_cancel 1 s)).ne' hx

/-- The segment between two profiles. -/
private theorem add_fderiv_profileFunction_ne_zero (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpc : ∀ x, |x| ≤ r → p x ≤ c) (hqp : q ≤ p) (hr : ∀ x, r ≤ |x| → q x = p x)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) * q x + s * p x = 0 →
      (1 - s) * deriv q x + s * deriv p x ≠ 0) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : (1 - s) * profileFunction p c q z + s * profileFunction p c p z = 0) :
    (1 - s) • fderiv ℝ (profileFunction p c q) z + s • fderiv ℝ (profileFunction p c p) z ≠ 0 := by
  have h1 : profileFunction p c (fun x => (1 - s) * q x + s * p x) = fun z =>
      (1 - s) * profileFunction p c q z + s * profileFunction p c p z := by
    funext z
    simp only [profileFunction]
    ring
  have h2 := ((contDiff_profileFunction hp hq (c := c)).differentiable (by simp) z).hasFDerivAt
  have h3 := ((contDiff_profileFunction hp hp (c := c)).differentiable (by simp) z).hasFDerivAt
  have h4 := ((h2.const_mul (1 - s)).add (h3.const_mul s)).fderiv
  rw [← h4]
  have h5 : fderiv ℝ (profileFunction p c fun x => (1 - s) * q x + s * p x) z ≠ 0 := by
    refine fderiv_profileFunction_ne_zero hp (by fun_prop) hpc (fun x => ?_) (fun x hx => ?_)
      (fun x hx => ?_) ((congrFun h1 z).trans hz)
    · have h6 := mul_le_mul_of_nonneg_left (hqp x) (sub_nonneg.2 hs'.2)
      dsimp only
      linarith
    · rw [hr x hx]
      ring
    · have h6 := (((hq.differentiable (by simp) x).hasDerivAt.const_mul (1 - s)).add
        ((hp.differentiable (by simp) x).hasDerivAt.const_mul s)).deriv
      exact h6 ▸ hs s hs' x hx
  rwa [h1] at h5

end Functions

variable {Y : Type*} {κ : ℂ × ℝ → Y}

/-- In the chart `κ` the link `L` is the curve over the profile `q`, which has simple zeros, is at
most `p`, and is `p` far away. -/
private structure IsProfile (κ : ℂ × ℝ → Y) (p : ℝ → ℝ) (r : ℝ) (q : ℝ → ℝ) (L : Set Y) :
    Prop where
  contDiff : ContDiff ℝ ∞ q
  le : q ≤ p
  eq (x : ℝ) : r ≤ |x| → q x = p x
  deriv_ne_zero (x : ℝ) : q x = 0 → deriv q x ≠ 0
  mem_iff (y : ℂ × ℝ) : κ y ∈ L ↔ y.1.im ^ 2 = q y.1.re ∧ y.2 = 0

/-- The change from one profile to another. -/
private theorem IsProfile.isChange {p q q' : ℝ → ℝ} {r c : ℝ} {L L' : Set Y}
    (h : IsProfile κ p r q L) (h' : IsProfile κ p r q' L') (hp : ContDiff ℝ ∞ p)
    (hpc : ∀ x, |x| ≤ r → p x ≤ c) (hL : ∀ y ∉ range κ, y ∈ L ↔ y ∈ L') :
    IsChange κ (profileFunction p c q) (profileFunction p c q') L L' where
  contDiff := contDiff_profileFunction hp h.contDiff
  contDiff' := contDiff_profileFunction hp h'.contDiff
  fderiv_ne_zero := fderiv_profileFunction_ne_zero hp h.contDiff hpc h.le h.eq h.deriv_ne_zero
  fderiv_ne_zero' :=
    fderiv_profileFunction_ne_zero hp h'.contDiff hpc h'.le h'.eq h'.deriv_ne_zero
  eventuallyEq :=
    (profileFunction_eventuallyEq h'.eq).trans (profileFunction_eventuallyEq h.eq).symm
  mem_iff y := by rw [h.mem_iff, profileFunction_eq_zero_iff hpc h.le h.eq]
  mem_iff' y := by rw [h'.mem_iff, profileFunction_eq_zero_iff hpc h'.le h'.eq]
  mem_iff_mem := hL _

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ : Set Y} {T : LinkGroups U L₀}

/-- **A birth and a saddle which cancel each other.**  In the chart the links are the curves over
the profiles `q₁`, `q₂` and `q₃`, of which `q₁` and `q₃` have one zero. -/
theorem LinkGroups.exists_eq_smul_of_profile (hκ : IsChartOff U κ) {q₁ q₂ q₃ : ℝ → ℝ}
    (h₁ : ContDiff ℝ ∞ q₁) (h₂ : ContDiff ℝ ∞ q₂) (h₃ : ContDiff ℝ ∞ q₃) (h₁₂ : q₁ ≤ q₂)
    (h₂₃ : q₂ ≤ q₃) {r : ℝ} (hr : ∀ x, r ≤ |x| → q₁ x = q₂ x ∧ q₂ x = q₃ x)
    (hd₁ : ∀ x, q₁ x = 0 → deriv q₁ x ≠ 0) (hd₂ : ∀ x, q₂ x = 0 → deriv q₂ x ≠ 0)
    (hd₃ : ∀ x, q₃ x = 0 → deriv q₃ x ≠ 0) {a₁ a₃ : ℝ} (ha₁ : ∀ x, 0 < q₁ x ↔ a₁ < x)
    (ha₃ : ∀ x, 0 < q₃ x ↔ a₃ < x) {L₁ L₂ L₃ : Set Y}
    (hL₁ : ∀ p : ℂ × ℝ, κ p ∈ L₁ ↔ p.1.im ^ 2 = q₁ p.1.re ∧ p.2 = 0)
    (hL₂ : ∀ p : ℂ × ℝ, κ p ∈ L₂ ↔ p.1.im ^ 2 = q₂ p.1.re ∧ p.2 = 0)
    (hL₃ : ∀ p : ℂ × ℝ, κ p ∈ L₃ ↔ p.1.im ^ 2 = q₃ p.1.re ∧ p.2 = 0)
    (hL : ∀ y ∉ range κ, (y ∈ L₁ ↔ y ∈ L₂) ∧ (y ∈ L₂ ↔ y ∈ L₃)) {b : T.Group L₁ →+ T.Group L₂}
    {m : T.Group L₂ →+ T.Group L₃} {m' : T.Group L₃ →+ T.Group L₂} {d : T.Group L₂ →+ T.Group L₁}
    (hb : T.IsGrowth κ L₁ L₂ b) (hm : T.IsGrowth κ L₂ L₃ m) (hm' : T.IsGrowth κ L₃ L₂ m')
    (hd : T.IsGrowth κ L₂ L₁ d) :
    (∃ s : ℤˣ, ∀ x, d (m' (m (b x))) = s • x) ∧ ∃ s : ℤˣ, ∀ x, m (b (d (m' x))) = s • x := by
  obtain ⟨h, hh, hh₁, hh₀, hh', hs⟩ := exists_profile h₃ h₁ (h₁₂.trans h₂₃) hd₃ hd₁ ha₃ ha₁
  let R := max r (|a₁| + |a₃| + 2)
  have hR (x : ℝ) (hx : R ≤ |x|) : q₁ x = q₂ x ∧ q₂ x = q₃ x := hr x ((le_max_left _ _).trans hx)
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image h₃.continuous.continuousOn
  have hc' (x : ℝ) (hx : |x| ≤ R) : q₃ x ≤ c := hc (mem_image_of_mem _ (abs_le.1 hx))
  have k₁ : IsProfile κ q₃ R q₁ L₁ :=
    ⟨h₁, h₁₂.trans h₂₃, fun x hx => (hR x hx).1.trans (hR x hx).2, hd₁, hL₁⟩
  have k₂ : IsProfile κ q₃ R q₂ L₂ := ⟨h₂, h₂₃, fun x hx => (hR x hx).2, hd₂, hL₂⟩
  have k₃ : IsProfile κ q₃ R q₃ L₃ := ⟨h₃, le_rfl, fun _ _ => rfl, hd₃, hL₃⟩
  have k : IsProfile κ q₃ R h L₁ := by
    refine ⟨hh, hh₁.trans (h₁₂.trans h₂₃), fun x hx => ?_, fun x hx => ?_, fun y => ?_⟩
    · have h5 : x ∉ Icc (a₃ - 1) a₁ := fun h5 => by
        have h6 : |x| ≤ |a₁| + |a₃| + 1 :=
          abs_le.2 ⟨by linarith [neg_abs_le a₃, abs_nonneg a₁, h5.1],
            by linarith [le_abs_self a₁, abs_nonneg a₃, h5.2]⟩
        linarith [le_max_right r (|a₁| + |a₃| + 2)]
      exact (hh' x h5).trans ((hR x hx).1.trans (hR x hx).2)
    · simpa using hs 0 (left_mem_Icc.2 zero_le_one) x (by simpa using hx)
    · refine (hL₁ y).trans (and_congr_left fun _ => ?_)
      rcases hh₀ y.1.re with h5 | h5
      · rw [h5]
      · have h6 := sq_nonneg y.1.im
        exact iff_of_false (h5.trans_le h6).ne' (((hh₁ y.1.re).trans_lt h5).trans_le h6).ne'
  have c₁₂ := k₁.isChange k₂ h₃ hc' fun y hy => (hL y hy).1
  have c₂₃ := k₂.isChange k₃ h₃ hc' fun y hy => (hL y hy).2
  have c₁₃ := k.isChange k₃ h₃ hc' fun y hy => (hL y hy).1.trans (hL y hy).2
  have l₁₂ := profileFunction_mono (p := q₃) (c := c) h₁₂
  have l₂₃ := profileFunction_mono (p := q₃) (c := c) h₂₃
  have l₁₃ := profileFunction_mono (p := q₃) (c := c) k.le
  obtain ⟨_, _, _, _, hb'⟩ := id hb
  obtain ⟨_, _, _, _, hm''⟩ := id hm'
  obtain ⟨u, hu⟩ := T.exists_isMap (c₁₃.isSurface hκ (.inl l₁₃)
    (T.isSurface hb').isSubmanifoldAt_left fun _ => (T.isSurface hb').mem_left_iff)
  obtain ⟨v, hv⟩ := T.exists_isMap (c₁₃.symm.isSurface hκ (.inr l₁₃)
    (T.isSurface hm'').isSubmanifoldAt_left fun _ => (T.isSurface hm'').mem_left_iff)
  have hu' : T.IsGrowth κ L₁ L₃ u := ⟨_, _, c₁₃, .inl l₁₃, hu⟩
  have hv' : T.IsGrowth κ L₃ L₁ v := ⟨_, _, c₁₃.symm, .inr l₁₃, hv⟩
  obtain ⟨s₁, hs₁⟩ := LinkGroups.IsGrowth.exists_apply_eq hκ c₁₂ c₂₃ (.inl ⟨l₁₂, l₂₃⟩) hb hm hu'
  obtain ⟨s₂, hs₂⟩ := LinkGroups.IsGrowth.exists_apply_eq hκ c₂₃.symm c₁₂.symm (.inr ⟨l₁₂, l₂₃⟩)
    hm' hd hv'
  have h0 {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) (z : ℂ) := add_fderiv_profileFunction_ne_zero h₃ hh hc'
    k.le k.eq hs hs' (z := z)
  obtain ⟨s₃, hs₃⟩ := LinkGroups.IsGrowth.exists_eq_smul_of_segment hκ c₁₃ (.inl l₁₃)
    (fun s hs' z => h0 hs' z) hu' hv'
  obtain ⟨s₄, hs₄⟩ := LinkGroups.IsGrowth.exists_eq_smul_of_segment hκ c₁₃.symm (.inr l₁₃)
    (fun s hs' z hz => by
      have h5 := h0 (s := 1 - s) ⟨sub_nonneg.2 hs'.2, sub_le_self 1 hs'.1⟩ z
      rw [sub_sub_cancel] at h5
      rw [add_comm]
      exact h5 ((add_comm _ _).trans hz)) hv' hu'
  refine ⟨⟨s₂ * s₁ * s₃, fun x => ?_⟩, s₁ * s₂ * s₄, fun x => ?_⟩
  · rw [hs₂, hs₁, Units.smul_def s₁, map_zsmul, ← Units.smul_def, hs₃, smul_smul, smul_smul]
  · rw [hs₁, hs₂, Units.smul_def s₂, map_zsmul, ← Units.smul_def, hs₄, smul_smul, smul_smul]

end FurtherProofs.SingularCube

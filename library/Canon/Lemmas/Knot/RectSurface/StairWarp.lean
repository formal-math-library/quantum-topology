/-
Parameters in which a closed curve is cut into steps.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameters for staircases

A *warp* is an increasing change of the parameter of the circle that counts the steps of a
staircase: a period becomes `2 m` steps, the middles of the steps number `n * m` fall on the
multiples `n π`, and about those of them that are marked a window of radius `w` stays inside one
step (`Knot.SpineModel.IsWarp`).  There are warps with arbitrarily many steps for which, outside
the windows, all steps are short and fast (`Knot.SpineModel.exists_warps`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

/-- `ρ` is a parameter with `2 * m` steps in a period and windows at the marked multiples of `π`. -/
structure IsWarp (S : ℤ → Prop) (m : ℕ) (w : ℝ) (ρ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  deriv_pos : ∀ θ, 0 < deriv ρ θ
  period : ∀ θ, ρ (θ + 2 * π) = ρ θ + 2 * m
  pos : 0 < m
  centre : ∀ n : ℤ, ρ (n * π) = 1 / 2 + n * m
  window : ∀ n, S n → ∀ θ : ℝ, |θ - n * π| ≤ w → ρ θ = 1 / 2 + n * m + (θ - n * π) / (2 * π)

namespace IsWarp

variable {S : ℤ → Prop} {m : ℕ} {w : ℝ} {ρ : ℝ → ℝ}

theorem continuous (h : IsWarp S m w ρ) : Continuous ρ := h.smooth.continuous

theorem strictMono (h : IsWarp S m w ρ) : StrictMono ρ := strictMono_of_deriv_pos h.deriv_pos

theorem period_int (h : IsWarp S m w ρ) (θ : ℝ) (n : ℤ) :
    ρ (θ + n * (2 * π)) = ρ θ + n * (2 * m) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show θ + ((i : ℝ) + 1) * (2 * π) = θ + i * (2 * π) + 2 * π by ring, h.period, ih]
    ring
  | pred i ih =>
    push_cast at ih ⊢
    have h1 := h.period (θ + (-(i : ℝ) - 1) * (2 * π))
    rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at h1
    linarith

theorem surjective (h : IsWarp S m w ρ) : Surjective ρ := fun y => by
  have hm : (0 : ℝ) < 2 * m := mul_pos two_pos (Nat.cast_pos.2 h.pos)
  obtain ⟨n, hn⟩ := exists_int_lt ((y - ρ 0) / (2 * m))
  obtain ⟨n', hn'⟩ := exists_int_gt ((y - ρ 0) / (2 * m))
  rw [lt_div_iff₀ hm] at hn
  rw [div_lt_iff₀ hm] at hn'
  refine mem_range_of_exists_le_of_exists_ge h.continuous ⟨0 + n * (2 * π), ?_⟩
    ⟨0 + n' * (2 * π), ?_⟩ <;> rw [h.period_int] <;> linarith

theorem apply_invFun (h : IsWarp S m w ρ) (u : ℝ) : ρ (invFun ρ u) = u :=
  rightInverse_invFun h.surjective u

theorem invFun_apply (h : IsWarp S m w ρ) (θ : ℝ) : invFun ρ (ρ θ) = θ :=
  leftInverse_invFun h.strictMono.injective θ

theorem invFun_lt (h : IsWarp S m w ρ) {u θ : ℝ} : invFun ρ u < θ ↔ u < ρ θ := by
  rw [← h.strictMono.lt_iff_lt, h.apply_invFun]

theorem lt_invFun (h : IsWarp S m w ρ) {u θ : ℝ} : θ < invFun ρ u ↔ ρ θ < u := by
  rw [← h.strictMono.lt_iff_lt, h.apply_invFun]

theorem invFun_le (h : IsWarp S m w ρ) {u θ : ℝ} : invFun ρ u ≤ θ ↔ u ≤ ρ θ := by
  rw [← h.strictMono.le_iff_le, h.apply_invFun]

theorem le_invFun (h : IsWarp S m w ρ) {u θ : ℝ} : θ ≤ invFun ρ u ↔ ρ θ ≤ u := by
  rw [← h.strictMono.le_iff_le, h.apply_invFun]

theorem invFun_add (h : IsWarp S m w ρ) (u : ℝ) (n : ℤ) :
    invFun ρ (u + n * (2 * m)) = invFun ρ u + n * (2 * π) :=
  h.strictMono.injective (by rw [h.apply_invFun, h.period_int, h.apply_invFun])

end IsWarp

/-- A point has cosine at least `cos w` if and only if it is within `w` of a multiple of `2 π`. -/
theorem cos_le_cos_iff_exists {w θ : ℝ} (h0 : 0 ≤ w) (hw : w ≤ π) :
    Real.cos w ≤ Real.cos θ ↔ ∃ j : ℤ, |θ - j * (2 * π)| ≤ w := by
  constructor
  · intro h
    refine ⟨round (θ / (2 * π)), ?_⟩
    set t := θ - round (θ / (2 * π)) * (2 * π) with ht
    have ht' : |t| ≤ π := by
      have e : t = (θ / (2 * π) - round (θ / (2 * π))) * (2 * π) := by rw [ht]; field_simp
      rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [abs_sub_round (θ / (2 * π)), Real.pi_pos]
    refine (Real.strictAntiOn_cos.le_iff_ge ⟨h0, hw⟩ ⟨abs_nonneg t, ht'⟩).1 ?_
    rwa [Real.cos_abs, ht, Real.cos_sub_int_mul_two_pi]
  · rintro ⟨j, hj⟩
    rw [← Real.cos_sub_int_mul_two_pi θ j, ← Real.cos_abs (θ - _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hw hj

/-- Markings that repeat with period two are determined by their values at `0` and `1`. -/
theorem iff_of_even_sub {S : ℤ → Prop} (hS : ∀ n, S (n + 2) ↔ S n) {n n' : ℤ}
    (h : Even (n - n')) : S n ↔ S n' := by
  have key : ∀ (j : ℤ), S (n' + 2 * j) ↔ S n' := fun j => by
    induction j using Int.induction_on with
    | zero => simp
    | succ i ih => rw [show n' + 2 * ((i : ℤ) + 1) = n' + 2 * i + 2 by ring, hS, ih]
    | pred i ih => rw [← ih, ← hS (n' + 2 * (-(i : ℤ) - 1))]; ring_nf
  obtain ⟨j, hj⟩ := h
  rw [show n = n' + 2 * j by omega, key]

/-- An interval inside the windows lies in one of them. -/
theorem exists_window_of_subset {S : ℤ → Prop} {w θ θ' : ℝ} (hw : 0 < w) (hw' : 5 * w < π)
    (hle : θ ≤ θ') (h : ∀ t ∈ Icc θ θ', ∃ n, S n ∧ |t - n * π| ≤ w) :
    ∃ n, S n ∧ |θ - n * π| ≤ w ∧ |θ' - n * π| ≤ w := by
  obtain ⟨n, hn, h1⟩ := h θ (left_mem_Icc.2 hle)
  refine ⟨n, hn, h1, ?_⟩
  rw [abs_le] at h1 ⊢
  refine ⟨by linarith, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set t := min θ' (n * π + 2 * w) with ht
  have ht1 : n * π + w < t := lt_min (by linarith) (by linarith)
  have ht2 : t ≤ n * π + 2 * w := min_le_right _ _
  obtain ⟨j, -, h2⟩ := h t ⟨by linarith, min_le_left _ _⟩
  rw [abs_le] at h2
  rcases lt_trichotomy j n with hj | rfl | hj
  · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  · linarith
  · have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hj
    nlinarith [Real.pi_pos]

/-- A density that vanishes exactly on the marked windows. -/
theorem exists_density {S : ℤ → Prop} (hS : ∀ n, S (n + 2) ↔ S n) {w : ℝ} (hw : 0 ≤ w)
    (hw' : w ≤ π) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Periodic φ (2 * π) ∧ (∀ θ, φ (-θ) = φ θ) ∧ (∀ θ, 0 ≤ φ θ) ∧
      ∀ θ, φ θ = 0 ↔ ∃ n, S n ∧ |θ - n * π| ≤ w := by
  classical
  set s₀ : ℝ := if S 0 then Real.cos w else 2 with hs0
  set s₁ : ℝ := if S 1 then Real.cos w else 2 with hs1
  refine ⟨fun θ => expNegInvGlue (s₀ - Real.cos θ) * expNegInvGlue (s₁ + Real.cos θ),
    (expNegInvGlue.contDiff.comp (contDiff_const.sub Real.contDiff_cos)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.add Real.contDiff_cos)),
    fun θ => by simp only [Real.cos_add_two_pi], fun θ => by simp only [Real.cos_neg],
    fun θ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _), fun θ => ?_⟩
  rw [mul_eq_zero, expNegInvGlue.zero_iff_nonpos, expNegInvGlue.zero_iff_nonpos]
  constructor
  · rintro (h | h)
    · by_cases hS0 : S 0
      · rw [hs0, if_pos hS0, sub_nonpos, cos_le_cos_iff_exists hw hw'] at h
        obtain ⟨j, hj⟩ := h
        refine ⟨2 * j, (iff_of_even_sub hS ⟨j, by ring⟩).2 hS0, ?_⟩
        push_cast
        rwa [show 2 * (j : ℝ) * π = j * (2 * π) by ring]
      · rw [hs0, if_neg hS0] at h
        linarith [Real.cos_le_one θ]
    · by_cases hS1 : S 1
      · rw [hs1, if_pos hS1] at h
        have h' : Real.cos w ≤ Real.cos (θ - π) := by rw [Real.cos_sub_pi]; linarith
        rw [cos_le_cos_iff_exists hw hw'] at h'
        obtain ⟨j, hj⟩ := h'
        refine ⟨2 * j + 1, (iff_of_even_sub hS ⟨j, by ring⟩).2 hS1, ?_⟩
        push_cast
        rwa [show θ - (2 * (j : ℝ) + 1) * π = θ - π - j * (2 * π) by ring]
      · rw [hs1, if_neg hS1] at h
        linarith [Real.neg_one_le_cos θ]
  · rintro ⟨n, hn, h⟩
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · left
      rw [hs0, if_pos ((iff_of_even_sub hS ⟨-j, by ring⟩).2 hn), sub_nonpos,
        cos_le_cos_iff_exists hw hw']
      push_cast at h
      exact ⟨j, by rwa [show θ - j * (2 * π) = θ - 2 * j * π by ring]⟩
    · right
      rw [hs1, if_pos ((iff_of_even_sub hS ⟨-j, by ring⟩).2 hn)]
      push_cast at h
      have h' : Real.cos w ≤ Real.cos (θ - π) := (cos_le_cos_iff_exists hw hw').2
        ⟨j, by rwa [show θ - π - j * (2 * π) = θ - (2 * j + 1) * π by ring]⟩
      rw [Real.cos_sub_pi] at h'
      linarith

/-- On a closed periodic set of pairs each of which spans a point off the windows, many steps
lie between the two points of a pair. -/
theorem eventually_lt_primitive_sub {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : ∀ θ, 0 ≤ φ θ)
    {ρ : ℕ → ℝ → ℝ} {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) {P : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) (hmono : ∀ N, Monotone (ρ N))
    (hper : ∀ N θ (n : ℤ), ρ N (θ + n * (2 * π)) = ρ N θ + n * P N)
    (hdiff : ∀ N θ θ', θ ≤ θ' → K N * (∫ x in θ..θ', φ x) ≤ ρ N θ' - ρ N θ)
    {Q : Set (ℝ × ℝ)} (hQ : IsClosed Q)
    (hper' : ∀ z ∈ Q, ∀ n : ℤ, (z.1 + n * (2 * π), z.2 + n * (2 * π)) ∈ Q)
    (hfree : ∀ z ∈ Q, z.1 ≤ z.2 → z.1 < z.2 ∧ ∃ t ∈ Icc z.1 z.2, 0 < φ t) (C : ℝ) :
    ∀ᶠ N in atTop, ∀ z ∈ Q, z.1 ≤ z.2 → C < ρ N z.2 - ρ N z.1 := by
  set D : Set (ℝ × ℝ) := Q ∩ {z | z.1 ∈ Icc 0 (2 * π) ∧ z.1 ≤ z.2 ∧ z.2 ≤ z.1 + 2 * π} with hD
  have hDc : IsCompact D := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 4 * π))).of_isClosed_subset ?_ ?_
    · exact hQ.inter ((isClosed_Icc.preimage continuous_fst).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd (continuous_fst.add continuous_const))))
    · rintro z ⟨-, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
  have hG : Continuous fun z : ℝ × ℝ => (∫ x in (0 : ℝ)..z.2, φ x) - ∫ x in (0 : ℝ)..z.1, φ x :=
    ((intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp
      continuous_snd).sub
      ((intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp
        continuous_fst)
  obtain ⟨c, hc0, hcD⟩ : ∃ c > 0, ∀ z ∈ D, c ≤ ∫ x in z.1..z.2, φ x := by
    rcases D.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hDc.exists_isMinOn hne hG.continuousOn
    have hsub : ∀ z : ℝ × ℝ, (∫ x in z.1..z.2, φ x) =
        (∫ x in (0 : ℝ)..z.2, φ x) - ∫ x in (0 : ℝ)..z.1, φ x := fun z =>
      (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    refine ⟨_, ?_, fun z hz => hmin hz |>.trans_eq (hsub z).symm⟩
    show 0 < (∫ x in (0 : ℝ)..z₀.2, φ x) - ∫ x in (0 : ℝ)..z₀.1, φ x
    rw [← hsub]
    obtain ⟨hlt, t, ht, htp⟩ := hfree z₀ hz₀.1 hz₀.2.2.1
    exact intervalIntegral.integral_pos hlt hc.continuousOn (fun x _ => h0 x) ⟨t, ht, htp⟩
  filter_upwards [hK.eventually_gt_atTop (max (C / c) 0), hP.eventually_gt_atTop C]
    with N hN hN' z hz hle
  obtain ⟨n, hn⟩ : ∃ n : ℤ, z.1 + n * (2 * π) ∈ Icc 0 (2 * π) := by
    refine ⟨-⌊z.1 / (2 * π)⌋, ?_⟩
    have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (z.1 / (2 * π)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (z.1 / (2 * π)))
    push_cast
    constructor <;> linarith
  have e : ρ N z.2 - ρ N z.1 = ρ N (z.2 + n * (2 * π)) - ρ N (z.1 + n * (2 * π)) := by
    rw [hper, hper]; ring
  rw [e]
  rcases le_or_gt (z.2 + n * (2 * π)) (z.1 + n * (2 * π) + 2 * π) with hs | hs
  · have h3 := hcD _ ⟨hper' z hz n, hn, by simpa using hle, hs⟩
    have h4 : C < K N * c := (div_lt_iff₀ hc0).1 ((le_max_left _ _).trans_lt hN)
    have h5 := hdiff N (z.1 + n * (2 * π)) (z.2 + n * (2 * π)) (by linarith)
    nlinarith [le_max_right (C / c) 0]
  · have h3 := hmono N hs.le
    have h4 := hper N (z.1 + n * (2 * π)) 1
    push_cast at h4
    rw [one_mul, one_mul] at h4
    linarith

/-- **Warps with many steps.**  Off the windows their steps are short and fast, and a periodic
continuous function that is constant on the windows not kept out changes little over four
steps. -/
theorem exists_warps {S : ℤ → Prop} (hS : ∀ n, S (n + 2) ↔ S n) {w : ℝ} (hw : 0 < w)
    (hw' : 5 * w < π) :
    ∃ ρ : ℕ → ℝ → ℝ, (∀ N, IsWarp S (2 * N + 1) w (ρ N)) ∧
      (∀ᶠ N in atTop, ∀ θ θ', ρ N θ' - ρ N θ ≤ 4 → θ' - θ < 5 * w) ∧
      (∀ C : ℝ, ∀ᶠ N in atTop, ∀ θ : ℝ, (∀ n, S n → 2 * w ≤ |θ - n * π|) →
        C < deriv (ρ N) θ) ∧
      ∀ f : ℝ → ℝ, Continuous f → Periodic f (2 * π) → ∀ T : ℤ → Prop, (∀ n, T (n + 2) ↔ T n) →
        (∀ n, S n → ¬T n → ∀ θ : ℝ, |θ - n * π| ≤ w → f θ = f (n * π)) → ∀ η > (0 : ℝ),
          ∀ᶠ N in atTop, ∀ θ θ', θ ≤ θ' → ρ N θ' - ρ N θ ≤ 4 →
            (∀ n, S n → T n → θ' ≤ n * π - w ∨ n * π + w ≤ θ) → |f θ' - f θ| ≤ η := by
  obtain ⟨φ, hφs, hφp, hφe, hφ0, hφz⟩ := exists_density hS hw.le (by linarith)
  have hint : ∀ x y, IntervalIntegrable φ MeasureTheory.volume x y := fun x y =>
    hφs.continuous.intervalIntegrable x y
  have hpos : ∀ {t}, (∀ n, S n → ¬|t - n * π| ≤ w) → 0 < φ t := fun {t} h =>
    (hφ0 t).lt_of_ne' fun e => by
      obtain ⟨n, hn, hn'⟩ := (hφz t).1 e
      exact h n hn hn'
  set F : ℝ → ℝ := fun θ => ∫ x in (0 : ℝ)..θ, φ x with hF
  have hFd : ∀ θ, HasDerivAt F (φ θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hint _ _)
      (hφs.continuous.stronglyMeasurableAtFilter _ _) hφs.continuous.continuousAt
  have hFs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2
    ⟨fun θ => (hFd θ).differentiableAt, by rwa [funext fun θ => (hFd θ).deriv]⟩
  have hsub : ∀ x y, F y - F x = ∫ t in x..y, φ t := fun x y =>
    intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
  have hodd : F (-π) = -F π := by
    simp only [hF]
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) φ
    rw [neg_zero, intervalIntegral.integral_congr (fun x _ => hφe x)] at h
    rw [intervalIntegral.integral_symm, h]
  have hadd : ∀ θ, F (θ + 2 * π) = F θ + 2 * F π := fun θ => by
    have h1 := hφp.intervalIntegral_add_eq θ (-π)
    rw [← hsub, ← hsub, show -π + 2 * π = π by ring, hodd] at h1
    linarith
  have hadd' : ∀ θ (n : ℤ), F (θ + n * (2 * π)) = F θ + n * (2 * F π) := fun θ n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      push_cast at ih ⊢
      rw [show θ + ((i : ℝ) + 1) * (2 * π) = θ + i * (2 * π) + 2 * π by ring, hadd, ih]
      ring
    | pred i ih =>
      push_cast at ih ⊢
      have h1 := hadd (θ + (-(i : ℝ) - 1) * (2 * π))
      rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at h1
      linarith
  have hcentre : ∀ n : ℤ, F (n * π) = n * F π := fun n => by
    have h0 : F 0 = 0 := intervalIntegral.integral_same
    rcases Int.even_or_odd' n with ⟨j, rfl | rfl⟩
    · have h1 := hadd' 0 j
      push_cast
      rw [show 2 * (j : ℝ) * π = 0 + j * (2 * π) by ring, h1, h0]
      ring
    · have h1 := hadd' π j
      push_cast
      rw [show (2 * (j : ℝ) + 1) * π = π + j * (2 * π) by ring, h1]
      ring
  have hwin : ∀ n, S n → ∀ θ : ℝ, |θ - n * π| ≤ w → F θ = n * F π := fun n hn θ hθ => by
    rw [← hcentre n, ← sub_eq_zero, hsub]
    rw [abs_le] at hθ
    refine (intervalIntegral.integral_congr fun x hx => ?_).trans intervalIntegral.integral_zero
    refine (hφz x).2 ⟨n, hn, abs_le.2 ?_⟩
    rcases mem_uIcc.1 hx with h | h <;> constructor <;> linarith
  have hFπ : 0 < F π := by
    refine intervalIntegral.integral_pos Real.pi_pos hφs.continuous.continuousOn
      (fun x _ => hφ0 x) ⟨π / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpos ?_⟩
    intro n _ h
    rw [abs_le] at h
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  set K : ℕ → ℝ := fun N => (2 * N + 1 / 2) / F π with hKdef
  have hK0 : ∀ N, 0 ≤ K N := fun N => by positivity
  set ρ : ℕ → ℝ → ℝ := fun N θ => 1 / 2 + θ / (2 * π) + K N * F θ with hρdef
  have hderiv : ∀ N θ, HasDerivAt (ρ N) (1 / (2 * π) + K N * φ θ) θ := fun N θ =>
    (((hasDerivAt_id θ).div_const (2 * π)).const_add (1 / 2)).add ((hFd θ).const_mul (K N))
  have hKπ : ∀ N, K N * F π = 2 * N + 1 / 2 := fun N => div_mul_cancel₀ _ hFπ.ne'
  have hρ : ∀ N, IsWarp S (2 * N + 1) w (ρ N) := fun N =>
    { smooth := (contDiff_const.add (contDiff_id.div_const _)).add (contDiff_const.mul hFs)
      deriv_pos := fun θ => by
        rw [(hderiv N θ).deriv]
        exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (hK0 N) (hφ0 θ))
      period := fun θ => by
        simp only [hρdef, hadd]
        push_cast
        have : 2 * π / (2 * π) = 1 := div_self Real.two_pi_pos.ne'
        linear_combination this + 2 * hKπ N
      pos := Nat.succ_pos _
      centre := fun n => by
        simp only [hρdef, hcentre]
        push_cast
        have : (n : ℝ) * π / (2 * π) = n / 2 := by field_simp
        linear_combination this + (n : ℝ) * hKπ N
      window := fun n hn θ hθ => by
        simp only [hρdef, hwin n hn θ hθ]
        push_cast
        have : θ / (2 * π) = n / 2 + (θ - n * π) / (2 * π) := by field_simp; ring
        linear_combination this + (n : ℝ) * hKπ N }
  have hKt : Tendsto K atTop atTop := (tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).atTop_div_const hFπ
  have hPt : Tendsto (fun N : ℕ => 2 * ((2 * N + 1 : ℕ) : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id
  have main := fun (Q : Set (ℝ × ℝ)) (hQ : IsClosed Q) => eventually_lt_primitive_sub
    hφs.continuous hφ0 (ρ := ρ) hKt hPt (fun N => (hρ N).strictMono.monotone)
    (fun N θ n => (hρ N).period_int θ n) (fun N θ θ' hle => by
      simp only [hρdef, ← hsub]
      have : θ / (2 * π) ≤ θ' / (2 * π) := div_le_div_of_nonneg_right hle (by positivity)
      linarith) hQ
  refine ⟨ρ, hρ, ?_, fun C => ?_, fun f hfc hfp T hT hconst η hη => ?_⟩
  · filter_upwards [main {z | z.1 + 5 * w ≤ z.2}
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
      (fun z hz n => by simp only [mem_ofPred_eq] at hz ⊢; linarith) (fun z hz _ => by
        simp only [mem_ofPred_eq] at hz
        refine ⟨by linarith, by_contra fun h => ?_⟩
        push Not at h
        obtain ⟨n, -, h1, h2⟩ := exists_window_of_subset (S := S) hw hw'
          (show z.1 ≤ z.2 by linarith) fun t ht => (hφz t).1 ((h t ht).antisymm (hφ0 t))
        rw [abs_le] at h1 h2
        linarith) 4]
      with N hN θ θ' h4
    by_contra h
    linarith [hN (θ, θ') (show θ + 5 * w ≤ θ' by linarith) (show θ ≤ θ' by linarith)]
  · set Z : Set ℝ := {θ | θ ∈ Icc 0 (2 * π) ∧ ∀ n, S n → 2 * w ≤ |θ - n * π|} with hZ
    have hZc : IsCompact Z := by
      refine isCompact_Icc.of_isClosed_subset ?_ fun x hx => hx.1
      simp only [hZ, ofPred_and, ofPred_forall]
      exact isClosed_Icc.inter (isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
    obtain ⟨c, hc0, hcZ⟩ : ∃ c > 0, ∀ θ ∈ Z, c ≤ φ θ := by
      rcases Z.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun z hz => by simp [he] at hz⟩
      obtain ⟨z₀, hz₀, hmin⟩ := hZc.exists_isMinOn hne hφs.continuous.continuousOn
      exact ⟨φ z₀, hpos fun n hn h => by linarith [hz₀.2 n hn], fun z hz => hmin hz⟩
    filter_upwards [hKt.eventually_gt_atTop (C / c)] with N hN θ hθ
    set j : ℤ := ⌊θ / (2 * π)⌋ with hjdef
    set x := θ - j * (2 * π) with hxdef
    have hx : x ∈ Icc 0 (2 * π) := by
      have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (θ / (2 * π)))
      have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (θ / (2 * π)))
      rw [← hjdef] at h1 h2
      constructor <;> linarith
    have hxθ : φ θ = φ x := (hφp.sub_int_mul_eq j).symm
    rw [(hderiv N θ).deriv, hxθ]
    have h1 : c ≤ φ x := hcZ x ⟨hx, fun n hn => by
      have h2 := hθ (n + 2 * j) ((iff_of_even_sub hS ⟨j, by ring⟩).2 hn)
      push_cast at h2
      rwa [hxdef, show θ - j * (2 * π) - n * π = θ - (n + 2 * j) * π by ring]⟩
    have h2 : C < K N * c := (div_lt_iff₀ hc0).1 hN
    have h3 : 0 < 1 / (2 * π) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (hK0 N)]
  · set Q : Set (ℝ × ℝ) := {z | η ≤ |f z.2 - f z.1| ∧
      ∀ n, S n → T n → z.2 ≤ n * π - w ∨ n * π + w ≤ z.1} with hQdef
    have hQc : IsClosed Q := by
      simp only [hQdef, ofPred_and, ofPred_forall, ofPred_or]
      exact (isClosed_le continuous_const
        ((hfc.comp continuous_snd).sub (hfc.comp continuous_fst)).abs).inter
        (isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          (isClosed_le continuous_snd continuous_const).union
            (isClosed_le continuous_const continuous_fst))
    have hQp : ∀ z ∈ Q, ∀ j : ℤ, (z.1 + j * (2 * π), z.2 + j * (2 * π)) ∈ Q := by
      rintro z ⟨h1, h2⟩ j
      refine ⟨by simpa only [(hfp.int_mul j) z.1, (hfp.int_mul j) z.2] using h1,
        fun n hn hn' => ?_⟩
      have h3 := h2 (n - 2 * j) ((iff_of_even_sub hS ⟨-j, by ring⟩).2 hn)
        ((iff_of_even_sub hT ⟨-j, by ring⟩).2 hn')
      push_cast at h3
      rcases h3 with h3 | h3
      · left; linarith
      · right; linarith
    have hQfree : ∀ z ∈ Q, z.1 ≤ z.2 → z.1 < z.2 ∧ ∃ t ∈ Icc z.1 z.2, 0 < φ t := by
      rintro z ⟨h1, h2⟩ hle
      have hne : z.1 < z.2 := hle.lt_of_ne fun e => by
        rw [e, sub_self, abs_zero] at h1
        linarith
      refine ⟨hne, by_contra fun h => ?_⟩
      push Not at h
      obtain ⟨n, hn, e1, e2⟩ := exists_window_of_subset (S := S) hw hw' hle
        fun t ht => (hφz t).1 ((h t ht).antisymm (hφ0 t))
      by_cases hn' : T n
      · rw [abs_le] at e1 e2
        rcases h2 n hn hn' with h3 | h3 <;> linarith
      · rw [hconst n hn hn' _ e1, hconst n hn hn' _ e2, sub_self, abs_zero] at h1
        linarith
    filter_upwards [main Q hQc hQp hQfree 4] with N hN θ θ' hle h4 hav
    by_contra h
    linarith [hN (θ, θ') ⟨(not_le.1 h).le, hav⟩ hle]

end Knot.SpineModel

end

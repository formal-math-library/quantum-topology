import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Transport along paths of idempotents

Two idempotents at distance less than one are conjugate by the unit `q p + (1 - q)(1 - p)`. A
path of idempotents is cut into steps whose length depends continuously on the path, so the
product of these units is a transport that is continuous in the path and the time. For the
orthogonal projections onto planes it carries frames of the planes along paths of planes.

## Main definitions

* `HigherFusion.conjugator p q`: the unit that conjugates `p` to `q`.
* `HigherFusion.transport γ t`: the transport along a path of idempotents up to the time `t`.

## Main results

* `HigherFusion.continuous_transport`: it is continuous in the path and the time.
* `HigherFusion.isUnit_transport`, `HigherFusion.transport_mul`: it is a unit that conjugates.
-/

open Filter Set unitInterval
open scoped Topology

noncomputable section

namespace HigherFusion

variable {A : Type*} [NormedRing A]

/-- The element `q p + (1 - q)(1 - p)`. -/
def conjugator (p q : A) : A :=
  q * p + (1 - q) * (1 - p)

/-- An idempotent is conjugated to itself by one. -/
theorem conjugator_self {p : A} (hp : IsIdempotentElem p) : conjugator p p = 1 := by
  rw [conjugator, hp.eq, hp.one_sub.eq, add_sub_cancel]

/-- The conjugator carries the first idempotent to the second. -/
theorem conjugator_mul {p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    conjugator p q * p = q * conjugator p q := by
  simp only [conjugator, add_mul, mul_add, mul_assoc, hp.eq, sub_mul, one_mul, sub_self, mul_zero,
    add_zero]
  rw [← mul_assoc q q, hq.eq]
  simp [← mul_assoc, mul_sub, hq.eq]

/-- The conjugator back after the conjugator. -/
theorem conjugator_mul_conjugator {p q : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    conjugator q p * conjugator p q = 1 - (p - q) * (p - q) := by
  have hp' : p * p = p := hp
  have hq' : q * q = q := hq
  simp only [conjugator, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, hp',
    hq']
  simp only [mul_assoc, hq']
  abel

/-- Nearby idempotents have an invertible conjugator. -/
theorem isUnit_conjugator [HasSummableGeomSeries A] {p q : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : ‖p - q‖ < 1) : IsUnit (conjugator p q) := by
  have hu : IsUnit (1 - (p - q) * (p - q)) := by
    refine isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt ?_)
    nlinarith [norm_nonneg (p - q)]
  have hu' : IsUnit (1 - (q - p) * (q - p)) := by
    rwa [← neg_sub p q, neg_mul_neg]
  have h1 := conjugator_mul_conjugator hp hq
  have h2 := conjugator_mul_conjugator hq hp
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  refine isUnit_iff_exists_and_exists.2 ⟨⟨conjugator q p * ↑b⁻¹, ?_⟩,
    ⟨↑a⁻¹ * conjugator q p, ?_⟩⟩
  · rw [← mul_assoc, h2, ← hb, Units.mul_inv]
  · rw [mul_assoc, h1, ← ha, Units.inv_mul]

variable (A) in
/-- Paths of idempotents. -/
abbrev IdemPath : Type _ :=
  {γ : C(I, A) // ∀ t, IsIdempotentElem (γ t)}

/-- The quantity whose infimum over pairs of times is the length of a step. -/
def gap (γ : IdemPath A) (z : I × I) : ℝ :=
  |(z.1 : ℝ) - z.2| + max 0 (1 / 2 - ‖γ.1 z.1 - γ.1 z.2‖)

/-- The length of a step of a path: over shorter times its values move by less than one half. -/
def stepLength (γ : IdemPath A) : ℝ :=
  sInf (gap γ '' univ) / 2

/-- The gap is continuous in the path and the pair of times. -/
theorem continuous_gap : Continuous fun w : IdemPath A × I × I => gap w.1 w.2 := by
  unfold gap
  fun_prop

/-- The length of a step depends continuously on the path. -/
theorem continuous_stepLength : Continuous (stepLength : IdemPath A → ℝ) :=
  (isCompact_univ.continuous_sInf continuous_gap).div_const 2

/-- Some pair of times realises the infimum of the gap. -/
theorem exists_gap_eq (γ : IdemPath A) :
    ∃ z, sInf (gap γ '' univ) = gap γ z ∧ ∀ z', gap γ z ≤ gap γ z' := by
  obtain ⟨z, -, hz, hmin⟩ := isCompact_univ.exists_sInf_image_eq_and_le univ_nonempty
    (continuous_gap.comp (Continuous.prodMk_right γ)).continuousOn
  exact ⟨z, hz, fun z' => hmin z' (mem_univ _)⟩

/-- Steps have positive length. -/
theorem stepLength_pos (γ : IdemPath A) : 0 < stepLength γ := by
  obtain ⟨z, hz, -⟩ := exists_gap_eq γ
  rw [stepLength, hz]
  refine half_pos ?_
  rcases eq_or_ne (z.1 : ℝ) z.2 with h | h
  · simp [gap, Subtype.ext h]
  · exact lt_add_of_pos_of_le (abs_pos.2 (sub_ne_zero.2 h)) (le_max_left _ _)

/-- Over the length of a step the values move by less than one. -/
theorem norm_sub_lt_one (γ : IdemPath A) {s t : I} (h : |(s : ℝ) - t| ≤ stepLength γ) :
    ‖γ.1 s - γ.1 t‖ < 1 := by
  obtain ⟨z, hz, hmin⟩ := exists_gap_eq γ
  have hpos := stepLength_pos γ
  have h1 := hmin (s, t)
  rw [stepLength, hz] at h hpos
  by_contra hn
  rw [not_lt] at hn
  have h2 : gap γ (s, t) = |(s : ℝ) - t| := by
    simp only [gap, add_eq_left]
    exact max_eq_left (by linarith)
  linarith

/-- The times of the steps up to the time `t`. -/
def stepTime (γ : IdemPath A) (t : I) (k : ℕ) : I :=
  projIcc 0 1 zero_le_one (min (t : ℝ) (k * stepLength γ))

/-- The product of the first `N` conjugators. -/
def partialTransport (γ : IdemPath A) (t : I) : ℕ → A
  | 0 => 1
  | N + 1 => conjugator (γ.1 (stepTime γ t N)) (γ.1 (stepTime γ t (N + 1))) *
      partialTransport γ t N

/-- The transport along a path of idempotents from the time `0` to the time `t`. -/
def transport (γ : IdemPath A) (t : I) : A :=
  partialTransport γ t ⌈(stepLength γ)⁻¹⌉₊

/-- The first time is zero. -/
theorem stepTime_zero (γ : IdemPath A) (t : I) : stepTime γ t 0 = 0 := by
  rw [stepTime, Nat.cast_zero, zero_mul, min_eq_right t.2.1, projIcc_left]
  rfl

/-- After enough steps the time is the given one. -/
theorem stepTime_of_le (γ : IdemPath A) (t : I) {k : ℕ} (h : 1 ≤ k * stepLength γ) :
    stepTime γ t k = t := by
  rw [stepTime, min_eq_left (t.2.2.trans h), projIcc_val]

/-- Further steps change nothing. -/
theorem partialTransport_of_le (γ : IdemPath A) (t : I) {N M : ℕ} (h : 1 ≤ N * stepLength γ)
    (hNM : N ≤ M) : partialTransport γ t M = partialTransport γ t N := by
  induction hNM with
  | refl => rfl
  | @step m hm ih =>
    have hm' : 1 ≤ (m : ℝ) * stepLength γ :=
      h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) (stepLength_pos γ).le)
    have hm'' : 1 ≤ ((m + 1 : ℕ) : ℝ) * stepLength γ := hm'.trans (by
      gcongr
      · exact (stepLength_pos γ).le
      · exact Nat.le_succ m)
    rw [partialTransport, stepTime_of_le γ t hm', stepTime_of_le γ t hm'',
      conjugator_self (γ.2 t), one_mul, ih]

/-- Enough steps reach the time one. -/
theorem one_le_ceil_mul (γ : IdemPath A) : 1 ≤ ⌈(stepLength γ)⁻¹⌉₊ * stepLength γ := by
  have h := stepLength_pos γ
  calc (1 : ℝ) = (stepLength γ)⁻¹ * stepLength γ := (inv_mul_cancel₀ h.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h.le

/-- The partial transports are continuous. -/
theorem continuous_partialTransport (N : ℕ) :
    Continuous fun w : IdemPath A × I => partialTransport w.1 w.2 N := by
  induction N with
  | zero => exact continuous_const
  | succ N ih =>
    have hs : ∀ k, Continuous fun w : IdemPath A × I => w.1.1 (stepTime w.1 w.2 k) := fun k =>
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
          ((continuous_subtype_val.comp continuous_snd).min
            (continuous_const.mul (continuous_stepLength.comp continuous_fst)))))
    simp only [partialTransport, conjugator]
    fun_prop

/-- **The transport is continuous in the path and the time.** -/
theorem continuous_transport :
    Continuous fun w : IdemPath A × I => transport w.1 w.2 := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (stepLength w.1)⁻¹
  have hev : ∀ᶠ w' in 𝓝 w, 1 ≤ N * stepLength w'.1 := by
    have h : 1 < N * stepLength w.1 := by
      rwa [inv_eq_one_div, div_lt_iff₀ (stepLength_pos _)] at hN
    exact ((continuous_const.mul (continuous_stepLength.comp continuous_fst)).continuousAt
      (x := w)).eventually_const_lt h |>.mono fun _ h => h.le
  refine (continuous_partialTransport N).continuousAt.congr (hev.mono fun w' h => ?_)
  show partialTransport w'.1 w'.2 N = partialTransport w'.1 w'.2 ⌈(stepLength w'.1)⁻¹⌉₊
  rw [← partialTransport_of_le _ _ h (le_max_left N _),
    partialTransport_of_le _ _ (one_le_ceil_mul w'.1) (le_max_right N _)]

/-- The transport carries the idempotent at the time `0` to that at the time `t`. -/
theorem transport_mul (γ : IdemPath A) (t : I) :
    transport γ t * γ.1 0 = γ.1 t * transport γ t := by
  have h : ∀ N, partialTransport γ t N * γ.1 0 =
      γ.1 (stepTime γ t N) * partialTransport γ t N := by
    intro N
    induction N with
    | zero => simp [partialTransport, stepTime_zero]
    | succ N ih =>
      rw [partialTransport, mul_assoc, ih, ← mul_assoc, conjugator_mul (γ.2 _) (γ.2 _), mul_assoc]
  rw [transport, h, stepTime_of_le γ t (one_le_ceil_mul γ)]

/-- The transport over no time is one. -/
theorem transport_zero (γ : IdemPath A) : transport γ 0 = 1 := by
  have h : ∀ k, stepTime γ 0 k = 0 := fun k => by
    rw [stepTime]
    simp [min_eq_left (mul_nonneg (Nat.cast_nonneg k) (stepLength_pos γ).le)]
  have h' : ∀ N, partialTransport γ 0 N = 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [partialTransport, h, h, conjugator_self (γ.2 0), one_mul, ih]
  exact h' _

/-- The transport along a constant path is one. -/
theorem transport_of_const (γ : IdemPath A) (hγ : ∀ t, γ.1 t = γ.1 0) (t : I) :
    transport γ t = 1 := by
  have h' : ∀ N, partialTransport γ t N = 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [partialTransport, hγ (stepTime γ t N), hγ (stepTime γ t (N + 1)),
        conjugator_self (γ.2 0), one_mul, ih]
  exact h' _

/-- The transport is a unit. -/
theorem isUnit_transport [HasSummableGeomSeries A] (γ : IdemPath A) (t : I) :
    IsUnit (transport γ t) := by
  have h : ∀ N, IsUnit (partialTransport γ t N) := by
    intro N
    induction N with
    | zero => exact isUnit_one
    | succ N ih =>
      refine (isUnit_conjugator (γ.2 _) (γ.2 _) (norm_sub_lt_one γ ?_)).mul ih
      have hs := (stepLength_pos γ).le
      have h0 : ∀ k : ℕ, (stepTime γ t k : ℝ) = min (t : ℝ) (k * stepLength γ) := fun k => by
        rw [stepTime, projIcc_of_mem]
        exact ⟨le_min t.2.1 (mul_nonneg k.cast_nonneg hs), (min_le_left _ _).trans t.2.2⟩
      rw [h0, h0, Nat.cast_add_one, add_one_mul]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp [abs_of_nonneg hs, hs]
  exact h _

end HigherFusion

end

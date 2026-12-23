/-
The states of two neighbouring parallels in the course of their exchange.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Parallels
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# An exchange of two parallels

Two parallels of one component have the places `c ± D (S + ε i (1 - S²))` with a half width
`D > 0`, a turn `S` and a sign `ε`: at `S = -1` they are beside each other, at `S = 1` they have
changed places, and in between the first passes over the other, or under it, where `S = 0`.  They
never meet, and the two signs give the same projections.  Whatever the functions
`D` and `S` of the parameter of the component, the parallels form a link when they are small, and
they are in general position when the zeros of `S` are simple and off the crossings.

## Main definitions

* `Lasagna.CableBraid.Exchange W n`: the parallels, the pair and its room, with `opposite`.
* `Lasagna.CableBraid.Exchange.State`: a half width and a turn, with `parallels`.
* `Lasagna.CableBraid.Exchange.State.IsFree`: simple zeros off the crossings.

## Main results

* `Lasagna.CableBraid.Exchange.State.isEmbedded`: the link.
* `Lasagna.CableBraid.Exchange.State.isSeparated_iff`: general position is `IsFree`.
-/

open scoped ContDiff
open Diagram Set

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ}

/-- Parallels with constant radial offsets and two of them to exchange. -/
structure Exchange (W : Winding m) (n : ℕ) where
  /-- The component of a parallel. -/
  comp : Fin n → Fin m
  /-- The direction of a parallel. -/
  dir : Fin n → ℤˣ
  /-- The radial offset of a parallel. -/
  level : Fin n → ℝ
  /-- The first parallel of the pair. -/
  fst : Fin n
  /-- The second parallel of the pair. -/
  snd : Fin n
  /-- The centre of the pair. -/
  centre : ℝ
  /-- Half the width of the pair. -/
  half : ℝ
  /-- The first parallel passes over the second if `1`, under it if `-1`. -/
  lift : ℤˣ
  /-- The pair is of two parallels. -/
  fst_ne_snd : fst ≠ snd
  /-- The pair is of one component. -/
  comp_snd : comp snd = comp fst
  /-- The half width is positive. -/
  half_pos : 0 < half
  /-- The first parallel is on the left. -/
  level_fst : level fst = centre - half
  /-- The second parallel is on the right. -/
  level_snd : level snd = centre + half
  /-- Different parallels of one component are at different places. -/
  level_injective : ∀ a b, comp a = comp b → level a = level b → a = b
  /-- No other parallel of the component is between. -/
  outside : ∀ a, comp a = comp fst → a ≠ fst → a ≠ snd → half < |level a - centre|
  /-- The axis is avoided. -/
  radius_pos : ∀ a τ, 0 < W.radius (comp a) τ + level a

namespace Exchange

variable {W : Winding m} {n : ℕ} (X : Exchange W n)

/-- A half width and a turn, as functions of the parameter of the component. -/
structure State where
  /-- The half width. -/
  width : ℝ → ℝ
  /-- The turn. -/
  turn : ℝ → ℝ
  /-- The half width is positive. -/
  width_pos : ∀ τ, 0 < width τ
  /-- The half width is within the room. -/
  width_le : ∀ τ, width τ ≤ X.half
  /-- The turn is between `-1` and `1`. -/
  abs_turn_le : ∀ τ, |turn τ| ≤ 1
  /-- The half width is smooth. -/
  contDiff_width : ContDiff ℝ ∞ width
  /-- The turn is smooth. -/
  contDiff_turn : ContDiff ℝ ∞ turn
  /-- The half width is periodic. -/
  periodic_width : Function.Periodic width (2 * Real.pi)
  /-- The turn is periodic. -/
  periodic_turn : Function.Periodic turn (2 * Real.pi)

/-- The opposite exchange: the pair with the other sign. -/
def opposite : Exchange W n := { X with lift := -X.lift }

/-- The sign of an exchange. -/
def liftSign : ℝ := ((X.lift : ℤ) : ℝ)

theorem liftSign_ne_zero : X.liftSign ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero _)

theorem abs_liftSign : |X.liftSign| = 1 := by
  rcases Int.units_eq_one_or X.lift with h | h <;> simp [liftSign, h]

theorem liftSign_opposite : X.opposite.liftSign = -X.liftSign := by simp [opposite, liftSign]

/-- The place of a turn: `s + ε i (1 - s²)`. -/
def turnPoint (s : ℝ) : ℂ := ⟨s, X.liftSign * (1 - s ^ 2)⟩

theorem turnPoint_ne_zero (s : ℝ) : X.turnPoint s ≠ 0 := fun h => by
  obtain rfl : s = 0 := congrArg Complex.re h
  simpa [turnPoint, X.liftSign_ne_zero] using congrArg Complex.im h

theorem contDiff_turnPoint : ContDiff ℝ ∞ X.turnPoint := by
  rw [show X.turnPoint = fun s : ℝ =>
      (s : ℂ) + ((X.liftSign * (1 - s ^ 2) : ℝ) : ℂ) * Complex.I from
    funext fun s => Complex.ext (by simp [turnPoint, sq]) (by simp [turnPoint, sq])]
  exact Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))).mul contDiff_const)

namespace State

variable {X} (Y : X.State)

/-- The offsets of the parallels in a state. -/
def offset (a : Fin n) (τ : ℝ) : ℂ :=
  if a = X.fst then (X.centre : ℂ) + Y.width τ • X.turnPoint (Y.turn τ)
  else if a = X.snd then (X.centre : ℂ) - Y.width τ • X.turnPoint (Y.turn τ)
  else (X.level a : ℂ)

theorem offset_fst (τ : ℝ) :
    Y.offset X.fst τ = (X.centre : ℂ) + Y.width τ • X.turnPoint (Y.turn τ) := if_pos rfl

theorem offset_snd (τ : ℝ) :
    Y.offset X.snd τ = (X.centre : ℂ) - Y.width τ • X.turnPoint (Y.turn τ) := by
  rw [offset, if_neg X.fst_ne_snd.symm, if_pos rfl]

theorem offset_of_ne {a : Fin n} (h : a ≠ X.fst) (h' : a ≠ X.snd) (τ : ℝ) :
    Y.offset a τ = (X.level a : ℂ) := by
  rw [offset, if_neg h, if_neg h']

/-- The pair stays in its room. -/
theorem abs_width_mul_turn_le (τ : ℝ) : |Y.width τ * Y.turn τ| ≤ X.half := by
  rw [abs_mul, abs_of_pos (Y.width_pos τ)]
  exact (mul_le_of_le_one_right (Y.width_pos τ).le (Y.abs_turn_le τ)).trans (Y.width_le τ)

theorem re_offset_fst (τ : ℝ) :
    (Y.offset X.fst τ).re = X.centre + Y.width τ * Y.turn τ := by
  simp [offset_fst, turnPoint]

theorem re_offset_snd (τ : ℝ) :
    (Y.offset X.snd τ).re = X.centre - Y.width τ * Y.turn τ := by
  simp [offset_snd, turnPoint]

/-- The parallels in a state. -/
def parallels : Parallels W n where
  comp := X.comp
  dir := X.dir
  offset := Y.offset
  contDiff_offset a := by
    have h : ContDiff ℝ ∞ fun τ => Y.width τ • X.turnPoint (Y.turn τ) :=
      Y.contDiff_width.smul (X.contDiff_turnPoint.comp Y.contDiff_turn)
    show ContDiff ℝ ∞ fun τ => Y.offset a τ
    unfold offset
    split_ifs
    exacts [contDiff_const.add h, contDiff_const.sub h, contDiff_const]
  periodic_offset a τ := by
    simp only [offset, Y.periodic_width τ, Y.periodic_turn τ]
  radius_pos a τ := by
    have h1 := abs_le.1 (Y.abs_width_mul_turn_le τ)
    have h2 := X.radius_pos X.fst τ
    rw [X.level_fst] at h2
    by_cases ha : a = X.fst
    · subst ha
      rw [Y.re_offset_fst]
      linarith [h1.1]
    by_cases hb : a = X.snd
    · subst hb
      rw [X.comp_snd, Y.re_offset_snd]
      linarith [h1.2]
    · rw [Y.offset_of_ne ha hb]
      exact X.radius_pos a τ

/-- At one pass two parallels have one radial place only as the pair passes. -/
theorem eq_of_re_offset_eq {a b : Fin n} {τ : ℝ} (hc : X.comp a = X.comp b) (hne : a ≠ b)
    (h : (Y.offset a τ).re = (Y.offset b τ).re) :
    Y.turn τ = 0 ∧ (a = X.fst ∧ b = X.snd ∨ a = X.snd ∧ b = X.fst) := by
  have key : ∀ {x y : Fin n}, (x = X.fst ∨ x = X.snd) → X.comp x = X.comp y → y ≠ X.fst →
      y ≠ X.snd → (Y.offset x τ).re ≠ (Y.offset y τ).re := by
    intro x y hx hxy h1 h2 he
    have hr := abs_le.1 (Y.abs_width_mul_turn_le τ)
    rw [Y.offset_of_ne h1 h2, Complex.ofReal_re] at he
    rcases hx with rfl | rfl
    · have := X.outside y hxy.symm h1 h2
      rw [Y.re_offset_fst] at he
      exact absurd this (not_lt.2 (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩))
    · have := X.outside y (hxy.symm.trans X.comp_snd) h1 h2
      rw [Y.re_offset_snd] at he
      exact absurd this (not_lt.2 (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩))
  have hw := (Y.width_pos τ).ne'
  by_cases ha : a = X.fst ∨ a = X.snd <;> by_cases hb : b = X.fst ∨ b = X.snd
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · rw [Y.re_offset_fst, Y.re_offset_snd] at h
      exact ⟨(mul_eq_zero.1 (by linarith : Y.width τ * Y.turn τ = 0)).resolve_left hw,
        Or.inl ⟨rfl, rfl⟩⟩
    · rw [Y.re_offset_fst, Y.re_offset_snd] at h
      exact ⟨(mul_eq_zero.1 (by linarith : Y.width τ * Y.turn τ = 0)).resolve_left hw,
        Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  · exact absurd h (key ha hc (fun e => hb (Or.inl e)) fun e => hb (Or.inr e))
  · exact absurd h.symm (key hb hc.symm (fun e => ha (Or.inl e)) fun e => ha (Or.inr e))
  · rw [Y.offset_of_ne (fun e => ha (Or.inl e)) (fun e => ha (Or.inr e)),
      Y.offset_of_ne (fun e => hb (Or.inl e)) (fun e => hb (Or.inr e))] at h
    exact absurd (X.level_injective a b hc (by simpa using h)) hne

variable {η σ γ : ℝ}

/-- Parallels in a state form a link. -/
theorem isEmbedded (hP : Y.parallels.IsClose σ γ) (hW : W.IsWindows η σ γ) :
    Y.parallels.winding.IsEmbedded := by
  refine Parallels.isEmbedded hP hW fun a b τ hc hne he => ?_
  have key : Y.offset X.fst τ ≠ Y.offset X.snd τ := fun h => by
    rw [Y.offset_fst, Y.offset_snd] at h
    have h0 : (2 * Y.width τ) • X.turnPoint (Y.turn τ) = 0 := by
      rw [mul_smul, two_smul]
      linear_combination h
    exact X.turnPoint_ne_zero _ ((smul_eq_zero.1 h0).resolve_left
      (mul_ne_zero two_ne_zero (Y.width_pos τ).ne'))
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    Y.eq_of_re_offset_eq hc hne (congrArg Complex.re he)
  exacts [key he, key he.symm]

/-- The zeros of the turn are simple and off the crossings of the pair with others. -/
def IsFree (η : ℝ) : Prop :=
  ∀ τ, Y.turn τ = 0 → deriv Y.turn τ ≠ 0 ∧ ∀ k υ,
    Y.parallels.Over X.fst k τ υ → ¬ W.NearMeet η (X.comp X.fst) (X.comp k) τ υ

/-- **General position of a state.** -/
theorem isSeparated_iff : Y.parallels.IsSeparated η ↔ Y.IsFree η := by
  have hd : ∀ τ, Y.turn τ = 0 →
      (deriv (fun u => (Y.offset X.fst u).re) τ = deriv (fun u => (Y.offset X.snd u).re) τ ↔
        deriv Y.turn τ = 0) := fun τ h => by
    have h1 := ((Y.contDiff_width.differentiable (by simp) τ).hasDerivAt.fun_mul
      (Y.contDiff_turn.differentiable (by simp) τ).hasDerivAt)
    rw [show (fun u => (Y.offset X.fst u).re) = fun u => X.centre + Y.width u * Y.turn u from
        funext Y.re_offset_fst,
      show (fun u => (Y.offset X.snd u).re) = fun u => X.centre - Y.width u * Y.turn u from
        funext Y.re_offset_snd,
      (h1.const_add X.centre).deriv, (h1.const_sub X.centre).deriv, h, mul_zero, zero_add]
    constructor
    · intro e
      exact (mul_eq_zero.1 (by linarith : Y.width τ * deriv Y.turn τ = 0)).resolve_left
        (Y.width_pos τ).ne'
    · intro e
      rw [e, mul_zero, neg_zero]
  have he : ∀ τ, Y.turn τ = 0 → (Y.offset X.fst τ).re = (Y.offset X.snd τ).re := fun τ h => by
    simp [Y.re_offset_fst, Y.re_offset_snd, h]
  constructor
  · rintro ⟨h1, -, h3⟩ τ hτ
    exact ⟨fun h => h1 X.fst X.snd τ X.comp_snd.symm X.fst_ne_snd (he τ hτ) ((hd τ hτ).2 h),
      fun k υ ho => h3 X.fst X.snd k τ υ X.comp_snd.symm X.fst_ne_snd (he τ hτ) ho⟩
  · intro h
    refine ⟨fun a b τ hc hne e hde => ?_, fun a b c τ hc hc' e e' => ?_,
      fun a b c τ υ hc hne e ho => ?_⟩
    · obtain ⟨hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Y.eq_of_re_offset_eq hc hne e
      exacts [(h τ hτ).1 ((hd τ hτ).1 hde), (h τ hτ).1 ((hd τ hτ).1 hde.symm)]
    · by_contra! hh
      obtain ⟨-, hab⟩ := Y.eq_of_re_offset_eq hc hh.1 e
      obtain ⟨-, hac⟩ := Y.eq_of_re_offset_eq (hc.trans hc') hh.2.2 (e.trans e')
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hac with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      exacts [hh.2.1 rfl, hh.2.2 rfl, hh.2.2 rfl, hh.2.1 rfl]
    · obtain ⟨hτ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Y.eq_of_re_offset_eq hc hne e
      · exact (h τ hτ).2 c υ ho
      · obtain ⟨hf, hr, hne'⟩ := ho
        rw [show Y.parallels.comp X.snd = X.comp X.fst from X.comp_snd]
        refine fun hn => (h τ hτ).2 c υ ⟨?_, ?_, fun hs => ?_⟩ hn
        · rwa [show Y.parallels.comp X.snd = X.comp X.fst from X.comp_snd] at hf
        · rw [show Y.parallels.comp X.snd = X.comp X.fst from X.comp_snd] at hr
          rwa [show (Y.parallels.offset X.fst τ).re = (Y.parallels.offset X.snd τ).re from he τ hτ]
        · obtain ⟨rfl, k, hk⟩ := hs
          obtain ⟨s₀, t₀, hm, -, -, hN⟩ := hn
          have hNa : (W.turns (X.comp X.fst) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
          exact hm.2.2 ⟨rfl, k, by
            have := mul_left_cancel₀ hNa hN
            linarith⟩

end State

end Exchange

end Lasagna.CableBraid

end

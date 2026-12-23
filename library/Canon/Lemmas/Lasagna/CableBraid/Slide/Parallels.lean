/-
Parallels of a winding link with small varying offsets.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Windows
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Parallels of a winding link

Parallels of the components are given by offsets in the plane of the radius and the height, as
functions of the parameter of the component, small everywhere and slowly varying in the windows
of the crossings.  They lie over each other only at one pass of one component, where their
offsets have equal real part, or in the windows of the crossings, transversally.

## Main definitions

* `Lasagna.CableBraid.Parallels W n`: the data, with `winding`.
* `Lasagna.CableBraid.Parallels.IsSmall`: smallness with respect to windows.
* `Lasagna.CableBraid.Parallels.IsSeparated`: the condition for general position.

## Main results

* `Lasagna.CableBraid.Parallels.isGeneric_iff`: general position is `IsSeparated`.
-/

open scoped ContDiff
open Diagram Set

noncomputable section

namespace Lasagna.CableBraid

variable {m : ℕ}

/-- Parallels of the components of a winding link. -/
structure Parallels (W : Winding m) (n : ℕ) where
  /-- The component of a parallel. -/
  comp : Fin n → Fin m
  /-- The direction of a parallel along its component. -/
  dir : Fin n → ℤˣ
  /-- The offset of a parallel: its real part radial, its imaginary part vertical. -/
  offset : Fin n → ℝ → ℂ
  /-- Offsets are smooth. -/
  contDiff_offset : ∀ a, ContDiff ℝ ∞ (offset a)
  /-- Offsets are periodic. -/
  periodic_offset : ∀ a, Function.Periodic (offset a) (2 * Real.pi)
  /-- The axis is avoided. -/
  radius_pos : ∀ a τ, 0 < W.radius (comp a) τ + (offset a τ).re

namespace Parallels

variable {W : Winding m} {n : ℕ} (P : Parallels W n)

/-- The sign of a parallel. -/
def sign (a : Fin n) : ℝ := ((P.dir a : ℤ) : ℝ)

theorem sign_mul_self (a : Fin n) : P.sign a * P.sign a = 1 := by
  rcases Int.units_eq_one_or (P.dir a) with h | h <;> simp [sign, h]

theorem sign_mul_sign_mul (a : Fin n) (x : ℝ) : P.sign a * (P.sign a * x) = x := by
  rw [← mul_assoc, P.sign_mul_self, one_mul]

theorem sign_mul_turns (a : Fin n) (k : ℤ) :
    P.sign a * (k * (2 * Real.pi)) = ((P.dir a * k : ℤ) : ℝ) * (2 * Real.pi) := by
  simp [sign, mul_assoc]

theorem periodic_comp_sign {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) (a : Fin n) :
    Function.Periodic (fun t => f (P.sign a * t)) (2 * Real.pi) := fun t => by
  show f (P.sign a * (t + 2 * Real.pi)) = f (P.sign a * t)
  rw [show P.sign a * (t + 2 * Real.pi) = P.sign a * t + ((P.dir a : ℤ) : ℝ) * (2 * Real.pi) by
    rw [sign]; exact mul_add _ _ _, hf.int_mul]

/-- The winding link of the parallels. -/
def winding : Winding n where
  turns a := P.dir a * W.turns (P.comp a)
  radius a t := W.radius (P.comp a) (P.sign a * t) + (P.offset a (P.sign a * t)).re
  height a t := W.height (P.comp a) (P.sign a * t) + (P.offset a (P.sign a * t)).im
  turns_ne a := mul_ne_zero (Units.ne_zero _) (W.turns_ne _)
  radius_pos a t := P.radius_pos a _
  contDiff_radius a := ((W.contDiff_radius _).add (Complex.reCLM.contDiff.comp
    (P.contDiff_offset a))).comp (contDiff_const.mul contDiff_id)
  contDiff_height a := ((W.contDiff_height _).add (Complex.imCLM.contDiff.comp
    (P.contDiff_offset a))).comp (contDiff_const.mul contDiff_id)
  periodic_radius a := P.periodic_comp_sign (f := fun τ => W.radius (P.comp a) τ +
    (P.offset a τ).re) (fun τ => by simp only [W.periodic_radius _ τ, P.periodic_offset a τ]) a
  periodic_height a := P.periodic_comp_sign (f := fun τ => W.height (P.comp a) τ +
    (P.offset a τ).im) (fun τ => by simp only [W.periodic_height _ τ, P.periodic_offset a τ]) a

/-- Two different points of the parallels, by the parameters on their components, lie over each
other. -/
def Over (a b : Fin n) (τ υ : ℝ) : Prop :=
  W.SameFibre (P.comp a) (P.comp b) τ υ ∧
    W.radius (P.comp a) τ + (P.offset a τ).re = W.radius (P.comp b) υ + (P.offset b υ).re ∧
    ¬ SameParam a b τ υ

theorem sameParam_sign_iff (a b : Fin n) (s t : ℝ) :
    SameParam a b (P.sign a * s) (P.sign b * t) ↔ SameParam a b s t := by
  constructor <;> rintro ⟨rfl, k, hk⟩
  · refine ⟨rfl, P.dir a * k, ?_⟩
    rw [← P.sign_mul_turns, ← hk, mul_sub, P.sign_mul_sign_mul, P.sign_mul_sign_mul]
  · exact ⟨rfl, P.dir a * k, by rw [← P.sign_mul_turns, ← hk, mul_sub]⟩

theorem meets_iff (a b : Fin n) (s t : ℝ) :
    P.winding.Meets a b s t ↔ P.Over a b (P.sign a * s) (P.sign b * t) := by
  refine and_congr ?_ (and_congr Iff.rfl (not_congr (P.sameParam_sign_iff a b s t).symm))
  refine exists_congr fun k => ?_
  simp only [winding, sign, Int.cast_mul]
  constructor <;> intro h <;> linarith

theorem Over.symm {a b : Fin n} {τ υ : ℝ} (h : P.Over a b τ υ) : P.Over b a υ τ := by
  obtain ⟨⟨k, hk⟩, hr, hne⟩ := h
  exact ⟨⟨-k, by push_cast; linarith⟩, hr.symm, fun ⟨e, l, hl⟩ =>
    hne ⟨e.symm, -l, by push_cast; linarith⟩⟩

theorem slope_eq (a b : Fin n) (s t : ℝ) :
    P.winding.slope a b s t = P.sign a * P.sign b * (W.slope (P.comp a) (P.comp b)
      (P.sign a * s) (P.sign b * t) +
        (deriv (fun τ => (P.offset a τ).re) (P.sign a * s) * W.turns (P.comp b) -
          deriv (fun τ => (P.offset b τ).re) (P.sign b * t) * W.turns (P.comp a))) := by
  have hd : ∀ c x, deriv (P.winding.radius c) x = P.sign c *
      (deriv (W.radius (P.comp c)) (P.sign c * x) +
        deriv (fun τ => (P.offset c τ).re) (P.sign c * x)) := fun c x => by
    refine ((((W.contDiff_radius (P.comp c)).differentiable (by simp) _).hasDerivAt.add
      ((Complex.reCLM.contDiff.comp (P.contDiff_offset c)).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        _).hasDerivAt).comp x ((hasDerivAt_id x).const_mul (P.sign c))).deriv.trans ?_
    simp only [id_eq, Function.comp_def, Complex.reCLM_apply]
    ring
  simp only [Winding.slope, hd]
  simp only [winding, sign, Int.cast_mul]
  ring

/-- The offsets keep within half the radial gap and half the difference of heights. -/
structure IsClose (σ γ : ℝ) : Prop where
  /-- The offsets keep within half the radial gap. -/
  norm_lt : ∀ a τ, ‖P.offset a τ‖ < γ / 2
  /-- The offsets keep within half the difference of heights. -/
  norm_lt_height : ∀ a τ, ‖P.offset a τ‖ < σ / 2

/-- The parallels are small with respect to windows. -/
structure IsSmall (η σ γ : ℝ) : Prop extends P.IsClose σ γ where
  /-- In the windows the offsets vary slowly. -/
  deriv_lt : ∀ a j s₀ t₀, W.Meets (P.comp a) j s₀ t₀ → ∀ τ, |τ - s₀| ≤ η → ∀ l,
    |deriv (fun u => (P.offset a u).re) τ| * |(W.turns l : ℝ)| < σ / 2

/-- Two parallels are at the same pass of their component. -/
def SamePass (a b : Fin n) (τ υ : ℝ) : Prop :=
  SameParam (P.comp a) (P.comp b) τ υ

/-- At one pass equal real parts change at different rates, no three are equal, and none is
equal to a strand of a crossing there. -/
def IsSeparated (η : ℝ) : Prop :=
  (∀ a b τ, P.comp a = P.comp b → a ≠ b → (P.offset a τ).re = (P.offset b τ).re →
    deriv (fun u => (P.offset a u).re) τ ≠ deriv (fun u => (P.offset b u).re) τ) ∧
  (∀ a b c τ, P.comp a = P.comp b → P.comp b = P.comp c →
    (P.offset a τ).re = (P.offset b τ).re → (P.offset b τ).re = (P.offset c τ).re →
      a = b ∨ b = c ∨ a = c) ∧
  ∀ a b c τ υ, P.comp a = P.comp b → a ≠ b → (P.offset a τ).re = (P.offset b τ).re →
    P.Over a c τ υ → ¬ W.NearMeet η (P.comp a) (P.comp c) τ υ

variable {P} {η σ γ : ℝ}

theorem periodic_deriv_offset_re (a : Fin n) :
    Function.Periodic (deriv fun u => (P.offset a u).re) (2 * Real.pi) := fun t => by
  rw [← deriv_comp_add_const, show (fun x => (P.offset a (x + 2 * Real.pi)).re) =
    fun x => (P.offset a x).re from funext fun x => by rw [P.periodic_offset a x]]

/-- Points over each other are at one pass or in the windows of a crossing. -/
theorem Over.samePass_or_nearMeet (hP : P.IsClose σ γ) (hW : W.IsWindows η σ γ) {a b : Fin n}
    {τ υ : ℝ} (h : P.Over a b τ υ) :
    P.SamePass a b τ υ ∨ W.NearMeet η (P.comp a) (P.comp b) τ υ := by
  refine hW.gap _ _ _ _ h.1 ?_
  rw [show W.radius (P.comp a) τ - W.radius (P.comp b) υ =
    (P.offset b υ).re - (P.offset a τ).re by linarith [h.2.1]]
  refine (abs_sub _ _).trans_lt ?_
  linarith [Complex.abs_re_le_norm (P.offset a τ), Complex.abs_re_le_norm (P.offset b υ),
    hP.norm_lt a τ, hP.norm_lt b υ]

/-- At one pass, points over each other have offsets of equal real part. -/
theorem Over.of_samePass {a b : Fin n} {τ υ : ℝ} (h : P.Over a b τ υ) (hs : P.SamePass a b τ υ) :
    P.comp a = P.comp b ∧ a ≠ b ∧ (P.offset a τ).re = (P.offset b τ).re ∧
      ∃ k : ℤ, τ = υ + k * (2 * Real.pi) := by
  obtain ⟨e, k, hk⟩ := hs
  have hu : τ = υ + k * (2 * Real.pi) := by linarith
  refine ⟨e, fun eab => h.2.2 ⟨eab, k, hk⟩, ?_, k, hu⟩
  have := h.2.1
  rw [hu, (W.periodic_radius _).int_mul k υ, e] at this
  rw [hu, (P.periodic_offset b).int_mul k υ]
  linarith

/-- In the windows of a crossing points over each other cross transversally. -/
theorem slope_ne_zero_of_nearMeet (hP : P.IsSmall η σ γ) (hW : W.IsWindows η σ γ) {a b : Fin n}
    {s t : ℝ} (h : W.NearMeet η (P.comp a) (P.comp b) (P.sign a * s) (P.sign b * t)) :
    P.winding.slope a b s t ≠ 0 := by
  obtain ⟨s₀, t₀, hm, hs, ht, -⟩ := h
  rw [P.slope_eq]
  refine mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one (P.sign_mul_self a))
    (left_ne_zero_of_mul_eq_one (P.sign_mul_self b))) fun h0 => ?_
  have h1 := hP.deriv_lt a _ _ _ hm _ hs.le (P.comp b)
  have h2 := hP.deriv_lt b _ _ _ hm.symm _ ht.le (P.comp a)
  rw [← abs_mul] at h1 h2
  have h3 : σ ≤ |W.slope (P.comp a) (P.comp b) (P.sign a * s) (P.sign b * t)| := by
    rcases hW.slope _ _ _ _ hm _ _ hs.le ht.le with h | h
    · exact h.1.trans (le_abs_self _)
    · exact (le_neg.1 h.1).trans (neg_le_abs _)
  rw [eq_neg_of_add_eq_zero_left h0, abs_neg] at h3
  exact absurd (h3.trans (abs_sub _ _)) (by linarith)

/-- Close parallels with different offsets at one pass form a link. -/
theorem isEmbedded (hP : P.IsClose σ γ) (hW : W.IsWindows η σ γ)
    (h : ∀ a b τ, P.comp a = P.comp b → a ≠ b → P.offset a τ ≠ P.offset b τ) :
    P.winding.IsEmbedded := by
  intro a b s t hm hh
  have ho := (P.meets_iff a b s t).1 hm
  simp only [winding] at hh
  generalize P.sign a * s = τ at ho hh
  generalize P.sign b * t = υ at ho hh
  rcases ho.samePass_or_nearMeet hP hW with hs | ⟨s₀, t₀, hm₀, hs, ht, -⟩
  · obtain ⟨e, hne, he, k, hk⟩ := ho.of_samePass hs
    refine h a b τ e hne (Complex.ext he ?_)
    rw [hk, e, (W.periodic_height _).int_mul k] at hh
    rw [hk, (P.periodic_offset b).int_mul k]
    linarith
  · have hd : |W.height (P.comp a) τ - W.height (P.comp b) υ| < σ := by
      rw [show W.height (P.comp a) τ - W.height (P.comp b) υ =
        (P.offset b υ).im - (P.offset a τ).im by linarith]
      refine (abs_sub _ _).trans_lt ?_
      linarith [Complex.abs_im_le_norm (P.offset a τ), Complex.abs_im_le_norm (P.offset b υ),
        hP.norm_lt_height a τ, hP.norm_lt_height b υ]
    rcases hW.height _ _ _ _ hm₀ τ υ hs.le ht.le with h1 | h1
    · linarith [(abs_lt.1 hd).2, h1.1]
    · exact (abs_lt.1 hd).1.not_ge h1.1

/-- Where two small parallels over each other are tangent they are at one pass, with equal
radial offsets changing at one rate. -/
theorem exists_samePass_of_slope_eq_zero (hP : P.IsSmall η σ γ) (hW : W.IsWindows η σ γ)
    {a b : Fin n} {s t : ℝ} (hm : P.winding.Meets a b s t) (h0 : P.winding.slope a b s t = 0) :
    P.comp a = P.comp b ∧ a ≠ b ∧ ∃ k : ℤ, P.sign a * s = P.sign b * t + k * (2 * Real.pi) ∧
      (P.offset a (P.sign b * t)).re = (P.offset b (P.sign b * t)).re ∧
      deriv (fun u => (P.offset a u).re) (P.sign b * t) =
        deriv (fun u => (P.offset b u).re) (P.sign b * t) := by
  have ho := (P.meets_iff a b s t).1 hm
  rcases ho.samePass_or_nearMeet hP.toIsClose hW with hs | hn
  · obtain ⟨e, hne, he, k, hk⟩ := ho.of_samePass hs
    rw [hk, (P.periodic_offset a).int_mul k, (P.periodic_offset b).int_mul k] at he
    refine ⟨e, hne, k, hk, he, ?_⟩
    rw [P.slope_eq, mul_eq_zero, or_iff_right (mul_ne_zero
      (left_ne_zero_of_mul_eq_one (P.sign_mul_self a))
      (left_ne_zero_of_mul_eq_one (P.sign_mul_self b))), hk,
      periodic_deriv_offset_re a |>.int_mul k, Winding.slope,
      (Winding.periodic_deriv_radius (W := W) _).int_mul k, e, sub_self, zero_add, ← sub_mul,
      mul_eq_zero, sub_eq_zero] at h0
    exact h0.resolve_right (Int.cast_ne_zero.2 (W.turns_ne _))
  · exact absurd h0 (slope_ne_zero_of_nearMeet hP hW hn)

/-- Of three points of close parallels over one another two are at one pass. -/
theorem Over.triple_cases (hP : P.IsClose σ γ) (hW : W.IsWindows η σ γ) {a b c : Fin n}
    {τ υ ξ : ℝ} (ho : P.Over a b τ υ) (ho' : P.Over b c υ ξ) (hne : ¬ SameParam a c τ ξ) :
    (P.SamePass a b τ υ ∧ P.SamePass b c υ ξ) ∨
      (P.SamePass a b τ υ ∧ W.NearMeet η (P.comp b) (P.comp c) υ ξ) ∨
      (W.NearMeet η (P.comp a) (P.comp b) τ υ ∧ P.SamePass b c υ ξ) ∨
      P.Over a c τ ξ ∧ P.SamePass a c τ ξ ∧ W.NearMeet η (P.comp a) (P.comp b) τ υ := by
  rcases ho.samePass_or_nearMeet hP hW with hs | hn <;>
    rcases ho'.samePass_or_nearMeet hP hW with hs' | hn'
  · exact Or.inl ⟨hs, hs'⟩
  · exact Or.inr (Or.inl ⟨hs, hn'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hn, hs'⟩))
  · refine Or.inr (Or.inr (Or.inr ?_))
    obtain ⟨s₀, t₀, hm, h1, h2, -⟩ := hn
    obtain ⟨t₁, u₁, hm', h3, h4, -⟩ := id hn'
    obtain ⟨-, eac, k, hk⟩ := hW.unique _ _ _ t₀ s₀ t₁ u₁ hm.symm hm' (by
      rw [show t₀ - t₁ = (υ - t₁) - (υ - t₀) by ring]
      linarith [abs_sub (υ - t₁) (υ - t₀), hW.width_pos])
    have hfib : W.SameFibre (P.comp a) (P.comp a) τ (ξ + k * (2 * Real.pi)) := by
      obtain ⟨p, hp⟩ := ho.1
      obtain ⟨q, hq⟩ := ho'.1
      refine ⟨p + q - W.turns (P.comp a) * k, ?_⟩
      rw [← eac] at hq
      push_cast
      linarith
    have hτ : τ = ξ + k * (2 * Real.pi) := hfib.eq (by
      have : |τ - (ξ + k * (2 * Real.pi))| ≤ 2 * η := by
        rw [show τ - (ξ + k * (2 * Real.pi)) = (τ - s₀) - (ξ - u₁) by linarith]
        linarith [abs_sub (τ - s₀) (ξ - u₁)]
      nlinarith [hW.turns_mul_lt (P.comp a), abs_nonneg (W.turns (P.comp a) : ℝ), Real.pi_pos])
    obtain ⟨p, hp⟩ := ho.1
    obtain ⟨q, hq⟩ := ho'.1
    exact ⟨⟨⟨p + q, by push_cast; linarith⟩, ho.2.1.trans ho'.2.1, hne⟩,
      ⟨eac, k, sub_eq_iff_eq_add'.2 hτ⟩, s₀, t₀, hm, h1, h2,
      W.turns_sub_eq ho.1 hm.1 hW.turns_mul_lt
          ((le_add_of_le_of_nonneg h1.le hW.width_pos.le).trans_eq (two_mul _).symm)
        ((le_add_of_le_of_nonneg h2.le hW.width_pos.le).trans_eq (two_mul _).symm)⟩

/-- **General position of small parallels.** -/
theorem isGeneric_iff (hP : P.IsSmall η σ γ) (hW : W.IsWindows η σ γ) :
    P.winding.IsGeneric ↔ P.IsSeparated η := by
  have hlift : ∀ {a b : Fin n} {τ υ : ℝ}, P.Over a b τ υ →
      P.winding.Meets a b (P.sign a * τ) (P.sign b * υ) := fun h => by
    rw [meets_iff, sign_mul_sign_mul, sign_mul_sign_mul]; exact h
  have hsame : ∀ {a b : Fin n} {τ : ℝ}, P.comp a = P.comp b → a ≠ b →
      (P.offset a τ).re = (P.offset b τ).re → P.Over a b τ τ := fun {a b τ} e hne he =>
    ⟨⟨0, by rw [e]; simp⟩, by rw [e, he], fun h => hne h.1⟩
  constructor
  · rintro ⟨ht, h3⟩
    refine ⟨fun a b τ e hne he hd => ?_, fun a b c τ e e' he he' => ?_,
      fun a b c τ υ e hne he ho hn => ?_⟩
    · refine ht a b _ _ (hlift (hsame e hne he)) ?_
      rw [P.slope_eq, sign_mul_sign_mul, sign_mul_sign_mul, e, hd]
      simp [Winding.slope]
    · by_contra! h
      exact h.2.2 (h3 a b c _ _ _ (hlift (hsame e h.1 he)) (hlift (hsame e' h.2.1 he'))).1
    · have hb := hlift (hsame e.symm hne.symm he.symm)
      have hbc := h3 b a c _ _ _ hb (hlift ho)
      rw [← P.sameParam_sign_iff, sign_mul_sign_mul, sign_mul_sign_mul] at hbc
      obtain ⟨rfl, k, hk⟩ := hbc
      obtain ⟨s₀, t₀, hm, hs, ht', hN⟩ := hn
      rw [← e] at hm hN
      have hNa : (W.turns (P.comp a) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne _)
      refine hm.2.2 ⟨rfl, k, ?_⟩
      linarith [mul_left_cancel₀ hNa hN]
  · intro hsep
    refine ⟨fun a b s t h h0 => ?_, fun a b c s t u h h' => ?_⟩
    · obtain ⟨e, hne, -, -, he, hd⟩ := exists_samePass_of_slope_eq_zero hP hW h h0
      exact hsep.1 a b _ e hne he hd
    · rw [← P.sameParam_sign_iff]
      have ho := (P.meets_iff a b s t).1 h
      have ho' := (P.meets_iff b c t u).1 h'
      clear h h'
      generalize P.sign a * s = τ at ho ⊢
      generalize P.sign b * t = υ at ho ho'
      generalize P.sign c * u = ξ at ho' ⊢
      by_contra hne
      rcases ho.triple_cases hP.toIsClose hW ho' hne with
        ⟨hs, hs'⟩ | ⟨hs, hn⟩ | ⟨hn, hs⟩ | ⟨ho'', hs, hn⟩
      · obtain ⟨e, hab, he, k, hk⟩ := ho.of_samePass hs
        obtain ⟨e', hbc, he', l, hl⟩ := ho'.of_samePass hs'
        rcases hsep.2.1 a b c τ e e' he (by
          rw [hk, (P.periodic_offset b).int_mul k, (P.periodic_offset c).int_mul k]; exact he')
          with h | h | h
        · exact hab h
        · exact hbc h
        · exact hne ⟨h, k + l, by push_cast; linarith⟩
      · obtain ⟨e, hab, he, k, hk⟩ := ho.of_samePass hs
        refine hsep.2.2 b a c υ ξ e.symm hab.symm ?_ ho' hn
        rw [hk, (P.periodic_offset a).int_mul k, (P.periodic_offset b).int_mul k] at he
        exact he.symm
      · obtain ⟨e, hbc, he, -⟩ := ho'.of_samePass hs
        obtain ⟨s₀, t₀, hm, h1, h2, h3⟩ := hn
        exact hsep.2.2 b c a υ τ e hbc he ho.symm ⟨t₀, s₀, hm.symm, h2, h1, h3.symm⟩
      · obtain ⟨e, hac, he, -⟩ := ho''.of_samePass hs
        exact hsep.2.2 a c b τ υ e hac he ho hn

end Parallels

end Lasagna.CableBraid

end

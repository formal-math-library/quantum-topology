/-
The formal Poincare lemma in one variable, with nilpotent changes of centre.
-/
import Mathlib.Algebra.Module.Pi
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The formal Poincaré lemma on a line

For a module `M` over a `ℚ`-algebra `B` a sequence `f : ℕ → M` is the series `∑ f i eⁱ`, the
sections over the formal neighbourhood of a point `t` of a smooth curve with coordinate `e` at `t`.
The derivative is surjective with the constants as kernel, and the change of centre by a nilpotent
`δ`, the operator `exp (δ d/de)`, commutes with it and fixes constants. So on each point of the
de Rham prestack of the line the coefficients are resolved by series and their derivatives; this
reduces the cohomology of the de Rham prestack of the line and of the punctured line to their de
Rham complexes.

## Main definitions

* `LanglandsStatement.FormalLine.deriv`, `LanglandsStatement.FormalLine.recentre`

## Main results

* `LanglandsStatement.FormalLine.surjective_deriv`, `LanglandsStatement.FormalLine.ker_deriv`
* `LanglandsStatement.FormalLine.recentre_add`, `LanglandsStatement.FormalLine.recentre_apply`
-/

noncomputable section

namespace LanglandsStatement.FormalLine

open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open Finset
open scoped Nat

variable (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M]

/-- The derivative of a series. -/
def deriv : Module.End B (ℕ → M) where
  toFun f i := (i + 1) • f (i + 1)
  map_add' f g := funext fun i => by simp
  map_smul' c f := funext fun i => by simp [smul_comm (i + 1) c]

/-- The constant series. -/
def const : M →ₗ[B] (ℕ → M) where
  toFun m i := if i = 0 then m else 0
  map_add' m n := funext fun i => by by_cases h : i = 0 <;> simp [h]
  map_smul' c m := funext fun i => by by_cases h : i = 0 <;> simp [h]

variable {B M}

/-- The coefficients of the derivative. -/
@[simp]
theorem deriv_apply (f : ℕ → M) (i : ℕ) : deriv B M f i = (i + 1) • f (i + 1) := rfl

/-- The coefficients of the iterated derivative. -/
theorem deriv_pow_apply (j : ℕ) (f : ℕ → M) (i : ℕ) :
    (deriv B M ^ j) f i = (i + j).descFactorial j • f (i + j) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [_root_.pow_succ, Module.End.mul_apply, ih, deriv_apply, smul_smul, mul_comm,
      ← add_assoc, Nat.succ_descFactorial_succ]

/-- Constants are killed by the derivative. -/
@[simp]
theorem deriv_const (m : M) : deriv B M (const B M m) = 0 := by
  funext i
  simp [const]

/-- The constant series are injective. -/
theorem injective_const : Function.Injective (const B M) := fun m n h => by
  simpa [const] using congrFun h 0

variable [Module ℚ M]

/-- Every series is a derivative. -/
theorem surjective_deriv : Function.Surjective (deriv B M) := fun g =>
  ⟨fun i => if i = 0 then 0 else (i : ℚ)⁻¹ • g (i - 1), funext fun i => by
    rw [deriv_apply, if_neg i.succ_ne_zero, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 i.succ_ne_zero), one_smul]⟩

/-- Only constants have derivative zero. -/
theorem ker_deriv : LinearMap.ker (deriv B M) = LinearMap.range (const B M) := by
  apply le_antisymm
  · intro f hf
    refine ⟨f 0, funext fun i => ?_⟩
    rcases i with _ | i
    · simp [const]
    · have h := congrFun (LinearMap.mem_ker.1 hf) i
      rw [deriv_apply, Pi.zero_apply, ← Nat.cast_smul_eq_nsmul ℚ] at h
      simpa [const] using
        ((smul_eq_zero_iff_right (Nat.cast_ne_zero.2 i.succ_ne_zero : ((i + 1 : ℕ) : ℚ) ≠ 0)).1 h).symm
  · rintro _ ⟨m, rfl⟩
    simp

omit [Module ℚ M] in
/-- A nilpotent multiple of the derivative is nilpotent. -/
theorem isNilpotent_smul_deriv {δ : B} (hδ : IsNilpotent δ) : IsNilpotent (δ • deriv B M) := by
  obtain ⟨n, hn⟩ := hδ
  exact ⟨n, by rw [smul_pow, hn, zero_smul]⟩

variable (B M) in
/-- The change of centre by `δ`. -/
def recentre (δ : B) : Module.End B (ℕ → M) :=
  exp (δ • deriv B M)

/-- The change of centre by zero. -/
@[simp]
theorem recentre_zero : recentre B M 0 = 1 := by simp [recentre]

/-- Changes of centre compose. -/
theorem recentre_add {δ ε : B} (hδ : IsNilpotent δ) (hε : IsNilpotent ε) :
    recentre B M (δ + ε) = recentre B M δ * recentre B M ε := by
  rw [recentre, add_smul, exp_add_of_commute
    ((Commute.refl (deriv B M)).smul_left δ |>.smul_right ε) (isNilpotent_smul_deriv hδ)
    (isNilpotent_smul_deriv hε)]
  rfl

/-- Changes of centre commute with the derivative. -/
theorem deriv_recentre {δ : B} (hδ : IsNilpotent δ) (f : ℕ → M) :
    deriv B M (recentre B M δ f) = recentre B M δ (deriv B M f) := by
  obtain ⟨n, hn⟩ := isNilpotent_smul_deriv (M := M) hδ
  have h : Commute (deriv B M) (recentre B M δ) := by
    rw [recentre, exp_eq_sum hn]
    exact Commute.sum_right _ _ _ fun i _ =>
      (((Commute.refl (deriv B M)).smul_right δ).pow_right i).smul_right _
  exact LinearMap.congr_fun h f

/-- The coefficients of a change of centre are the Taylor coefficients. -/
theorem recentre_apply {δ : B} {n : ℕ} (hn : δ ^ n = 0) (f : ℕ → M) (i : ℕ) :
    recentre B M δ f i = ∑ j ∈ range n, (i + j).choose j • δ ^ j • f (i + j) := by
  have hn' : (δ • deriv B M) ^ n = 0 := by rw [smul_pow, hn, zero_smul]
  rw [recentre, exp_eq_sum hn', LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
    deriv_pow_apply, Nat.descFactorial_eq_factorial_mul_choose, smul_comm (δ ^ j),
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), one_mul, Nat.cast_smul_eq_nsmul]

/-- Semilinear maps commute with changes of centre. -/
theorem map_recentre {B' M' : Type*} [CommRing B'] [AddCommGroup M'] [Module B' M'] [Module ℚ M']
    (φ : B →+* B') (g : M →+ M') (hg : ∀ (b : B) (m : M), g (b • m) = φ b • g m) {δ : B}
    (hδ : IsNilpotent δ) (f : ℕ → M) (i : ℕ) :
    g (recentre B M δ f i) = recentre B' M' (φ δ) (fun j => g (f j)) i := by
  obtain ⟨n, hn⟩ := hδ
  rw [recentre_apply hn, recentre_apply (δ := φ δ) (n := n) (by rw [← map_pow, hn, map_zero]),
    map_sum]
  exact sum_congr rfl fun j _ => by rw [map_nsmul, hg, map_pow]

/-- A series with derivative zero is the constant of its first coefficient. -/
theorem eq_const_of_deriv_eq_zero (f : ℕ → M) (h : deriv B M f = 0) : f = const B M (f 0) := by
  obtain ⟨m, rfl⟩ := LinearMap.mem_range.1 (ker_deriv.le (LinearMap.mem_ker.2 h))
  exact congrArg (const B M) (show m = if 0 = 0 then m else 0 from (if_pos rfl).symm)

/-- Constants are unchanged. -/
@[simp]
theorem recentre_const {δ : B} (hδ : IsNilpotent δ) (m : M) :
    recentre B M δ (const B M m) = const B M m := by
  obtain ⟨n, hn⟩ := hδ
  funext i
  rw [recentre_apply (pow_eq_zero_of_le (n.le_add_right 1) hn), sum_range_succ']
  simp [const]

end LanglandsStatement.FormalLine

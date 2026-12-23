/-
Invariant means of bounded complex functions from averages of bounded real functions.
-/
import Canon.Published2.InvariantMean
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Invariant means from averages of real functions

An average of the bounded real functions on a group that is additive, bounded by the bounds of the
functions and unchanged by translations extends to the bounded complex functions: the real and
the imaginary part are averaged separately.

## Main results

* `Published2.IsInvariantMean.norm_map_le`: an invariant mean is bounded by the supremum norm.
* `Published2.IsAmenable.of_real`: an average of the real functions makes the group amenable.
-/

open scoped ENNReal lp ComplexOrder

namespace Published2

variable {Γ : Type*} [Group Γ]

/-- A bounded complex function, as an element of the space of bounded functions. -/
def boundedFunction {α : Type*} (f : α → ℂ) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) : ℓ^∞(α, ℂ) :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact h x⟩⟩

@[simp]
theorem boundedFunction_apply {α : Type*} (f : α → ℂ) (C : ℝ) (h : ∀ x, ‖f x‖ ≤ C) (x : α) :
    boundedFunction f C h x = f x :=
  rfl

/-- The values of a bounded function are bounded by its norm. -/
theorem norm_apply_le {α : Type*} (f : ℓ^∞(α, ℂ)) (x : α) : ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f x

namespace IsInvariantMean

variable {m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ}

/-- An invariant mean of a function with real values between `a` and `b` is a real number between
`a` and `b`. -/
theorem mem_Icc (hm : IsInvariantMean m) {f : ℓ^∞(Γ, ℂ)} {a b : ℝ}
    (hf : ∀ x, (a : ℂ) ≤ f x ∧ f x ≤ b) : (a : ℂ) ≤ m f ∧ m f ≤ b := by
  have h (c : ℝ) : m ((c : ℂ) • 1) = c := by rw [map_smul, hm.map_one, smul_eq_mul, mul_one]
  constructor
  · have := hm.nonneg (f - (a : ℂ) • 1) fun x => by
      change 0 ≤ f x - (a : ℂ) * 1
      rw [mul_one, sub_nonneg]
      exact (hf x).1
    rwa [map_sub, h, sub_nonneg] at this
  · have := hm.nonneg ((b : ℂ) • 1 - f) fun x => by
      change 0 ≤ (b : ℂ) * 1 - f x
      rw [mul_one, sub_nonneg]
      exact (hf x).2
    rwa [map_sub, h, sub_nonneg] at this

/-- An invariant mean is bounded by the supremum norm. -/
theorem norm_map_le (hm : IsInvariantMean m) (f : ℓ^∞(Γ, ℂ)) : ‖m f‖ ≤ ‖f‖ := by
  -- turn the value to the positive real axis
  obtain ⟨c, hc, hcm⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * m f = ‖m f‖ := by
    rcases eq_or_ne (m f) 0 with h | h
    · exact ⟨1, by simp, by simp [h]⟩
    · refine ⟨(‖m f‖ : ℂ) / m f, by simp [h], by field_simp⟩
  -- split the turned function into its real and imaginary parts
  have hb (x : Γ) : ‖c * f x‖ ≤ ‖f‖ := by
    rw [norm_mul, hc, one_mul]
    exact norm_apply_le f x
  let r : ℓ^∞(Γ, ℂ) := boundedFunction (fun x => ((c * f x).re : ℂ)) ‖f‖ fun x => by
    rw [Complex.norm_real]
    exact (Complex.abs_re_le_norm _).trans (hb x)
  let i : ℓ^∞(Γ, ℂ) := boundedFunction (fun x => ((c * f x).im : ℂ)) ‖f‖ fun x => by
    rw [Complex.norm_real]
    exact (Complex.abs_im_le_norm _).trans (hb x)
  have hri : c • f = r + Complex.I • i := by
    ext x
    change c * f x = ((c * f x).re : ℂ) + Complex.I * ((c * f x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hr := hm.mem_Icc (f := r) (a := -‖f‖) (b := ‖f‖) fun x => by
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans (hb x))
    exact ⟨Complex.real_le_real.2 this.1, Complex.real_le_real.2 this.2⟩
  have hi := hm.mem_Icc (f := i) (a := -‖f‖) (b := ‖f‖) fun x => by
    have := abs_le.1 ((Complex.abs_im_le_norm _).trans (hb x))
    exact ⟨Complex.real_le_real.2 this.1, Complex.real_le_real.2 this.2⟩
  have him : (m i).im = 0 := (Complex.le_def.1 hi.2).2
  have key : (‖m f‖ : ℂ) = m r + Complex.I * m i := by
    rw [← hcm, ← smul_eq_mul, ← map_smul, hri, map_add, map_smul, smul_eq_mul]
  have := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.add_re, Complex.I_mul_re, him, neg_zero, add_zero] at this
  rw [this]
  simpa using (Complex.le_def.1 hr.2).1

end IsInvariantMean

/-- An average of the bounded real functions on a group that is additive, bounded by the bounds of
the functions, the identity on constants and unchanged by left translations makes the group
amenable. -/
theorem IsAmenable.of_real (L : (Γ → ℝ) → ℝ) (hbound : ∀ x C, (∀ a, |x a| ≤ C) → |L x| ≤ C)
    (hconst : ∀ c : ℝ, L (fun _ => c) = c)
    (hadd : ∀ x y : Γ → ℝ, (∃ C, ∀ a, |x a| ≤ C) → (∃ C, ∀ a, |y a| ≤ C) →
      L (fun a => x a + y a) = L x + L y)
    (htranslate : ∀ (g : Γ) (x : Γ → ℝ), (∃ C, ∀ a, |x a| ≤ C) → L (fun a => x (g * a)) = L x) :
    IsAmenable Γ := by
  -- the average is homogeneous
  have hsmul (c : ℝ) (x : Γ → ℝ) (hx : ∃ C, ∀ a, |x a| ≤ C) :
      L (fun a => c * x a) = c * L x := by
    obtain ⟨C, hC⟩ := hx
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1)
    have hbd (c : ℝ) : ∀ a, |c * x a| ≤ |c| * C := fun a => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg c)
    let φ : ℝ →+ ℝ := AddMonoidHom.mk' (fun c => L fun a => c * x a) fun c d => by
      rw [← hadd _ _ ⟨_, hbd c⟩ ⟨_, hbd d⟩]
      simp only [add_mul]
    have hφ : Continuous φ := AddMonoidHomClass.continuous_of_bound φ C fun c => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact hbound _ _ (hbd c)
    have := map_real_smul φ hφ c 1
    simpa [φ] using this
  have hre (f : ℓ^∞(Γ, ℂ)) : ∃ C, ∀ a, |(f a).re| ≤ C :=
    ⟨‖f‖, fun a => (Complex.abs_re_le_norm _).trans (norm_apply_le f a)⟩
  have him (f : ℓ^∞(Γ, ℂ)) : ∃ C, ∀ a, |(f a).im| ≤ C :=
    ⟨‖f‖, fun a => (Complex.abs_im_le_norm _).trans (norm_apply_le f a)⟩
  let m : ℓ^∞(Γ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun f := L (fun a => (f a).re) + L (fun a => (f a).im) * Complex.I
      map_add' f g := by
        have h1 := hadd _ _ (hre f) (hre g)
        have h2 := hadd _ _ (him f) (him g)
        change ((L fun a => (f a + g a).re : ℝ) : ℂ) + (L fun a => (f a + g a).im : ℝ) * _ = _
        simp only [Complex.add_re, Complex.add_im, h1, h2, Complex.ofReal_add]
        ring
      map_smul' c f := by
        have hbd (d : ℝ) {x : Γ → ℝ} (hx : ∃ C, ∀ a, |x a| ≤ C) : ∃ C, ∀ a, |d * x a| ≤ C := by
          obtain ⟨C, hC⟩ := hx
          refine ⟨|d| * C, fun a => ?_⟩
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg d)
        have h1 := hadd _ _ (hbd c.re (hre f)) (hbd (-c.im) (him f))
        have h2 := hadd _ _ (hbd c.re (him f)) (hbd c.im (hre f))
        rw [hsmul _ _ (hre f), hsmul _ _ (him f)] at h1
        rw [hsmul _ _ (him f), hsmul _ _ (hre f)] at h2
        change ((L fun a => (c * f a).re : ℝ) : ℂ) + (L fun a => (c * f a).im : ℝ) * _ = c * (_ + _)
        simp only [Complex.mul_re, Complex.mul_im, sub_eq_add_neg, ← neg_mul, h1, h2]
        conv_rhs => rw [← Complex.re_add_im c]
        push_cast
        linear_combination (c.im * (L fun a => (f a).im) : ℂ) * (-Complex.I_sq) }
  refine ⟨m, ⟨fun f hf => ?_, ?_, fun g f f' hff' => ?_⟩⟩
  · have h0 (x : Γ) : 0 ≤ (f x).re ∧ (f x).im = 0 :=
      ⟨(Complex.le_def.1 (hf x)).1, (Complex.le_def.1 (hf x)).2.symm⟩
    have h1 : L (fun a => (f a).im) = 0 := by
      simp only [(h0 _).2]
      exact hconst 0
    have h2 : 0 ≤ L (fun a => (f a).re) := by
      have h3 : |L fun a => (f a).re + -(‖f‖ / 2)| ≤ ‖f‖ / 2 := hbound _ _ fun a => by
        have := (Complex.re_le_norm (f a)).trans (norm_apply_le f a)
        have := (h0 a).1
        rw [abs_le]
        constructor <;> linarith
      rw [hadd _ _ (hre f) ⟨|-(‖f‖ / 2)|, fun _ => le_rfl⟩, hconst] at h3
      linarith [(abs_le.1 h3).1]
    change (0 : ℂ) ≤ (L fun a => (f a).re : ℝ) + (L fun a => (f a).im : ℝ) * Complex.I
    rw [h1, Complex.ofReal_zero, zero_mul, add_zero]
    exact Complex.zero_le_real.2 h2
  · change ((L fun _ => (1 : ℂ).re : ℝ) : ℂ) + (L fun _ => (1 : ℂ).im : ℝ) * Complex.I = 1
    rw [hconst, hconst]
    simp
  · have h1 := htranslate g _ (hre f)
    have h2 := htranslate g _ (him f)
    change ((L fun a => (f' a).re : ℝ) : ℂ) + (L fun a => (f' a).im : ℝ) * _ =
      (L fun a => (f a).re : ℝ) + (L fun a => (f a).im : ℝ) * _
    simp only [hff', h1, h2]

end Published2

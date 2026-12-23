/-
Even smooth functions of a real variable are smooth functions of its square.
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.Analysis.SmoothDivision
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Even smooth functions

## Main results

* `Published3.exists_contDiff_comp_sq`: near the origin an even smooth function is a smooth function
  of the square (Whitney).
* `Published3.exists_contDiff_eq_add_mul`: near the origin a smooth function is the sum of an even
  and an odd one, both given by smooth functions of the square.
-/

open Set Filter
open scoped ContDiff Topology

namespace Published3

/-- The quotient of the derivative of an even smooth function by the variable is even and smooth. -/
theorem exists_deriv_eq_mul_of_even {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ x, h (-x) = h x) ∧ ∀ x, deriv f x = x * h x := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have ho : ∀ x, deriv f (-x) = -deriv f x := fun x => by
    have h1 : f = fun x => f (-x) := funext fun x => (he x).symm
    conv_rhs => rw [h1]
    rw [deriv_comp_neg, neg_neg]
  have h0 : deriv f 0 = 0 := by
    have h1 := ho 0
    rw [neg_zero] at h1
    linarith
  have h1 : ∀ x, x * SmoothDivision.hadamard (deriv f) 0 x = deriv f x := fun x => by
    have h := SmoothDivision.sub_mul_hadamard hd 0 x
    rwa [sub_zero, h0, sub_zero] at h
  refine ⟨_, SmoothDivision.contDiff_hadamard hd 0, fun x => ?_, fun x => (h1 x).symm⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  · have h2 := h1 (-x)
    rw [ho, ← h1 x, neg_mul, neg_inj] at h2
    exact mul_left_cancel₀ hx h2

/-- The function of the square belonging to an even smooth function is smooth up to the origin. -/
theorem contDiffOn_comp_sqrt (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) :
    ContDiffOn ℝ n (fun t => f √t) (Ici 0) := by
  induction n generalizing f with
  | zero => exact contDiffOn_zero.2 (hf.continuous.comp Real.continuous_sqrt).continuousOn
  | succ n ih =>
    obtain ⟨h, hh, hhe, hfh⟩ := exists_deriv_eq_mul_of_even hf he
    have hpos : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => f √t) (h √t / 2) t := fun t ht => by
      have h1 := (hf.differentiable (by simp) √t).hasDerivAt.comp t
        (Real.hasDerivAt_sqrt (ne_of_gt ht))
      have h2 : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      have h3 : deriv f √t * (1 / (2 * √t)) = h √t / 2 := by
        rw [hfh]
        field_simp
      rwa [h3] at h1
    have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => f √t) (h √t / 2) (Ici 0) t := by
      intro t ht
      rcases eq_or_lt_of_le (α := ℝ) ht with rfl | ht
      · refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
          (fun t ht => (hpos t ht).differentiableAt.differentiableWithinAt)
          (hf.continuous.comp Real.continuous_sqrt).continuousWithinAt self_mem_nhdsWithin ?_
        have h1 : Tendsto (fun t => h √t / 2) (𝓝[>] 0) (𝓝 (h √0 / 2)) :=
          (((hh.continuous.comp Real.continuous_sqrt).div_const 2).tendsto 0).mono_left
            nhdsWithin_le_nhds
        exact h1.congr' (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).deriv.symm)
      · exact (hpos t ht).hasDerivWithinAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht => (hder t ht).differentiableWithinAt, fun h => absurd h (by simp), ?_⟩
    exact ((ih hh hhe).div_const 2).congr fun t ht =>
      (hder t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- **Whitney's theorem on even functions**: near the origin an even smooth function is a smooth
function of the square. -/
theorem exists_contDiff_comp_sq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (he : ∀ x, f (-x) = f x) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ∀ x, |x| ≤ 1 → f x = A (x ^ 2) := by
  have h1 : ContDiffOn ℝ ∞ (fun t => f √t) (Icc 0 1) :=
    contDiffOn_infty.2 fun n => (contDiffOn_comp_sqrt n hf he).mono Icc_subset_Ici_self
  obtain ⟨A, hA, hAf⟩ := Skein.KRel.exists_contDiff_extension_Icc one_pos h1
  refine ⟨A, hA, fun x hx => ?_⟩
  rw [hAf _ ⟨sq_nonneg x, by rwa [sq_le_one_iff_abs_le_one]⟩, Real.sqrt_sq_eq_abs]
  rcases abs_choice x with h | h <;> rw [h]
  exact (he x).symm

/-- Near the origin a smooth function is the sum of an even and an odd one, both given by smooth
functions of the square. -/
theorem exists_contDiff_eq_add_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ A B : ℝ → ℝ, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      ∀ x, |x| ≤ 1 → f x = A (x ^ 2) + x * B (x ^ 2) := by
  have hn : ContDiff ℝ ∞ fun x => f (-x) := hf.comp contDiff_neg
  obtain ⟨A, hA, hAf⟩ := exists_contDiff_comp_sq (f := fun x => (f x + f (-x)) / 2)
    ((hf.add hn).div_const 2) fun x => by rw [neg_neg, add_comm]
  -- the odd part is the variable times an even function
  have ho : ContDiff ℝ ∞ fun x => (f x - f (-x)) / 2 := (hf.sub hn).div_const 2
  have h1 : ∀ x, x * SmoothDivision.hadamard (fun x => (f x - f (-x)) / 2) 0 x =
      (f x - f (-x)) / 2 := fun x => by
    simpa using SmoothDivision.sub_mul_hadamard ho 0 x
  obtain ⟨B, hB, hBf⟩ := exists_contDiff_comp_sq (SmoothDivision.contDiff_hadamard ho 0)
    fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · rw [neg_zero]
      · refine mul_left_cancel₀ hx ?_
        rw [h1 x, ← neg_inj, ← neg_mul, h1 (-x), neg_neg]
        ring
  refine ⟨A, B, hA, hB, fun x hx => ?_⟩
  rw [← hAf x hx, ← hBf x hx, h1 x]
  ring

end Published3

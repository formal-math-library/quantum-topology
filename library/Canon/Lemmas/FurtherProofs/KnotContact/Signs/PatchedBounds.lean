/-
Patched maps are near the map wherever the pieces are.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Patched
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Bounds for patched maps

Where other maps are put in the place of a map, the result is as near to the map as these are, also
with its derivative at the scale of the distance to the points.

## Main results

* `KnotContact.norm_patched_sub_le`: the values.
* `KnotContact.exists_deriv_patched_sub_le`: the derivative of a patched function of the real line.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The derivative of the transition function is bounded, and zero outside the unit interval. -/
private theorem exists_deriv_smoothTransition_le : ∃ S : ℝ, 0 ≤ S ∧ ∀ x,
    |deriv Real.smoothTransition x| ≤ S ∧ (x ≤ 0 ∨ 1 ≤ x → deriv Real.smoothTransition x = 0) := by
  have h0 {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) : deriv Real.smoothTransition x = 0 := by
    rcases hx with hx | hx
    · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.zero_of_nonpos hx]
      exact Real.smoothTransition.nonneg y
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
      rw [Real.smoothTransition.one_of_one_le hx]
      exact Real.smoothTransition.le_one y
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv le_rfl (n := 1)).continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨S, hS0, fun x => ⟨?_, h0⟩⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact hS x hx
  · rw [h0, abs_zero]
    · exact hS0
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      exact hx.imp le_of_lt le_of_lt

variable {ι X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Where the pieces that are seen are near the map, the patched map is near it. -/
theorem norm_patched_sub_le [Fintype ι] [NormedAddCommGroup X] {f g : X → V} {x : ι → X}
    {F : ι → X → V} {κ : ι → ℝ} {r η d : ℝ} {s : X} (hκ : ∀ i, 0 < κ i) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (h : ∀ i, ‖s - x i‖ < 2 * κ i → d * ‖F i s - f s‖ ≤ η)
    (htop : 1 < 2 * ‖s‖ * r → d * ‖g s - f s‖ ≤ η) :
    d * ‖patched f x F g κ r s - f s‖ ≤ (Fintype.card ι + 1) * η := by
  have key {u : ℝ} {v : V} (hv : 0 < u → d * ‖v‖ ≤ η) :
      d * ‖Real.smoothTransition u • v‖ ≤ η := by
    rcases le_or_gt u 0 with hu | hu
    · rwa [Real.smoothTransition.zero_of_nonpos hu, zero_smul, norm_zero, mul_zero]
    · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg u)]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one u)) hd).trans (hv hu)
  rw [patched, add_assoc, add_sub_cancel_left]
  calc _ ≤ ∑ i, d * ‖Real.smoothTransition (2 - ‖s - x i‖ / κ i) • (F i s - f s)‖ +
        d * ‖Real.smoothTransition (2 * ‖s‖ * r - 1) • (g s - f s)‖ := by
          rw [← Finset.mul_sum, ← mul_add]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add_left (norm_sum_le _ _) _)) hd
    _ ≤ ∑ _i : ι, η + η := add_le_add (Finset.sum_le_sum fun i _ => key fun hu => h i (by
          rwa [sub_pos, div_lt_iff₀ (hκ i)] at hu)) (key fun hu => htop (by linarith))
    _ = (Fintype.card ι + 1) * η := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          ring

/-- A difference that is cut off. -/
private theorem deriv_cutOff {S a b d x s η : ℝ} {D : ℝ → V} (hS0 : 0 ≤ S)
    (hS : ∀ x, |deriv Real.smoothTransition x| ≤ S ∧
      (x ≤ 0 ∨ 1 ≤ x → deriv Real.smoothTransition x = 0)) (hη : 0 ≤ η) (hs : s ≠ x ∨ a < 0)
    (hD : DifferentiableAt ℝ D s)
    (hb : 0 < a + b * |s - x| → a + b * |s - x| < 1 → |b| * |s - x| ≤ 2)
    (h : 0 < a + b * |s - x| → ‖D s‖ ≤ η ∧ |s - x| * ‖deriv D s‖ ≤ η ∧ d ≤ 2 * |s - x|) :
    DifferentiableAt ℝ (fun s => Real.smoothTransition (a + b * |s - x|) • D s) s ∧
      d * ‖deriv (fun s => Real.smoothTransition (a + b * |s - x|) • D s) s‖ ≤
        2 * (1 + 2 * S) * η := by
  by_cases hsx : s = x
  · have ha : a < 0 := hs.resolve_left (not_not.2 hsx)
    have h1 : (fun s => Real.smoothTransition (a + b * |s - x|) • D s) =ᶠ[𝓝 s] fun _ => 0 := by
      have h2 : ContinuousAt (fun s => a + b * |s - x|) s := by fun_prop
      filter_upwards [h2.eventually_lt_const (by simpa [hsx] using ha)] with u hu
      rw [Real.smoothTransition.zero_of_nonpos hu.le, zero_smul]
    refine ⟨(differentiableAt_const _).congr_of_eventuallyEq h1, ?_⟩
    rw [h1.deriv_eq, deriv_const, norm_zero, mul_zero]
    positivity
  have h1 := (((hasDerivAt_abs (sub_ne_zero.2 hsx)).comp_sub_const s x).const_mul b).const_add a
  have h2 : HasDerivAt (fun s => Real.smoothTransition (a + b * |s - x|))
      (deriv Real.smoothTransition (a + b * |s - x|) * (b * (SignType.sign (s - x) : ℝ))) s :=
    HasDerivAt.comp s (h₂ := Real.smoothTransition) (h := fun s => a + b * |s - x|)
      ((Real.smoothTransition.contDiff.differentiable
        one_ne_zero (n := 1)).differentiableAt).hasDerivAt h1
  have h3 := h2.fun_smul hD.hasDerivAt
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 := hS (a + b * |s - x|)
  rw [h3.deriv]
  rcases le_or_gt (a + b * |s - x|) 0 with hu | hu
  · rw [Real.smoothTransition.zero_of_nonpos hu, h4.2 (.inl hu), zero_mul, zero_smul, zero_smul,
      add_zero, norm_zero, mul_zero]
    positivity
  obtain ⟨h5, h6, h7⟩ := h hu
  have h8 : |s - x| * |deriv Real.smoothTransition (a + b * |s - x|) *
      (b * (SignType.sign (s - x) : ℝ))| ≤ 2 * S := by
    have h9 : |(SignType.sign (s - x) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hsx) with h | h <;> simp [h]
    rw [abs_mul, abs_mul, h9, mul_one]
    rcases lt_or_ge (a + b * |s - x|) 1 with hu' | hu'
    · nlinarith [h4.1, hb hu hu', mul_nonneg (abs_nonneg b) (abs_nonneg (s - x))]
    · rw [h4.2 (.inr hu'), abs_zero, zero_mul, mul_zero]
      positivity
  set ψ := deriv Real.smoothTransition (a + b * |s - x|) * (b * (SignType.sign (s - x) : ℝ))
  calc _ ≤ 2 * |s - x| * (‖deriv D s‖ + |ψ| * ‖D s‖) := by
        refine mul_le_mul h7 ((norm_add_le _ _).trans (add_le_add ?_ (norm_smul_le _ _)))
          (norm_nonneg _) (by positivity)
        rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    _ = 2 * (|s - x| * ‖deriv D s‖ + |s - x| * |ψ| * ‖D s‖) := by ring
    _ ≤ 2 * (η + 2 * S * η) := by gcongr
    _ = 2 * (1 + 2 * S) * η := by ring

variable (ι V) in
/-- Where the pieces that are seen are near the map at the scale, together with their derivatives,
the derivative of the patched map is near that of the map. -/
theorem exists_deriv_patched_sub_le [Fintype ι] : ∃ S : ℝ, 0 ≤ S ∧ ∀ {f g : ℝ → V} {x : ι → ℝ}
    {F : ι → ℝ → V} {κ : ι → ℝ} {r η d s : ℝ}, (∀ i, 0 < κ i ∧ s ≠ x i ∧ d ≤ |s - x i|) → 0 ≤ η →
      0 ≤ d → 0 ≤ r → DifferentiableAt ℝ f s → DifferentiableAt ℝ g s →
      (∀ i, DifferentiableAt ℝ (F i) s) →
      (∀ i, |s - x i| < 2 * κ i → ‖F i s - f s‖ ≤ η ∧
        |s - x i| * ‖deriv (F i) s - deriv f s‖ ≤ η) →
      (1 < 2 * |s| * r → ‖g s - f s‖ ≤ η ∧ |s| * ‖deriv g s - deriv f s‖ ≤ η ∧ d ≤ 2 * |s|) →
        d * ‖deriv (patched f x F g κ r) s - deriv f s‖ ≤ S * η := by
  obtain ⟨S, hS0, hS⟩ := exists_deriv_smoothTransition_le
  refine ⟨(Fintype.card ι + 1) * (2 * (1 + 2 * S)), by positivity, fun {f g x F κ r η d s}
    hx hη hd hr hf hg hF h htop => ?_⟩
  have h1 (i) : DifferentiableAt ℝ (fun s => Real.smoothTransition (2 - ‖s - x i‖ / κ i) •
      (F i s - f s)) s ∧ d * ‖deriv (fun s => Real.smoothTransition (2 - ‖s - x i‖ / κ i) •
        (F i s - f s)) s‖ ≤ 2 * (1 + 2 * S) * η := by
    obtain ⟨hκ, hs, hd'⟩ := hx i
    have e (s : ℝ) : 2 - ‖s - x i‖ / κ i = 2 + -(κ i)⁻¹ * |s - x i| := by
      rw [Real.norm_eq_abs]
      ring
    simp only [e]
    refine deriv_cutOff hS0 hS hη (.inl hs) ((hF i).sub hf) (fun hu _ => ?_) fun hu => ?_
    · rw [abs_neg, abs_of_pos (inv_pos.2 hκ)]
      linarith
    · rw [← e, Real.norm_eq_abs, sub_pos, div_lt_iff₀ hκ] at hu
      rw [deriv_fun_sub (hF i) hf]
      exact ⟨(h i hu).1, (h i hu).2, by linarith [abs_nonneg (s - x i)]⟩
  have h2 : DifferentiableAt ℝ (fun s => Real.smoothTransition (2 * ‖s‖ * r - 1) •
      (g s - f s)) s ∧ d * ‖deriv (fun s => Real.smoothTransition (2 * ‖s‖ * r - 1) •
        (g s - f s)) s‖ ≤ 2 * (1 + 2 * S) * η := by
    have e (s : ℝ) : 2 * ‖s‖ * r - 1 = -1 + 2 * r * |s - 0| := by
      rw [Real.norm_eq_abs, sub_zero]
      ring
    simp only [e]
    refine deriv_cutOff hS0 hS hη (.inr (by simp)) (hg.sub hf) (fun _ hu => ?_) fun hu => ?_
    · rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [← e, Real.norm_eq_abs, sub_pos] at hu
      rw [deriv_fun_sub hg hf, sub_zero]
      exact htop hu
  have h3 : HasDerivAt (patched f x F g κ r) _ s := (hf.hasDerivAt.add
    (HasDerivAt.fun_sum fun i _ => (h1 i).1.hasDerivAt)).add h2.1.hasDerivAt
  rw [h3.deriv, add_assoc, add_sub_cancel_left]
  calc _ ≤ ∑ i, d * ‖_‖ + d * ‖_‖ := by
        rw [← Finset.mul_sum, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_sum_le _ _) _)) hd
    _ ≤ ∑ _i : ι, 2 * (1 + 2 * S) * η + 2 * (1 + 2 * S) * η :=
        add_le_add (Finset.sum_le_sum fun i _ => (h1 i).2) h2.2
    _ = (Fintype.card ι + 1) * (2 * (1 + 2 * S)) * η := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring

end KnotContact

end

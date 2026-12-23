/-
Lipschitz families of maps into a vector space are followed by homeomorphisms.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Extension of Lipschitz isotopies

A family of maps of a set into a vector space, in which the differences of the displacements are
bounded by the time and the distance of the places, is followed by homeomorphisms of the space.
They fix any set from which the moving points stay away.

## Main results

* `FurtherProofs.HaydenSundberg.exists_homeomorph_of_family`
-/

open Set Function
open scoped NNReal

namespace FurtherProofs.HaydenSundberg

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A short displacement** of the places `f x` to the places `g x`, with a small Lipschitz
constant, is that of a homeomorphism. -/
theorem exists_homeomorph_of_displacement {f g : X → E} {K : ℝ≥0}
    (hK : lipschitzExtensionConstant E * K < 1)
    (h : ∀ x y, ‖g x - f x - (g y - f y)‖ ≤ K * ‖f x - f y‖) {Q : Set E}
    (hQ : ∀ x, ∀ q ∈ Q, ‖g x - f x‖ ≤ K * ‖f x - q‖) :
    ∃ H : E ≃ₜ E, (∀ x, H (f x) = g x) ∧ ∀ q ∈ Q, H q = q := by
  have := FiniteDimensional.complete ℝ E
  let D : E → E := extend f (fun x => g x - f x) 0
  have hf : (fun x => g x - f x).FactorsThrough f := fun x y hxy => by
    have := h x y
    rw [sub_eq_zero.2 hxy, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hD : ∀ x, D (f x) = g x - f x := hf.extend_apply 0
  have hDQ : ∀ q ∈ Q, D q = 0 := fun q hq => by
    by_cases hx : ∃ x, f x = q
    · obtain ⟨x, rfl⟩ := hx
      have := hQ x _ hq
      rw [sub_self, norm_zero, mul_zero] at this
      rw [hD]
      exact norm_le_zero_iff.1 this
    · exact extend_apply' _ _ _ hx
  have hL : LipschitzOnWith K D (range f ∪ Q) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ (⟨x, rfl⟩ | hp) _ (⟨y, rfl⟩ | hq)
    · rw [hD, hD, dist_eq_norm, dist_eq_norm]
      exact h x y
    · rw [hD, hDQ _ hq, dist_zero_right, dist_eq_norm]
      exact hQ x _ hq
    · rw [hD, hDQ _ hp, dist_zero_left, dist_comm, dist_eq_norm]
      exact hQ y _ hp
    · rw [hDQ _ hp, hDQ _ hq, dist_self]
      positivity
  obtain ⟨G, hG, hGD⟩ := hL.extend_finite_dimension
  refine ⟨LipschitzPerturbation.homeomorph G hG hK, fun x => ?_, fun q hq => ?_⟩
  · rw [LipschitzPerturbation.homeomorph_apply, ← hGD (.inl ⟨x, rfl⟩), hD, add_sub_cancel]
  · rw [LipschitzPerturbation.homeomorph_apply, ← hGD (.inr hq), hDQ q hq, add_zero]

/-- **Extension of Lipschitz isotopies.**  A family of maps with uniformly small differences of the
displacements is followed by a homeomorphism, which fixes a set away from the moving points. -/
theorem exists_homeomorph_of_family {f : ℝ → X → E} {C r : ℝ} (hr : 0 < r)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x y,
      ‖f v x - f u x - (f v y - f u y)‖ ≤ C * |v - u| * ‖f u x - f u y‖)
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x, ‖f v x - f u x‖ ≤ C * |v - u|)
    {Q : Set E} (hQ : ∀ x, (∀ u ∈ Icc (0 : ℝ) 1, f u x = f 0 x) ∨
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Q, r ≤ ‖f u x - q‖) :
    ∃ H : E ≃ₜ E, (∀ x, H (f 0 x) = f 1 x) ∧ ∀ q ∈ Q, H q = q := by
  obtain ⟨B, hB0, hBC, hBr⟩ : ∃ B : ℝ≥0, 0 < B ∧ C ≤ B ∧ C / r ≤ B :=
    ⟨(max 1 (max C (C / r))).toNNReal, Real.toNNReal_pos.2 (lt_max_of_lt_left one_pos),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (Real.le_coe_toNNReal _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (lipschitzExtensionConstant E * B)
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) (NNReal.coe_lt_coe.2 hN)
  -- the times `k / N`
  have key : ∀ k ≤ N, ∃ H : E ≃ₜ E, (∀ x, H (f 0 x) = f (k / N) x) ∧ ∀ q ∈ Q, H q = q := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨.refl E, by simp, fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨H, hH, hHQ⟩ := ih (by omega)
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have hu : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
      have hv : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by push_cast; linarith)⟩
      have huv : |((k + 1 : ℕ) : ℝ) / N - k / N| = (N : ℝ)⁻¹ := by
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, one_div, abs_of_pos (by positivity)]
      have hK : lipschitzExtensionConstant E * (B / N) < 1 := by
        rw [← mul_div_assoc]
        exact (div_lt_one (by exact_mod_cast hN0)).2 hN
      have hBN : ((B / N : ℝ≥0) : ℝ) = B * (N : ℝ)⁻¹ := by
        rw [NNReal.coe_div, NNReal.coe_natCast, div_eq_mul_inv]
      suffices hG : ∃ G : E ≃ₜ E, (∀ x, G (f (k / N) x) = f ((k + 1 : ℕ) / N) x) ∧
          ∀ q ∈ Q, G q = q by
        obtain ⟨G, hG, hGQ⟩ := hG
        exact ⟨H.trans G, fun x => by rw [Homeomorph.trans_apply, hH, hG],
          fun q hq => by rw [Homeomorph.trans_apply, hHQ q hq, hGQ q hq]⟩
      refine exists_homeomorph_of_displacement hK (fun x y => ?_) fun x q hq => ?_
      · refine (h _ hu _ hv x y).trans ?_
        rw [huv, hBN]
        gcongr
      · rcases hQ x with h1 | h1
        · rw [h1 _ hu, h1 _ hv, sub_self, norm_zero]
          positivity
        · refine (hC _ hu _ hv x).trans ?_
          rw [huv, hBN, mul_right_comm]
          gcongr
          exact ((div_le_iff₀ hr).1 hBr).trans
            (mul_le_mul_of_nonneg_left (h1 _ hu q hq) B.coe_nonneg)
  obtain ⟨H, hH, hHQ⟩ := key N le_rfl
  exact ⟨H, fun x => by rw [hH, div_self hN0.ne'], hHQ⟩

end FurtherProofs.HaydenSundberg

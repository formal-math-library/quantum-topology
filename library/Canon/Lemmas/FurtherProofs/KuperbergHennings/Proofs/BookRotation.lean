/-
The rotation of the framing of the spun disc with holes along the circles of its diagram.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunRotation

/-!
# The rotation along the circles of the spun disc with holes

The circles of the Heegaard diagram lie over the slits above and below the holes.  The framing turns
along each of them by half a turn.

## Main results

* `FurtherProofs.KuperbergHennings.exists_isCircleRotation_slitCircle`: the rotation.
-/

open Set Filter Topology Kuperberg Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

theorem mul_holeRadius (n : ℕ) : 400 * (n + 1) * holeRadius n = 1 := by
  rw [holeRadius]
  field_simp

/-- The framing is turned by a quarter turn at the base points of the circles. -/
theorem turnFun_base (k : Fin n) {s : ℝ} (hs : |s| = 1) :
    turnFun n ⟨holeCentre n k, s * holeRadius n⟩ = -(25 / 9 * (s * holeRadius n)) := by
  have h₀ : 20 * (n + 1) * holeRadius n = 1 / 20 := by linarith [mul_holeRadius n]
  have h₁ : ‖expand n ⟨holeCentre n k, s * holeRadius n⟩ - k.val‖ = 1 / 20 := by
    rw [norm_expand_line, abs_mul, hs, one_mul, abs_of_pos (holeRadius_pos n), h₀]
  rw [turnFun, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), h₁]
  · norm_num
  · have := one_le_norm_expand_line hj (s * holeRadius n)
    exact max_eq_left (by nlinarith)

/-- **The rotation of the framing along the circles** is a half-turn. -/
theorem exists_isCircleRotation_slitCircle (σ : ℤˣ) (k : Fin n) :
    ∃ ϑ ψ ψ₀, IsCircleRotation (bookFrame n) (height (isDefining_discFun n)) (slitCircle σ k)
      (-(σ : ℤ) : ℝ) ϑ ψ (1 / 2) ψ₀ := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (σ : ℤ) := ⟨_, rfl⟩
  have hs₁ : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hs]
  have hs₂ : |s| = 1 := by rcases hs₁ with h | h <;> simp [h]
  have hs₃ : s * s = 1 := by rcases hs₁ with h | h <;> simp [h]
  have hρ := holeRadius_pos n
  have hρ₁ := mul_holeRadius n
  have hT := half_lt_slitEnd k
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hnear : ∀ y : ℝ, 20 * (n + 1) * |y| < 3 / 50 →
      halfGrad (fun p => discFun n (toPlane.symm p)) !₂[holeCentre n k, y] 0 = 0 ∧
        halfGrad (fun p => discFun n (toPlane.symm p)) !₂[holeCentre n k, y] 1 =
          -(9 / 25 * (400 * (n + 1)) ^ 2) * y := fun y hy => by
    have h := halfGrad_discFun_of_hole (p := !₂[holeCentre n k, y]) (k := k) (by
      rw [toPlane_symm_apply, norm_expand_line]
      exact hy)
    simpa [holeCentre] using h
  have h₀ : 20 * (n + 1) * |s * holeRadius n| < 3 / 50 := by
    rw [abs_mul, hs₂, one_mul, abs_of_pos hρ]
    linarith
  rw [← hs]
  have := exists_isCircleRotation (h := isDefining_discFun n) (σ := -s)
    (hs₁.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h])
    (continuous_turnFun_val n) (c := slitCircle σ k) (x₀ := holeCentre n k) (y₀ := s * holeRadius n)
    (y₁ := s * slitEnd n k) (contDiff_slitRadius k) (fun t _ => slitRadius_pos k t) ?_ (fun z => ?_)
    ?_ ?_ ?_ ?_
  · obtain ⟨ϑ, ψ, h⟩ := this
    exact ⟨ϑ, ψ, _, h⟩
  · have : -s * (s * holeRadius n - s * slitEnd n k) = slitEnd n k - holeRadius n := by
      linear_combination (slitEnd n k - holeRadius n) * hs₃
    rw [this]
    linarith [holeRadius_le n]
  · rw [val_slitCircle, slitHeight_eq', ← hs]
    refine Prod.ext (PiLp.ext fun i => ?_) rfl
    fin_cases i
    · rfl
    · change s * (slitEnd n k - (slitEnd n k - holeRadius n) / 2 * (1 + (z : ℂ).re)) =
        s * slitEnd n k + (s * holeRadius n - s * slitEnd n k) * (1 + (z : ℂ).re) / 2
      ring
  · have hc : ContinuousAt (fun y : ℝ => 20 * (n + 1) * |y|) (s * holeRadius n) := by fun_prop
    exact (hc.eventually_lt_const h₀).mono fun y hy => (hnear y hy).1
  · rw [halfGrad_discFun_of_far]
    · have := abs_le.1 (abs_holeCentre_sub_le k)
      simpa using (by linarith : 0 < holeCentre n k)
    · rw [toPlane_symm_apply]
      refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
      simp [abs_mul, hs₂]
      rw [abs_of_pos (by linarith)]
      linarith
  · rw [(hnear _ h₀).2]
    have : -s * (-(9 / 25 * (400 * (n + 1)) ^ 2) * (s * holeRadius n)) =
        9 / 25 * (400 * (n + 1)) ^ 2 * holeRadius n := by
      linear_combination 9 / 25 * (400 * (n + 1)) ^ 2 * holeRadius n * hs₃
    rw [this]
    positivity
  · have h₁ : ((isDefining_discFun n).val (slitCircle σ k 1)).1 =
        !₂[holeCentre n k, s * holeRadius n] := by
      rw [val_slitCircle, slitHeight_eq, ← hs]
      simp
    rw [h₁, toPlane_symm_apply, turnFun_base k hs₂, (hnear _ h₀).2, abs_mul, abs_neg,
      abs_of_pos (by positivity), abs_mul, hs₂, abs_of_pos hρ]
    linear_combination -s * (400 * (n + 1) * holeRadius n + 1) * hρ₁

end FurtherProofs.KuperbergHennings

end

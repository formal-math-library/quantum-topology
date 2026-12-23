/-
Periods of the angle of the covectors of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Periods of the angle of the covectors of thin knots

A continuous angle of the covectors over the coordinates of a conormal torus changes under whole
turns of the coordinates by constants, which are whole turns and do not depend on the third
coordinate.
-/

open Real

noncomputable section

namespace KnotContact.Thin

open Braid.ClosedBraid

/-- A covector has one angle, up to whole turns. -/
theorem HasAngle.exists_int {θ θ' φ φ' : ℝ} {p : Space} (h : HasAngle θ φ p) (h' : HasAngle θ' φ' p)
    (hθ : cyl (1, 0) θ' = cyl (1, 0) θ) : ∃ q : ℤ, φ' - φ = q * (2 * π) := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  obtain ⟨s', hs', h₁', h₂'⟩ := h'
  rw [hθ, h₁] at h₁'
  rw [h₂] at h₂'
  obtain rfl : s = s' := by
    refine (pow_left_inj₀ hs.le hs'.le two_ne_zero).1 ?_
    linear_combination (s * cos φ + s' * cos φ') * h₁' + (s * sin φ + s' * sin φ') * h₂' -
      s ^ 2 * sin_sq_add_cos_sq φ + s' ^ 2 * sin_sq_add_cos_sq φ'
  exact exists_int_of_cos_sin (mul_left_cancel₀ hs.ne' h₁').symm (mul_left_cancel₀ hs.ne' h₂').symm

/-- **Periods.**  A continuous angle of the covectors changes by constants. -/
theorem exists_periods {n : ℕ} {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    {Θ : (Fin 3 → ℝ) → ℝ} (hΘ : Continuous Θ)
    (h : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K N (v 0) (v 1)).2) :
    ∃ φ : ℤ × ℤ →+ ℝ, (∀ v a, Θ (v + turns a) = Θ v + φ (a 0, a 1)) ∧
      ∀ x, ∃ q : ℤ, φ x = q * (2 * π) := by
  have key (x : ℤ × ℤ) : ∃ q : ℤ, ∀ (v : Fin 3 → ℝ) (s : ℝ),
      Θ (v + turns ![x.1, x.2, 0] + ![0, 0, s]) - Θ v = q * (2 * π) := by
    have h₁ (v : (Fin 3 → ℝ) × ℝ) :
        ∃ q : ℤ, Θ (v.1 + turns ![x.1, x.2, 0] + ![0, 0, v.2]) - Θ v.1 = q * (2 * π) := by
      refine (h v.1).exists_int (θ' := n * (v.1 + turns ![x.1, x.2, 0] + ![0, 0, v.2]) 0) ?_ ?_
      · convert h (v.1 + turns ![x.1, x.2, 0] + ![0, 0, v.2]) using 2
        exact hN.torusPoint_eq_iff.2 ⟨x.1, x.2, by simp [turns]; ring, by simp [turns]; ring⟩
      · have : n * (v.1 + turns ![x.1, x.2, 0] + ![0, 0, v.2]) 0 =
            n * v.1 0 + (n * x.1 : ℤ) * (2 * π) := by
          simp [turns]
          ring
        simp only [cyl, this, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    choose q hq using h₁
    have hc : Continuous q := by
      refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      have : ((↑) : ℤ → ℝ) ∘ q =
          fun v => (Θ (v.1 + turns ![x.1, x.2, 0] + ![0, 0, v.2]) - Θ v.1) / (2 * π) := by
        funext v
        rw [hq, mul_div_cancel_right₀ _ two_pi_pos.ne', Function.comp_apply]
      rw [this]
      refine Continuous.div_const (Continuous.sub (hΘ.comp ?_) (hΘ.comp continuous_fst)) _
      refine (continuous_fst.add continuous_const).add (continuous_pi fun j => ?_)
      fin_cases j <;> simp <;> fun_prop
    exact ⟨q 0, fun v s => by
      rw [hq (v, s), PreconnectedSpace.constant inferInstance hc (x := (v, s)) (y := 0)]⟩
  choose q hq using key
  refine ⟨AddMonoidHom.mk' (fun x => q x * (2 * π)) fun x y => ?_, fun v a => ?_,
    fun x => ⟨q x, rfl⟩⟩
  · have h₁ : turns ![(x + y).1, (x + y).2, 0] = turns ![x.1, x.2, 0] + turns ![y.1, y.2, 0] := by
      ext j
      fin_cases j <;> simp [turns, mul_add]
    have h₂ : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by simp
    rw [← hq _ 0 0, ← hq x 0 0, ← hq y (turns ![x.1, x.2, 0]) 0, h₁, h₂]
    simp only [zero_add, add_zero]
    ring
  · have h₁ : v + turns a = v + turns ![a 0, a 1, 0] + ![0, 0, 2 * π * a 2] := by
      ext j
      fin_cases j <;> simp [turns]
    rw [h₁, ← sub_eq_iff_eq_add', hq (a 0, a 1)]
    rfl

end KnotContact.Thin

end

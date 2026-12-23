/-
Two families of points of the plane with the same mutual distances are congruent.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Congruent families of points of the plane

* `Complex.exists_congruence`: if two families of complex numbers have the same mutual distances,
  one of `z ↦ α z + β` and `z ↦ α conj z + β`, with `‖α‖ = 1`, carries one to the other.
-/

open ComplexConjugate

namespace Complex

/-- **Congruent families of points of the plane.** -/
theorem exists_congruence {ι : Type*} (ψ φ : ι → ℂ)
    (h : ∀ i j, ‖φ i - φ j‖ = ‖ψ i - ψ j‖) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧
      ((∀ i, φ i = α * ψ i + β) ∨ ∀ i, φ i = α * conj (ψ i) + β) := by
  rcases isEmpty_or_nonempty ι with he | ⟨⟨i₀⟩⟩
  · exact ⟨1, 0, norm_one, Or.inl isEmptyElim⟩
  set P : ι → ℂ := fun i => ψ i - ψ i₀ with hPdef
  set Q : ι → ℂ := fun i => φ i - φ i₀ with hQdef
  have hn : ∀ i, normSq (Q i) = normSq (P i) := fun i => by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, h]
  have hre : ∀ i j, (Q i * conj (Q j)).re = (P i * conj (P j)).re := fun i j => by
    have h1 : normSq (Q i - Q j) = normSq (P i - P j) := by
      rw [show Q i - Q j = φ i - φ j from sub_sub_sub_cancel_right _ _ _,
        show P i - P j = ψ i - ψ j from sub_sub_sub_cancel_right _ _ _, normSq_eq_norm_sq,
        normSq_eq_norm_sq, h]
    rw [normSq_sub (Q i) (Q j), normSq_sub (P i) (P j), hn, hn] at h1
    linarith
  by_cases hall : ∀ i, P i = 0
  · refine ⟨1, φ i₀ - ψ i₀, norm_one, Or.inl fun i => ?_⟩
    have h1 : Q i = 0 := normSq_eq_zero.1 (by rw [hn, hall, map_zero])
    have h2 := hall i
    simp only [hPdef, hQdef, sub_eq_zero] at h1 h2
    rw [h1, h2]; ring
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have hQk : Q k ≠ 0 := fun e => hk (normSq_eq_zero.1 (by rw [← hn, e, map_zero]))
  set A : ι → ℂ := fun i => P i * conj (P k) with hAdef
  set B : ι → ℂ := fun i => Q i * conj (Q k) with hBdef
  have hABre : ∀ i, (B i).re = (A i).re := fun i => hre i k
  have him : ∀ i j, (B i).im * (B j).im = (A i).im * (A j).im := fun i j => by
    have h1 : (B i * conj (B j)).re = (A i * conj (A j)).re := by
      rw [show B i * conj (B j) = ((normSq (Q k) : ℝ) : ℂ) * (Q i * conj (Q j)) by
        rw [← mul_conj]; simp [hBdef]; ring, show A i * conj (A j) =
        ((normSq (P k) : ℝ) : ℂ) * (P i * conj (P j)) by rw [← mul_conj]; simp [hAdef]; ring,
        re_ofReal_mul, re_ofReal_mul, hn, hre]
    simp only [mul_re, conj_re, conj_im, hABre] at h1
    linarith
  have key : (∀ i, B i = A i) ∨ ∀ i, B i = conj (A i) := by
    by_cases h0 : ∀ i, (A i).im = 0
    · refine Or.inl fun i => Complex.ext (hABre i) ?_
      have := him i i
      rw [h0 i, mul_zero, mul_self_eq_zero] at this
      rw [this, h0 i]
    push Not at h0
    obtain ⟨j, hj⟩ := h0
    rcases mul_self_eq_mul_self_iff.1 (him j j) with e | e
    · exact Or.inl fun i => Complex.ext (hABre i)
        (mul_right_cancel₀ hj (by have := him i j; rw [e] at this; linarith))
    · exact Or.inr fun i => Complex.ext (by rw [conj_re]; exact hABre i)
        (mul_right_cancel₀ hj (by have := him i j; rw [e] at this; rw [conj_im]; linarith))
  have hnk : ‖P k‖ = ‖Q k‖ := (h k i₀).symm
  have hQk' : conj (Q k) ≠ 0 := (map_ne_zero _).2 hQk
  have hfin : ∀ (α : ℂ) (f : ℂ →+* ℂ), (∀ i, Q i = α * f (P i)) →
      ∀ i, φ i = α * f (ψ i) + (φ i₀ - α * f (ψ i₀)) := fun α f hf i => by
    have h1 := hf i
    simp only [hPdef, hQdef, map_sub] at h1
    linear_combination h1
  rcases key with e | e
  · refine ⟨conj (P k) / conj (Q k), _, ?_, Or.inl (hfin _ (RingHom.id ℂ) fun i => ?_)⟩
    · rw [norm_div, norm_conj, norm_conj, hnk, div_self (norm_ne_zero_iff.2 hQk)]
    · rw [RingHom.id_apply, div_mul_eq_mul_div, eq_div_iff hQk']
      exact (e i).trans (mul_comm _ _)
  · refine ⟨P k / conj (Q k), _, ?_, Or.inr (hfin _ (starRingEnd ℂ) fun i => ?_)⟩
    · rw [norm_div, norm_conj, hnk, div_self (norm_ne_zero_iff.2 hQk)]
    · rw [div_mul_eq_mul_div, eq_div_iff hQk']
      refine (e i).trans ?_
      simp only [hAdef, map_mul, conj_conj]
      ring

end Complex

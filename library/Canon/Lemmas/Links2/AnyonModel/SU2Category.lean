/-
Braided fusion categories that realise the anyon models SU(2)_k.
-/
import Canon.Lemmas.FSymbol.SU2Four
import Canon.Lemmas.FusionMat.BraidedRealization
import Canon.Lemmas.Links2.AnyonModel.Realization
import Canon.Lemmas.Links2.AnyonModel.SU2

/-!
# Realisations of `SU(2)_k`

The F-symbols of `SU(2)_k` define a fusion category.  It is braided by the R-symbols when these
satisfy the hexagon equations.

* `Published2.AnyonModel.nonempty_realization_su2`
-/

namespace Published2.AnyonModel

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable (k : ℕ)

/-- The F-symbols of `SU(2)_k` satisfy the laws of a fusion category. -/
theorem su2_coherent : FusionMat.Coherent (su2N k)
    (su2F k) (fun a b c u f e ↦ su2F k a b c u e f) 0 := by
  have hs : FSymbol.Supported (su2N k) (su2F k) :=
    fun a b c u e f h ↦ by_contra fun h' ↦ h (if_neg h')
  have h₀ (a b c : Fin (k + 1)) : su2N k b a c ↔ su2N k a b c :=
    ⟨fun h ↦ h.swap_right.rotate.rotate, fun h ↦ h.swap_right.rotate.rotate⟩
  have h₁ (a b : Fin (k + 1)) : su2N k 0 a b ↔ a = b := by
    simp only [su2N, Admissible, Nat.even_iff, Fin.ext_iff, Fin.val_zero]
    omega
  refine ⟨hs, .of_admissible hs ?_, ⟨fun a b c u e e' ↦ sum_su2F_mul_su2F a b c u e e', ?_⟩,
    fun a c u h ↦ su2F_zero_mid h, h₁, fun a b ↦ (h₀ _ _ _).trans (h₁ a b)⟩
  · intro x y z w u p q t s h₁ h₂ h₃ h₄ h₅ h₆
    rw [mul_comm]
    refine .trans ?_ ((su2F_pentagon k x y z w u p q s t h₁ h₂ h₃ h₆ h₅ h₄).trans
      (Finset.sum_congr rfl fun r _ ↦ ?_))
    · split_ifs with h
      · rfl
      · rw [su2F, if_neg fun h' ↦ h h'.2.1, zero_mul]
    · split_ifs with h
      · ring
      · by_contra h'
        simp only [zero_eq_mul, mul_eq_zero, not_or, ← ne_eq] at h'
        have h₇ := hs _ _ _ _ _ _ h'.1.1
        exact h ⟨h₇.2.2.1, h₇.2.2.2, (hs _ _ _ _ _ _ h'.2).2.1⟩
  · intro a b c u f f'
    simp only [← su2F_symm a b c]
    refine (sum_su2F_mul_su2F c b a u f f').trans (if_congr ?_ rfl rfl)
    rw [h₀ b c, h₀ a f]

variable {k} in
/-- The exchange of two particles does not depend on their order. -/
theorem su2R_symm (a b c : Fin (k + 1)) : su2R k b a c = su2R k a b c := by
  refine if_congr ⟨fun h ↦ h.swap_right.rotate.rotate, fun h ↦ h.swap_right.rotate.rotate⟩ ?_ rfl
  rw [add_comm (b : ℕ)]
  congr 4
  push_cast
  ring

variable {k} in
/-- The R-symbols are phases. -/
theorem su2R_mul_conj {a b c : Fin (k + 1)} (h : su2N k a b c) :
    su2R k a b c * starRingEnd ℂ (su2R k a b c) = 1 := by
  rw [su2R, if_pos h, Complex.mul_conj', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    (by push_cast; ring : (Real.pi * Complex.I / (k + 2) *
      ((c * (c + 2) - a * (a + 2) - b * (b + 2) : ℤ) / 4) : ℂ) =
        (Real.pi / (k + 2) * ((c * (c + 2) - a * (a + 2) - b * (b + 2) : ℤ) / 4) : ℝ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]

variable {k} in
/-- R-symbols that satisfy the hexagon equations for the F-symbols of `SU(2)_k`, and so do their
inverses, are those of a braided fusion category. -/
theorem nonempty_realization_su2 {R R' : Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → ℂ}
    (hR : FSymbol.IsInverseBraiding (su2N k) R R') (hR₀ : ∀ a b c, ¬su2N k a b c → R a b c = 0)
    (h : FSymbol.HexagonForward (su2F k) R) (h' : FSymbol.HexagonForward (su2F k) R') :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : BraidedCategory C),
      Nonempty (Realization (su2N k) (su2F k) R C) := by
  obtain ⟨C, _, _, _, _, _, _, _, _, ρ, ε, hu, hg, hF, rfl⟩ := FusionMat.exists_braided_realization
    (su2_coherent k) (fun a b c h ↦ h.swap_right.rotate.rotate) hR h h' hR₀
  have hG (a : Fin (k + 1)) : ρ.fSymbolInv a a a a 0 0 = su2F k a a a a 0 0 := by
    have h₁ := ((su2_coherent k).2.2.2.2.1 a a).2 rfl
    have h₂ := ρ.fSymbol_isInverse
    rw [hF] at h₂
    exact h₂.eq_of_isInverse (su2_coherent k).2.2.1 h₁.rotate h₁ h₁.rotate h₁.rotate.swap_right
  have h₀ (a : Fin (k + 1)) : su2F k a a a a 0 0 ≠ 0 := by
    rw [su2F_self]
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (by exact_mod_cast (su2Dim_pos a).ne')
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨hF ▸ .ofFSymbol (ρ.isFusion ε hg ?_) ρ hg⟩⟩
  exact ρ.nonempty_rigidCategory hu hg id Function.surjective_id (fun a ↦ (su2F k a a a a 0 0)⁻¹)
    (fun a ↦ by rw [hF]; exact inv_mul_cancel₀ (h₀ a))
    (fun a ↦ by rw [id, hG]; exact inv_mul_cancel₀ (h₀ a))

end Published2.AnyonModel

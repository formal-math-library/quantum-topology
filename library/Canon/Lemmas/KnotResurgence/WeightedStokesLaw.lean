/-
Stokes constants of transseries with one common power of the variable.
-/
import Canon.KnotResurgence.WeightedStokes

/-!
# Stokes constants with a common power of `τ`

Garoufalidis, Gu and Mariño define the Stokes constants of series without powers of the variable.
The constants of transseries with one common power, the powers `0` included, are the same ones.

## Main results

* `StatementNotions.isStokesData_iff_isUpperWeightedStokesData`
-/

noncomputable section

open Complex Filter Set Resurgence

open scoped Real Topology

namespace StatementNotions

/-- **With one common power `StatementNotions.IsUpperWeightedStokesData` is the law of Garoufalidis,
Gu and Mariño** on the rays of arguments in `[0, π)`: together with the same law on the other rays
it says that the constants are the Stokes constants of the family. -/
theorem isStokesData_iff_isUpperWeightedStokesData {J : Type*} (F : ExponentialFamily J) (c : ℂ)
    (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔
      IsUpperWeightedStokesData F (fun _ => c) S ∧
        ∀ θ ∈ Ico π (2 * π), ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
          (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[>] 0) (upper σ) ∧
            (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ) (𝓝[<] 0) (lower σ)) ∧
          ∀ σ, HasSum
            (fun p : F.onRay σ θ => S σ p.1.1 p.1.2 *
              cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) * lower p.1.1)
            (upper σ - lower σ) := by
  have hc : ∀ {t : ℝ}, 0 < t → ∀ θ, ((t : ℂ) * Circle.exp θ) ^ c ≠ 0 := fun ht θ =>
    (cpow_ne_zero_iff (x := (_ : ℂ)) (y := c)).mpr
      (.inl (mul_ne_zero (by exact_mod_cast ht.ne') (Circle.coe_ne_zero _)))
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, fun θ _ => ?_⟩, fun θ _ => h3 θ⟩,
    fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, fun θ => ?_⟩⟩
  · obtain ⟨r, hr, h⟩ := h3 θ
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hl, hs⟩ := h t ht
    refine ⟨u, l, hl, fun σ => ((hasSum_mul_left_iff (hc ht.1 θ)).2 (hs σ)).congr_fun fun p => ?_⟩
    ring
  · set θ' := toIcoMod Real.two_pi_pos 0 θ with hθ'
    have hmem : θ' ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    have he : Circle.exp θ = Circle.exp θ' := by
      rw [hθ', toIcoMod, zsmul_eq_mul, Circle.exp_sub]
      simp
    have hray : ∀ σ, F.onRay σ θ = F.onRay σ θ' := fun σ => by
      simp only [ExponentialFamily.onRay, he]
    rw [zero_add] at hmem
    obtain ⟨r, hr, h⟩ : ∃ r > (0 : ℝ), ∀ t ∈ Ioo 0 r, ∃ upper lower : J → ℂ,
        (∀ σ, (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ') (𝓝[>] 0) (upper σ) ∧
          (F.series σ).HasLateralLimit ((t : ℂ) * Circle.exp θ') (𝓝[<] 0) (lower σ)) ∧
        ∀ σ, HasSum
          (fun p : F.onRay σ θ' => S σ p.1.1 p.1.2 *
            cexp (-F.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ')) * lower p.1.1)
          (upper σ - lower σ) := by
      by_cases hθ : θ' < π
      · obtain ⟨r, hr, h⟩ := h3 θ' ⟨hmem.1, hθ⟩
        refine ⟨r, hr, fun t ht => ?_⟩
        obtain ⟨u, l, hl, hs⟩ := h t ht
        refine ⟨u, l, hl, fun σ => (hasSum_mul_left_iff (hc ht.1 θ')).1
          ((hs σ).congr_fun fun p => ?_)⟩
        ring
      · exact h4 θ' ⟨not_lt.1 hθ, hmem.2⟩
    rw [he]
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hl, hs⟩ := h t ht
    refine ⟨u, l, hl, fun σ => ?_⟩
    rw [hray σ]
    exact hs σ

end StatementNotions

end

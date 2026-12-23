/-
A quantity that can grow only as long as an energy decays.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Growth along a neck

Let `E` be the energy that is left along a neck, with the density `e`, and let the square of the
speed of `x` be bounded by the density.  If the energy that is left and a small multiple of the
deficit of `x` below `m` are bounded by the density, then `x` can hardly grow before it is near
`m`: as long as it stays below, the energy decays exponentially.  So `x` is near `m` or above
from the start if it is at the end.

## Main results

* `SymplecticKhovanov.exists_forall_le_of_density`: the bound.
-/

open Set

namespace SymplecticKhovanov

/-- **Growth along a neck.**  For a small energy and a small factor `σ` the value of `x` at the
start is at most `3 δ` below `m`, if it is at most `δ` below `m` at the end. -/
theorem exists_forall_le_of_density {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ κ > 0, ∀ {T σ m : ℝ} {E e x y : ℝ → ℝ}, 0 ≤ T → 0 < σ → σ ≤ κ → E 0 ≤ κ →
      ContinuousOn E (Icc 0 T) → ContinuousOn x (Icc 0 T) →
      (∀ s ∈ Ioo 0 T, HasDerivAt E (-e s) s) → (∀ s ∈ Ioo 0 T, HasDerivAt x (y s) s) →
      (∀ s ∈ Icc 0 T, -(δ / 2 * σ) ≤ E s) → (∀ s ∈ Ioo 0 T, y s ^ 2 ≤ C * (e s + 2 * σ ^ 2)) →
      (∀ s ∈ Ioo 0 T, E s + σ * (m - x s) ≤ C * (e s + 2 * σ ^ 2)) →
      m - δ ≤ x T → m ≤ x 0 + 3 * δ := by
  set D := 2 * C with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (δ / (4 * C)) (δ ^ 2 / (4 * D ^ 2 * (1 + δ))), by positivity, ?_⟩
  intro T σ m E e x y hT hσ hσκ hE hEc hxc hEd hxd hE0 hy hiso hend
  by_contra! hlt
  -- the first time at which `x` is `2 δ` below `m`
  set S : Set ℝ := Icc 0 T ∩ x ⁻¹' Ici (m - 2 * δ)
  have hS : IsClosed S := hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTS : T ∈ S := ⟨right_mem_Icc.2 hT, by show m - 2 * δ ≤ x T; linarith⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  obtain ⟨h₁, h₂⟩ : sInf S ∈ S := hS.csInf_mem ⟨T, hTS⟩ hbdd
  set s₁ := sInf S
  have hbelow : ∀ s ∈ Ioo 0 s₁, x s < m - 2 * δ := fun s hs => by
    by_contra! h
    exact (csInf_le hbdd ⟨⟨hs.1.le, hs.2.le.trans h₁.2⟩, h⟩).not_gt hs.2
  have hsub : Icc 0 s₁ ⊆ Icc 0 T := Icc_subset_Icc_right h₁.2
  have hsub' : Ioo 0 s₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right h₁.2
  have hG' : ∀ s ∈ Icc 0 T, δ / 2 * σ ≤ E s + δ * σ := fun s hs => by linarith [hE0 s hs]
  have hG : ∀ s ∈ Icc 0 T, 0 < E s + δ * σ := fun s hs =>
    (by positivity : 0 < δ / 2 * σ).trans_le (hG' s hs)
  -- `x` and a multiple of the root of the energy together do not grow
  have hanti : AntitoneOn (fun s => x s + 2 * D * √(E s + δ * σ)) (Icc 0 s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s₁) ?_ ?_ ?_
    · exact (hxc.mono hsub).add (continuousOn_const.mul
        ((hEc.mono hsub).add continuousOn_const).sqrt)
    all_goals
      rw [interior_Icc]
      intro s hs
      have h := (hxd s (hsub' hs)).fun_add (((((hEd s (hsub' hs)).add_const (δ * σ)).sqrt
        (hG s (hsub (Ioo_subset_Icc_self hs))).ne').const_mul (2 * D)))
    · exact h.differentiableAt.differentiableWithinAt
    · rw [h.deriv]
      set G := E s + δ * σ with hGdef
      have hG0 : 0 < G := hG s (hsub (Ioo_subset_Icc_self hs))
      have h7 : C * (2 * σ ^ 2) ≤ δ / 2 * σ := by
        have h6 : σ * (4 * C) ≤ δ := (le_div_iff₀ (by positivity)).1 (hσκ.trans (min_le_left _ _))
        nlinarith
      have h3' : G ≤ C * e s := by
        have h4 := hiso s (hsub' hs)
        have h5 := hbelow s hs
        have h8 : σ * (2 * δ) ≤ σ * (m - x s) := mul_le_mul_of_nonneg_left (by linarith) hσ.le
        have h9 := mul_pos hδ hσ
        rw [hGdef]
        linarith
      have h3'' : C * (e s + 2 * σ ^ 2) ≤ D * e s := by
        have := hG' s (hsub (Ioo_subset_Icc_self hs))
        rw [hD]
        linarith
      have h3 : G ≤ D * e s := h3'.trans ((by gcongr; exact le_add_of_nonneg_right (by positivity) :
        C * e s ≤ C * (e s + 2 * σ ^ 2)).trans h3'')
      have h4 : 0 < √G := Real.sqrt_pos.2 hG0
      have h5 : y s ≤ √(D * e s) := Real.le_sqrt_of_sq_le ((hy s (hsub' hs)).trans h3'')
      have h6 : √G ≤ √(D * e s) := Real.sqrt_le_sqrt h3
      have h7 : √(D * e s) * √(D * e s) = D * e s := Real.mul_self_sqrt (hG0.le.trans h3)
      have h8 : √(D * e s) * √G ≤ D * e s :=
        (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)).trans_eq h7
      have h9 : √(D * e s) ≤ D * e s / √G := (le_div_iff₀ h4).2 h8
      have h10 : 2 * D * (-e s / (2 * √G)) = -(D * e s / √G) := by field_simp
      linarith
  have h3 := hanti (left_mem_Icc.2 h₁.1) (right_mem_Icc.2 h₁.1) h₁.1
  have h4 : m - 2 * δ ≤ x s₁ := h₂
  have h5 : 2 * D * √(E 0 + δ * σ) ≤ δ := by
    have h6 : E 0 + δ * σ ≤ δ ^ 2 / (4 * D ^ 2) := by
      have h7 := hE.trans (min_le_right _ _)
      have h8 := hσκ.trans (min_le_right _ _)
      calc E 0 + δ * σ ≤ δ ^ 2 / (4 * D ^ 2 * (1 + δ)) + δ * (δ ^ 2 / (4 * D ^ 2 * (1 + δ))) := by
            gcongr
        _ = δ ^ 2 / (4 * D ^ 2) := by field_simp
    have h9 : √(E 0 + δ * σ) ≤ δ / (2 * D) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, h6.trans_eq ?_⟩
      field_simp
      ring
    calc 2 * D * √(E 0 + δ * σ) ≤ 2 * D * (δ / (2 * D)) := by gcongr
      _ = δ := by field_simp
  have h6 : 0 ≤ 2 * D * √(E s₁ + δ * σ) := by positivity
  simp only at h3
  linarith

end SymplecticKhovanov

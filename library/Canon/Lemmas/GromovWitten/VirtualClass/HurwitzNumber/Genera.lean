/-
Coefficients of products of series, by the genera of the vertices of a graph.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficients by genera

The numbers of branch points at the vertices of a graph are given by the genera of the vertices.  So
a coefficient of a product of series over the vertices is a sum over the genera.

## Main results

* `GromovWitten.coeff_prod_mul_coeff_prod`
-/

open Finset

namespace GromovWitten

/-- **Coefficients by genera.**  The series `F v` have coefficients in the degrees `2 h + m v - 2`
only. -/
theorem coeff_prod_mul_coeff_prod {a b g d e j k : ℕ} {F : Fin a ⊕ Fin b → PowerSeries ℂ}
    {m : Fin a ⊕ Fin b → ℕ} (hm : ∀ v, 2 ≤ m v)
    (hF : ∀ v r, PowerSeries.coeff r (F v) ≠ 0 → ∃ h, r + 2 = 2 * h + m v)
    (h₁ : ∑ u, m (.inl u) = d + e) (h₂ : ∑ u, m (.inr u) = d + e) (he : a + b ≤ e + 1)
    (hr : j + k + 2 = 2 * g + 2 * d) :
    PowerSeries.coeff j (∏ u, F (.inl u)) * PowerSeries.coeff k (∏ u, F (.inr u)) =
      ∑ h : Fin a ⊕ Fin b → Fin (g + 1) with (∑ v, (h v : ℕ)) + e + 1 = g + a + b,
        if ∑ u, (2 * (h (.inl u) : ℕ) + m (.inl u) - 2) = j then
          ∏ v, PowerSeries.coeff (2 * h v + m v - 2) (F v) else 0 := by
  rw [PowerSeries.coeff_prod, PowerSeries.coeff_prod, sum_mul_sum, ← sum_product', ← sum_filter]
  symm
  have hsum (h : Fin a ⊕ Fin b → ℕ) :
      ∑ u, (2 * h (.inl u) + m (.inl u) - 2) + ∑ u, (2 * h (.inr u) + m (.inr u) - 2) +
        2 * (a + b) = 2 * (∑ v, h v + d + e) := by
    have h1 (v) : 2 * h v + m v - 2 + 2 = 2 * h v + m v := by have := hm v; omega
    have h2 := sum_congr (M := ℕ) rfl fun u (_ : u ∈ univ) => h1 (.inl u)
    have h3 := sum_congr (M := ℕ) rfl fun u (_ : u ∈ univ) => h1 (.inr u)
    simp only [sum_add_distrib, ← mul_sum, h₁, h₂, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at h2 h3
    rw [Fintype.sum_sum_type]
    omega
  refine sum_of_injOn (fun h =>
    (Finsupp.equivFunOnFinite.symm fun u => 2 * h (.inl u) + m (.inl u) - 2,
      Finsupp.equivFunOnFinite.symm fun u => 2 * h (.inr u) + m (.inr u) - 2)) ?_ ?_ ?_ ?_
  · intro h _ h' _ hh
    have h1 : ∀ v, 2 * (h v : ℕ) + m v - 2 = 2 * h' v + m v - 2 := fun v => by
      obtain u | u := v
      exacts [DFunLike.congr_fun (congrArg Prod.fst hh) u,
        DFunLike.congr_fun (congrArg Prod.snd hh) u]
    exact funext fun v => Fin.ext (by have := hm v; have := h1 v; omega)
  · intro h hh
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hh
    have := hsum fun v => h v
    simp only [coe_product, Set.mem_prod, mem_coe, mem_finsuppAntidiag, subset_univ, and_true]
    exact ⟨hh.2, by simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; omega⟩
  · rintro ⟨l, l'⟩ hl hn
    by_contra h0
    simp only [mem_product, mem_finsuppAntidiag, subset_univ, and_true] at hl
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    have h3 : ∀ v, ∃ h, Sum.elim l l' v + 2 = 2 * h + m v := by
      rintro (u | u)
      exacts [hF _ _ (prod_ne_zero_iff.1 h1 u (mem_univ u)),
        hF _ _ (prod_ne_zero_iff.1 h2 u (mem_univ u))]
    choose h hh using h3
    have h4 : ∀ v, 2 * h v + m v - 2 = Sum.elim l l' v := fun v => by have := hh v; omega
    have := hsum h
    simp only [h4, Sum.elim_inl, Sum.elim_inr, hl.1, hl.2] at this
    have h5 (v) : h v < g + 1 := by
      have := single_le_sum (fun v _ => Nat.zero_le (h v)) (mem_univ v)
      omega
    refine hn ⟨fun v => ⟨h v, h5 v⟩, ?_, ?_⟩
    · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq, h4, Sum.elim_inl,
        hl.1, and_true]
      omega
    · exact Prod.ext (Finsupp.ext fun u => h4 (.inl u)) (Finsupp.ext fun u => h4 (.inr u))
  · intro h _
    rw [Fintype.prod_sum_type]
    rfl

end GromovWitten

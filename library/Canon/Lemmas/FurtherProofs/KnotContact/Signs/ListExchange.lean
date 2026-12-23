/-
Segments that exchange two lists which span the cokernel of a linear map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SpanningLists
import Mathlib.Tactic.LinearCombination

/-!
# Exchanging lists

Let `ψ` and `χ` be independent lists of vectors of one length that span the cokernel of a linear map
`D`, and let `a` and `b` be lists of values of `D`, independent of them and of each other.  The
segments from `(ψ, a)` to `(b, a + χ)` and from there to `(χ, b)` consist of independent lists that
span the cokernel.

## Main results

* `KnotContact.IsSpanning.exchange_left`, `KnotContact.IsSpanning.exchange_right`: the segments.
-/

open Module Set

noncomputable section

namespace KnotContact

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {D : U → T} {m k : ℕ} {ψ : Fin m → T} {φ : Fin k → T}

/-- Independent vectors of which the span and the values of `D` contain a spanning list. -/
theorem IsSpanning.of_mem_sup (hD : IsLinearMap ℝ fun u : U0 => D u) (h : IsSpanning D U0 T0 ψ)
    (hφ : ∀ j, φ j ∈ T0)
    (hψφ : ∀ j, ψ j ∈ LinearMap.range (IsLinearMap.mk' _ hD) ⊔ Submodule.span ℝ (range φ))
    (hind : ∀ p : Fin k → ℝ, ∑ j, p j • φ j = 0 → p = 0) : IsSpanning D U0 T0 φ := by
  refine ⟨hφ, fun f hf => ?_, hind⟩
  obtain ⟨u, hu, p, rfl⟩ := h.exists_eq f hf
  have h1 : D u + ∑ j, p j • ψ j ∈
      LinearMap.range (IsLinearMap.mk' _ hD) ⊔ Submodule.span ℝ (range φ) :=
    Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨u, hu⟩, rfl⟩)
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hψφ j))
  obtain ⟨-, ⟨v, rfl⟩, g, hg, hvg⟩ := Submodule.mem_sup.1 h1
  obtain ⟨p', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hg
  exact ⟨v, v.2, p', hvg⟩

variable {ψ χ a b : Fin m → T} {S : Submodule ℝ T}

/-- The coefficients of `a` and `b` in a relation vanish. -/
private theorem coeff_eq_zero (hψS : ∀ j, ψ j ∈ S) (hχS : ∀ j, χ j ∈ S)
    (haS : ∀ c : Fin m → ℝ, ∑ j, c j • a j ∈ S → c = 0)
    (hbS : ∀ c : Fin m → ℝ, ∑ j, c j • b j ∈ S ⊔ Submodule.span ℝ (range a) → c = 0)
    {x y z w : Fin m → ℝ}
    (h : ∑ j, (x j • ψ j + y j • b j + z j • a j + w j • χ j) = 0) :
    y = 0 ∧ z = 0 ∧ ∑ j, x j • ψ j + ∑ j, w j • χ j = 0 := by
  simp only [Finset.sum_add_distrib] at h
  have hx : ∑ j, x j • ψ j ∈ S := S.sum_mem fun j _ => S.smul_mem _ (hψS j)
  have hw : ∑ j, w j • χ j ∈ S := S.sum_mem fun j _ => S.smul_mem _ (hχS j)
  have hz : ∑ j, z j • a j ∈ Submodule.span ℝ (range a) := Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
  have hy : y = 0 := hbS y (by
    have e : ∑ j, y j • b j = -(∑ j, x j • ψ j + ∑ j, w j • χ j) - ∑ j, z j • a j := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (S.neg_mem (S.add_mem hx hw)))
      (Submodule.mem_sup_right hz))
  subst hy
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
  have hz : z = 0 := haS z (by
    have e : ∑ j, z j • a j = -(∑ j, x j • ψ j + ∑ j, w j • χ j) := by
      rw [eq_neg_iff_add_eq_zero, ← h]
      abel
    rw [e]
    exact S.neg_mem (S.add_mem hx hw))
  subst hz
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
  exact ⟨rfl, rfl, h⟩

/-- The first segment. -/
theorem IsSpanning.exchange_left (hD : IsLinearMap ℝ fun u : U0 => D u) (hψ : IsSpanning D U0 T0 ψ)
    (hχ : IsSpanning D U0 T0 χ) (ha : ∀ j, a j ∈ T0 ∧ a j ∈ LinearMap.range (IsLinearMap.mk' _ hD))
    (hb : ∀ j, b j ∈ T0 ∧ b j ∈ LinearMap.range (IsLinearMap.mk' _ hD)) (hψS : ∀ j, ψ j ∈ S)
    (hχS : ∀ j, χ j ∈ S) (haS : ∀ c : Fin m → ℝ, ∑ j, c j • a j ∈ S → c = 0)
    (hbS : ∀ c : Fin m → ℝ, ∑ j, c j • b j ∈ S ⊔ Submodule.span ℝ (range a) → c = 0) (t : ℝ) :
    IsSpanning D U0 T0 fun j => (1 - t) • Fin.append ψ a j + t • Fin.append b (a + χ) j := by
  set φ : Fin (m + m) → T := fun j => (1 - t) • Fin.append ψ a j + t • Fin.append b (a + χ) j
    with hφdef
  have hl (j : Fin m) : φ (Fin.castAdd m j) = (1 - t) • ψ j + t • b j := by
    simp only [φ, Fin.append_left]
  have hr (j : Fin m) : φ (Fin.natAdd m j) = (1 - t) • a j + t • (a j + χ j) := by
    simp only [φ, Fin.append_right, Pi.add_apply]
  have hφ (j : Fin (m + m)) : φ j ∈ T0 := by
    induction j using Fin.addCases with
    | left j =>
      rw [hl]
      exact T0.add_mem (T0.smul_mem _ (hψ.mem j)) (T0.smul_mem _ (hb j).1)
    | right j =>
      rw [hr]
      exact T0.add_mem (T0.smul_mem _ (ha j).1)
        (T0.smul_mem _ (T0.add_mem (ha j).1 (hχ.mem j)))
  have hspan (j : Fin (m + m)) : φ j ∈ LinearMap.range (IsLinearMap.mk' _ hD) ⊔
      Submodule.span ℝ (range φ) :=
    Submodule.mem_sup_right (Submodule.subset_span (mem_range_self j))
  have hind (p : Fin (m + m) → ℝ) (hp : ∑ j, p j • φ j = 0) : p = 0 := by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib] at hp
    obtain ⟨h1, h2, h3⟩ := coeff_eq_zero (x := fun j => (1 - t) * p (Fin.castAdd m j))
      (y := fun j => t * p (Fin.castAdd m j)) (z := fun j => p (Fin.natAdd m j))
      (w := fun j => t * p (Fin.natAdd m j)) hψS hχS haS hbS (by
        rw [← hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl, hr]
        module)
    have h4 (j : Fin m) : p (Fin.natAdd m j) = 0 := congrFun h2 j
    simp only [h4, mul_zero, zero_smul, Finset.sum_const_zero, add_zero] at h3
    funext j
    induction j using Fin.addCases with
    | left j =>
      have h5 : (1 - t) * p (Fin.castAdd m j) = 0 := congrFun (hψ.eq_zero _ h3) j
      have h6 : t * p (Fin.castAdd m j) = 0 := congrFun h1 j
      rw [Pi.zero_apply]
      linear_combination h5 + h6
    | right j => exact h4 j
  by_cases ht : t = 1
  · refine hχ.of_mem_sup hD hφ (fun j => ?_) hind
    have h : χ j = φ (Fin.natAdd m j) - a j := by
      rw [hr, ht]
      module
    rw [h]
    exact Submodule.sub_mem _ (hspan _) (Submodule.mem_sup_left (ha j).2)
  · refine hψ.of_mem_sup hD hφ (fun j => ?_) hind
    have ht' : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have h : ψ j = (1 - t)⁻¹ • (φ (Fin.castAdd m j) - t • b j) := by
      rw [hl, add_sub_cancel_right, inv_smul_smul₀ ht']
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hspan _)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hb j).2)))

/-- The second segment. -/
theorem IsSpanning.exchange_right (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hχ : IsSpanning D U0 T0 χ) (ha : ∀ j, a j ∈ T0 ∧ a j ∈ LinearMap.range (IsLinearMap.mk' _ hD))
    (hb : ∀ j, b j ∈ T0 ∧ b j ∈ LinearMap.range (IsLinearMap.mk' _ hD)) (hχS : ∀ j, χ j ∈ S)
    (haS : ∀ c : Fin m → ℝ, ∑ j, c j • a j ∈ S → c = 0)
    (hbS : ∀ c : Fin m → ℝ, ∑ j, c j • b j ∈ S ⊔ Submodule.span ℝ (range a) → c = 0) (t : ℝ) :
    IsSpanning D U0 T0 fun j => (1 - t) • Fin.append b (a + χ) j + t • Fin.append χ b j := by
  set φ : Fin (m + m) → T := fun j => (1 - t) • Fin.append b (a + χ) j + t • Fin.append χ b j
    with hφdef
  have hl (j : Fin m) : φ (Fin.castAdd m j) = (1 - t) • b j + t • χ j := by
    simp only [φ, Fin.append_left]
  have hr (j : Fin m) : φ (Fin.natAdd m j) = (1 - t) • (a j + χ j) + t • b j := by
    simp only [φ, Fin.append_right, Pi.add_apply]
  have hφ (j : Fin (m + m)) : φ j ∈ T0 := by
    induction j using Fin.addCases with
    | left j =>
      rw [hl]
      exact T0.add_mem (T0.smul_mem _ (hb j).1) (T0.smul_mem _ (hχ.mem j))
    | right j =>
      rw [hr]
      exact T0.add_mem (T0.smul_mem _ (T0.add_mem (ha j).1 (hχ.mem j))) (T0.smul_mem _ (hb j).1)
  have hspan (j : Fin (m + m)) : φ j ∈ LinearMap.range (IsLinearMap.mk' _ hD) ⊔
      Submodule.span ℝ (range φ) :=
    Submodule.mem_sup_right (Submodule.subset_span (mem_range_self j))
  have hind (p : Fin (m + m) → ℝ) (hp : ∑ j, p j • φ j = 0) : p = 0 := by
    rw [Fin.sum_univ_add, ← Finset.sum_add_distrib] at hp
    obtain ⟨h1, h2, h3⟩ := coeff_eq_zero (x := 0)
      (y := fun j => (1 - t) * p (Fin.castAdd m j) + t * p (Fin.natAdd m j))
      (z := fun j => (1 - t) * p (Fin.natAdd m j))
      (w := fun j => t * p (Fin.castAdd m j) + (1 - t) * p (Fin.natAdd m j)) hχS hχS haS hbS (by
        rw [← hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl, hr, Pi.zero_apply]
        module)
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at h3
    have h4 (j : Fin m) : p (Fin.castAdd m j) = 0 ∧ p (Fin.natAdd m j) = 0 := by
      have h5 : (1 - t) * p (Fin.castAdd m j) + t * p (Fin.natAdd m j) = 0 := congrFun h1 j
      have h6 : (1 - t) * p (Fin.natAdd m j) = 0 := congrFun h2 j
      have h7 : t * p (Fin.castAdd m j) + (1 - t) * p (Fin.natAdd m j) = 0 :=
        congrFun (hχ.eq_zero _ h3) j
      have h8 : p (Fin.natAdd m j) = 0 := by
        linear_combination h6 + t * (h5 + h7) - (h7 - h6)
      exact ⟨by linear_combination h5 + h7 - h8, h8⟩
    funext j
    induction j using Fin.addCases with
    | left j => exact (h4 j).1
    | right j => exact (h4 j).2
  refine hχ.of_mem_sup hD hφ (fun j => ?_) hind
  by_cases ht : t = 0
  · have h : χ j = φ (Fin.natAdd m j) - a j := by
      rw [hr, ht]
      module
    rw [h]
    exact Submodule.sub_mem _ (hspan _) (Submodule.mem_sup_left (ha j).2)
  · have h : χ j = t⁻¹ • (φ (Fin.castAdd m j) - (1 - t) • b j) := by
      rw [hl, add_sub_cancel_left, inv_smul_smul₀ ht]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hspan _)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hb j).2)))

end KnotContact

end

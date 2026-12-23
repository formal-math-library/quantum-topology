/-
Closed elements of the wrong sign in complexes whose homology is as small as it can be.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.ALG.Basic

/-!
# Complexes with the smallest homology

Let a differential exchange the generators of the two signs.  The dimension of its homology is at
least the signed number of the generators.  If it is not greater, all homology has one sign, so
closed elements of the other one are boundaries.

## Main results

* `FurtherProofs.TautFoliation.mem_range_of_finrank_le`.
-/

open Finsupp Module

namespace FurtherProofs.TautFoliation

/-- A map that exchanges two complementary parts is exact at the smaller one if the homology is as
small as the parts allow. -/
private theorem inf_ker_le_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : V →ₗ[K] V} (hd : d ∘ₗ d = 0) {P N : Submodule K V}
    (hPN : IsCompl P N) (hP : P.map d ≤ N) (hN : N.map d ≤ P)
    (h : finrank K (LinearMap.ker d) + finrank K N ≤ finrank K (LinearMap.range d) + finrank K P) :
    N ⊓ LinearMap.ker d ≤ P.map d := by
  have h1 := LinearMap.finrank_range_add_finrank_ker d
  have h2 := Submodule.finrank_add_eq_of_isCompl hPN
  have h3 : finrank K (LinearMap.range d) = finrank K (P.map d) + finrank K (N.map d) := by
    rw [← Submodule.map_top, ← hPN.sup_eq_top, Submodule.map_sup,
      ← Submodule.finrank_sup_add_finrank_inf_eq, (hPN.disjoint.symm.mono hP hN).eq_bot,
      finrank_bot, add_zero]
  have h4 : finrank K (N.map d) + finrank K ↥(N ⊓ LinearMap.ker d) = finrank K N := by
    have := LinearMap.finrank_range_add_finrank_ker (d ∘ₗ N.subtype)
    rwa [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq N, Submodule.map_comap_subtype] at this
  refine (Submodule.eq_of_le_of_finrank_le (le_inf hP ?_) (by omega)).ge
  rintro _ ⟨v, -, rfl⟩
  exact LinearMap.congr_fun hd v

variable {X : Type*} [Fintype X] {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {s : X → ℤˣ}

/-- **Closed elements of the wrong sign are boundaries** if the homology is not greater than the
signed number of the generators. -/
theorem mem_range_of_finrank_le (hd : d ∘ₗ d = 0) (hs : ∀ x y, d (single x 1) y ≠ 0 → s y ≠ s x)
    {ε : ℤˣ}
    (h : (finrank (ZMod 2) (HeegaardFloer.differentialHomology d) : ℤ) ≤ ε * ∑ x, (s x : ℤ))
    {v : X →₀ ZMod 2} (hv : d v = 0) (hvs : ∀ x, v x ≠ 0 → s x ≠ ε) : v ∈ LinearMap.range d := by
  classical
  set E : Set X := {x | s x = ε}
  have hE (x) : x ∈ Eᶜ ↔ s x = -ε := Int.units_ne_iff_eq_neg
  set P := supported (ZMod 2) (ZMod 2) E
  set N := supported (ZMod 2) (ZMod 2) Eᶜ
  have hPN : IsCompl P N := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  have hP : P.map d ≤ N := by
    rintro _ ⟨w, hw, rfl⟩
    exact FloerAnalysis.Counts.apply_mem_supported (s := E) (t := Eᶜ)
      (fun x hx y hy hyE => hs x y hy (Eq.trans hyE (Eq.symm hx))) hw
  have hN : N.map d ≤ P := by
    rintro _ ⟨w, hw, rfl⟩
    refine FloerAnalysis.Counts.apply_mem_supported (s := Eᶜ) (t := E) (fun x hx y hy => ?_) hw
    by_contra hy'
    exact hs x y hy (((hE y).1 hy').trans ((hE x).1 hx).symm)
  have hcP : finrank (ZMod 2) P = (Finset.univ.filter fun x => s x = ε).card := by
    rw [(supportedEquivFinsupp E).finrank_eq, finrank_finsupp_self, Fintype.card_subtype]
    rfl
  have hcN : finrank (ZMod 2) N = (Finset.univ.filter fun x => ¬ s x = ε).card := by
    rw [(supportedEquivFinsupp Eᶜ).finrank_eq, finrank_finsupp_self, Fintype.card_subtype]
    rfl
  have hH : finrank (ZMod 2) (HeegaardFloer.differentialHomology d) +
      finrank (ZMod 2) (LinearMap.range d) = finrank (ZMod 2) (LinearMap.ker d) := by
    rw [← (Submodule.comapSubtypeEquivOfLe (LinearMap.range_le_ker_iff.2 hd)).finrank_eq]
    exact Submodule.finrank_quotient_add_finrank _
  have hsum : ε * ∑ x, (s x : ℤ) = (finrank (ZMod 2) P : ℤ) - finrank (ZMod 2) N := by
    have h1 (x) : (ε : ℤ) * s x = if s x = ε then 1 else -1 := by
      split_ifs with hx
      · rw [hx, ← Units.val_mul, Int.units_mul_self, Units.val_one]
      · rw [(hE x).1 hx, Units.val_neg, mul_neg, ← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hcP, hcN, Finset.mul_sum, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_ite]
    simp [sub_eq_add_neg]
  obtain ⟨w, -, hw⟩ := inf_ker_le_map hd hPN hP hN (by omega)
    ⟨(mem_supported _ _).2 fun x hx => hvs x (mem_support_iff.1 hx), hv⟩
  exact ⟨w, hw⟩

end FurtherProofs.TautFoliation

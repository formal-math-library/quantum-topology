/-
Alternating sums of maps of formal combinations.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Basic

/-!
# Alternating sums of maps

The alternating sums of the face maps of simplices, labels or levels commute when the maps do, and
two in a row are zero.

## Main results

* `FurtherNotions.alternatingSum_comm`, `FurtherNotions.alternatingSum_alternatingSum`.
* `FurtherNotions.alternatingSum_lmapDomain`: the effect of an extra degeneracy.
-/

open Finsupp Set

namespace FurtherNotions

variable {α β γ δ : Type} {m n : ℕ}

/-- The alternating sum on one simplex. -/
theorem alternatingSum_single (f : Fin n → α → β) (x : α) (k : ℤ) :
    alternatingSum f (single x k) = ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • single (f j x) k := by
  simp only [alternatingSum, LinearMap.sum_apply, LinearMap.smul_apply, lmapDomain_apply,
    mapDomain_single]

/-- Alternating sums of commuting maps commute. -/
theorem alternatingSum_comm {f : Fin m → β → δ} {g : Fin n → α → β} {f' : Fin m → α → γ}
    {g' : Fin n → γ → δ} (h : ∀ i j x, f i (g j x) = g' j (f' i x)) (z : α →₀ ℤ) :
    alternatingSum f (alternatingSum g z) = alternatingSum g' (alternatingSum f' z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x k =>
    simp only [alternatingSum_single, map_sum, map_smul, Finset.smul_sum, h]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- Two alternating sums of face maps in a row are zero. -/
theorem alternatingSum_alternatingSum {f : Fin (n + 1) → β → γ} {g : Fin (n + 2) → α → β}
    (h : ∀ i j : Fin (n + 1), i ≤ j → ∀ x, f i (g j.succ x) = f j (g i.castSucc x)) (z : α →₀ ℤ) :
    alternatingSum f (alternatingSum g z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single x k =>
    simp only [alternatingSum_single, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine WeightFiltration.sum_sum_eq_zero (fun j i => ((-1 : ℤ) ^ (j : ℕ) * (-1) ^ (i : ℕ)) •
      single (f i (g j x)) k) fun i j hij => ?_
    rw [h i j hij, ← add_smul]
    simp [pow_succ, mul_comm]

/-- The alternating sum of the faces of a degeneracy `t` whose face `0` is `g` and whose other faces
are degeneracies of the faces. -/
theorem alternatingSum_lmapDomain {f : Fin (n + 1) → α → β} {t : γ → α} {g : γ → β}
    {f' : Fin n → γ → δ} {t' : δ → β} (h₀ : ∀ x, f 0 (t x) = g x)
    (h : ∀ j x, f j.succ (t x) = t' (f' j x)) (z : γ →₀ ℤ) :
    alternatingSum f (lmapDomain ℤ ℤ t z) =
      lmapDomain ℤ ℤ g z - lmapDomain ℤ ℤ t' (alternatingSum f' z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero, sub_zero]
  | add a b ha hb => simp only [map_add, ha, hb, add_sub_add_comm]
  | single x k =>
    simp only [lmapDomain_apply, mapDomain_single, alternatingSum_single, map_sum, map_smul]
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib, h₀]
    simp [h, pow_succ]

/-- A map that commutes with the face maps commutes with their alternating sums. -/
theorem lmapDomain_alternatingSum {f : Fin n → α → β} {f' : Fin n → γ → δ} {g : β → δ} {g' : α → γ}
    (h : ∀ j x, g (f j x) = f' j (g' x)) (z : α →₀ ℤ) :
    lmapDomain ℤ ℤ g (alternatingSum f z) = alternatingSum f' (lmapDomain ℤ ℤ g' z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x k =>
    simp only [lmapDomain_apply, mapDomain_single, alternatingSum_single, mapDomain_finsetSum,
      mapDomain_smul, h]

/-- The image of a combination of members of `s` under a map from `s` to `t`. -/
theorem lmapDomain_mem_supported {f : α → β} {s : Set α} {t : Set β} (h : MapsTo f s t) {z : α →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ s) : lmapDomain ℤ ℤ f z ∈ supported ℤ ℤ t :=
  supported_mono (image_subset_iff.2 h)
    (lmapDomain_supported ℤ ℤ f s ▸ Submodule.mem_map_of_mem hz)

/-- The alternating sum of maps from `s` to `t` on a combination of members of `s`. -/
theorem alternatingSum_mem_supported {f : Fin n → α → β} {s : Set α} {t : Set β}
    (h : ∀ j, MapsTo (f j) s t) {z : α →₀ ℤ} (hz : z ∈ supported ℤ ℤ s) :
    alternatingSum f z ∈ supported ℤ ℤ t := by
  rw [alternatingSum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (lmapDomain_mem_supported (h j) hz)

end FurtherNotions

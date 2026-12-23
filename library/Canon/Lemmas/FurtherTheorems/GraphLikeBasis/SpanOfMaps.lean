/-
Spanning sets of lattices from maps of a lattice with a known spanning set.
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spanning sets of lattices given by maps

Let `L'` be spanned by vectors `b k` over a subring `O` of `ℂ`, some of them indexed by pairs
`(σ, j)`.  Linear maps `N j` that carry the vectors of the pairs to multiples of vectors `v σ`, with
an invertible matrix of factors, and reach every generator of a second lattice `L` from `L'` as the
factors of one index `j₀` do, show that the `v σ` span `L`, if they lie in `L`.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_range_eq_of_maps`
-/

open Submodule Set

namespace FurtherTheorems.GraphLikeBasis

variable {O : Subring ℂ} {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] {ι κ J : Type*} [Fintype J] [DecidableEq J] {L : Submodule O V}
  {L' : Submodule O V'}

/-- **Spanning sets from maps.**  The vectors `v σ` lie in `L` as images under `N₀` of the lattice
`L'`, and the maps `N j` show that they span it. -/
theorem span_range_eq_of_maps {b : κ → V'} (hb : span O (range b) = L')
    (htop : span ℂ (range b) = ⊤) (f : ι → J → κ) (j₀ : J) {v : ι → V} (N₀ : V' →ₗ[ℂ] V)
    (hN₀ : ∀ x ∈ L', N₀ x ∈ L) (h₀ : ∀ σ, ∃ u : Oˣ, N₀ (b (f σ j₀)) = (u : O) • v σ)
    (N : J → V' →ₗ[ℂ] V) (B : Matrix J J ℂ) (hB : ∀ j σ j', N j (b (f σ j')) = B j j' • v σ)
    (h0 : ∀ j k, (∀ σ j', f σ j' ≠ k) → N j (b k) = 0)
    (hsep : ∀ j (x : V), ∃ (y : V') (s : ℂ), s ≠ 0 ∧ N j y = s • x ∧ ∀ i ≠ j, N i y = 0)
    {G : Set V} (hG : span O G = L)
    (hy : ∀ x ∈ G, ∃ y ∈ L', ∃ u : Oˣ, ∀ j, N j y = B j j₀ • (u : O) • x) :
    span O (range v) = L := by
  have hcases (k : κ) : (∃ σ j', f σ j' = k) ∨ ∀ σ j', f σ j' ≠ k := by
    by_cases h : ∃ σ j', f σ j' = k
    · exact .inl h
    · exact .inr fun σ j' hk => h ⟨σ, j', hk⟩
  refine le_antisymm (span_le.2 ?_) (hG ▸ span_le.2 fun x hx => ?_)
  · rintro _ ⟨σ, rfl⟩
    obtain ⟨u, hu⟩ := h₀ σ
    have h : ((u⁻¹ : Oˣ) : O) • N₀ (b (f σ j₀)) = v σ := by
      rw [hu, smul_smul, Units.inv_mul, one_smul]
    exact h ▸ L.smul_mem _ (hN₀ _ (hb ▸ subset_span (mem_range_self _)))
  by_cases hx0 : x = 0
  · exact hx0 ▸ zero_mem _
  have hdet : IsUnit B.det := by
    refine isUnit_iff_ne_zero.2 fun hdet => ?_
    obtain ⟨θ, hθ, hθB⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.1 hθ
    obtain ⟨y, s, hs, hy₁, hy⟩ := hsep j₁ x
    have hz : ∑ j, θ j • N j = 0 := LinearMap.ext_on htop <| by
      rintro _ ⟨k, rfl⟩
      rcases hcases k with ⟨σ, j', rfl⟩ | hk
      · have h := congrFun hθB j'
        rw [Matrix.vecMul, dotProduct] at h
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, hB, smul_smul, ← Finset.sum_smul, h,
          Pi.zero_apply, zero_smul, LinearMap.zero_apply]
      · simp [h0 _ k hk]
    have h := LinearMap.congr_fun hz y
    rw [LinearMap.sum_apply, Finset.sum_eq_single j₁ (fun j _ hj => by
      rw [LinearMap.smul_apply, hy j hj, smul_zero]) (by simp), LinearMap.smul_apply, hy₁,
      smul_smul, LinearMap.zero_apply] at h
    exact (smul_ne_zero (mul_ne_zero hj₁ hs) hx0) h
  let T : V' →ₗ[ℂ] V := ∑ j, B⁻¹ j₀ j • N j
  have hT : ∀ y ∈ L', T y ∈ span O (range v) := by
    rw [← hb]
    refine fun y hy => span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨k, rfl⟩
      rcases hcases k with ⟨σ, j', rfl⟩ | hk
      · have h := congrFun (congrFun (Matrix.nonsing_inv_mul B hdet) j₀) j'
        rw [Matrix.mul_apply] at h
        have hT' : T (b (f σ j')) = (1 : Matrix J J ℂ) j₀ j' • v σ := by
          simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, hB, smul_smul,
            ← Finset.sum_smul, h]
        rw [hT', Matrix.one_apply]
        split_ifs
        · rw [one_smul]
          exact subset_span (mem_range_self σ)
        · rw [zero_smul]
          exact zero_mem _
      · simp [T, h0 _ k hk]
    · rw [map_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [map_add]
      exact add_mem hy hz
    · intro a y _ hy
      have : T (a • y) = a • T y := T.map_smul (a : ℂ) y
      rw [this]
      exact smul_mem _ _ hy
  obtain ⟨y, hyL, u, hu⟩ := hy x hx
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul B hdet) j₀) j₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hTy : T y = (u : O) • x := by
    simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, hu, smul_smul, ← Finset.sum_smul, h]
    rw [one_smul]
  have hux : ((u⁻¹ : Oˣ) : O) • T y = x := by
    rw [hTy, smul_smul, Units.inv_mul, one_smul]
  exact hux ▸ smul_mem _ _ (hT y hyL)

end FurtherTheorems.GraphLikeBasis

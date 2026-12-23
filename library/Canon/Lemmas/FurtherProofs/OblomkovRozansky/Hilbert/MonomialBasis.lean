/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeFlagHilbert
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bases of monomials of commuting pairs

A vector that generates under two commuting matrices of size `n` generates by the monomials
`X ^ a Y ^ b` with `a, b < n`, so `n` of these make a basis from it.

## Main results

* `OblomkovRozansky.exists_det_monomials_ne_zero`, and conversely
  `OblomkovRozansky.isCyclic_of_det_monomials_ne_zero`.
-/

noncomputable section

open Matrix

namespace OblomkovRozansky

variable {n : ℕ} {k : Type*} [Field k] {Z : Fin 2 → Matrix (Fin n) (Fin n) k} {v : Fin n → k}

/-- A power of a matrix of size `n` is a combination of the powers below `n`. -/
theorem pow_mem_span_pow_lt (M : Matrix (Fin n) (Fin n) k) (m : ℕ) :
    M ^ m ∈ Submodule.span k (Set.range fun i : Fin n => M ^ (i : ℕ)) := by
  cases n with
  | zero => exact (Subsingleton.elim (M ^ m) 0).symm ▸ Submodule.zero_mem _
  | succ n =>
    rw [pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' (n := n + 1)]
    · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩
    · refine (Polynomial.natDegree_modByMonic_lt _ M.charpoly_monic fun h => ?_).trans_eq ?_
      · have := M.charpoly_natDegree_eq_dim
        simp [h] at this
      · simp

/-- The monomials of small exponents generate. -/
theorem span_monomials_eq_top (hZ : Commute (Z 0) (Z 1)) (hv : IsCyclic Z v) :
    Submodule.span k (Set.range fun p : Fin n × Fin n =>
      (Z 0 ^ (p.1 : ℕ) * Z 1 ^ (p.2 : ℕ)) *ᵥ v) = ⊤ := by
  set W := Submodule.span k (Set.range fun p : Fin n × Fin n =>
    (Z 0 ^ (p.1 : ℕ) * Z 1 ^ (p.2 : ℕ)) *ᵥ v)
  have key : ∀ a b : ℕ, (Z 0 ^ a * Z 1 ^ b) *ᵥ v ∈ W := fun a b => by
    have h : ∀ i : Fin n, ∀ N ∈ Submodule.span k (Set.range fun j : Fin n => Z 1 ^ (j : ℕ)),
        (Z 0 ^ (i : ℕ) * N) *ᵥ v ∈ W := fun i N hN => by
      induction hN using Submodule.span_induction with
      | mem N hN =>
        obtain ⟨j, rfl⟩ := hN
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add, add_mulVec]; exact add_mem hx hy
      | smul c x _ hx => rw [Matrix.mul_smul, smul_mulVec]; exact W.smul_mem c hx
    have hM := pow_mem_span_pow_lt (Z 0) a
    generalize Z 0 ^ a = M at hM ⊢
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨i, rfl⟩ := hM
      exact h i _ (pow_mem_span_pow_lt _ _)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, add_mulVec]; exact add_mem hx hy
    | smul c x _ hx => rw [Matrix.smul_mul, smul_mulVec]; exact W.smul_mem c hx
  refine hv W (by simpa using key 0 0) fun a x hx => ?_
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    dsimp only
    rw [mulVec_mulVec]
    fin_cases a
    · show (Z 0 * _) *ᵥ v ∈ W
      rw [← mul_assoc, ← pow_succ']
      exact key _ _
    · show (Z 1 * _) *ᵥ v ∈ W
      rw [← mul_assoc, ← (hZ.pow_left _).eq, mul_assoc, ← pow_succ']
      exact key _ _
  | zero => simp
  | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mulVec_smul]; exact W.smul_mem c hx

/-- Some `n` monomials make a basis from the vector. -/
theorem exists_det_monomials_ne_zero (hZ : Commute (Z 0) (Z 1)) (hv : IsCyclic Z v) :
    ∃ u : Fin n → Fin n × Fin n, (Matrix.of fun i j =>
      ((Z 0 ^ ((u j).1 : ℕ) * Z 1 ^ ((u j).2 : ℕ)) *ᵥ v) i).det ≠ 0 := by
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq k
    (Set.range fun p : Fin n × Fin n => (Z 0 ^ (p.1 : ℕ) * Z 1 ^ (p.2 : ℕ)) *ᵥ v)
  have hn : n = Module.finrank k (Submodule.span k (Set.range fun p : Fin n × Fin n =>
      (Z 0 ^ (p.1 : ℕ) * Z 1 ^ (p.2 : ℕ)) *ᵥ v)) := by
    rw [span_monomials_eq_top hZ hv, finrank_top, Module.finrank_fin_fun]
  choose u hu using hf
  refine ⟨u ∘ Fin.cast hn,
    ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero⟩
  have h : (Matrix.of fun i j => ((Z 0 ^ (((u ∘ Fin.cast hn) j).1 : ℕ) *
      Z 1 ^ (((u ∘ Fin.cast hn) j).2 : ℕ)) *ᵥ v) i).col = f ∘ Fin.cast hn := funext fun j => hu _
  rw [h]
  exact hli.comp _ (Fin.cast_injective hn)

/-- A vector from which some monomials make a basis generates. -/
theorem isCyclic_of_det_monomials_ne_zero {u : Fin n → ℕ × ℕ} (hu : (Matrix.of fun i j =>
    ((Z 0 ^ (u j).1 * Z 1 ^ (u j).2) *ᵥ v) i).det ≠ 0) : IsCyclic Z v := fun W hv hW => by
  have hpow : ∀ a (m : ℕ), ∀ w ∈ W, (Z a ^ m) *ᵥ w ∈ W := fun a m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro w hw
      rw [pow_succ, ← mulVec_mulVec]
      exact ih _ (hW a w hw)
  have hspan := LinearIndependent.span_eq_top_of_card_eq_finrank'
    (linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu.isUnit)) (by simp)
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have := hpow 0 (u j).1 _ (hpow 1 (u j).2 _ hv)
  rwa [mulVec_mulVec] at this

/-- Ring homomorphisms preserve the determinant of a family of monomials. -/
theorem map_det_monomials {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (X Y : Matrix (Fin n) (Fin n) A) (v : Fin n → A) (u : Fin n → ℕ × ℕ) :
    ψ (Matrix.of fun i j => ((X ^ (u j).1 * Y ^ (u j).2) *ᵥ v) i).det = (Matrix.of fun i j =>
      ((ψ.mapMatrix X ^ (u j).1 * ψ.mapMatrix Y ^ (u j).2) *ᵥ (ψ ∘ v)) i).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [← map_pow, ← map_mul]
  exact RingHom.map_mulVec ψ _ v i

end OblomkovRozansky

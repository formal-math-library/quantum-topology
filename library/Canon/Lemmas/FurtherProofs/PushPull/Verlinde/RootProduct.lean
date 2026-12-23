/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.Verlinde.AlcoveComplex.Characters
import Canon.Lemmas.Verlinde.LevelWeights

/-!
# The product over the roots at a weight of a level

At the points of the maximal torus where the Verlinde ring of level `k` is evaluated no root is one,
and the product of `1 - e^β` over all roots is the trace of the projector of the point times the
index of the lattice of the translations of the level: the factors of `β` and `-β` give the square
of twice a sine.

## Main results

* `Verlinde.torusCharacter_toWeight_ne_one`
* `Verlinde.prod_one_sub_torusCharacter`
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace Verlinde

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ)

include hC

/-- The factors of a root and of its negative at a weight. -/
theorem one_sub_torusCharacter_mul (σ β : I → ℤ) :
    (1 - torusCharacter C k (C.toWeight β) σ) * (1 - torusCharacter C k (C.toWeight (-β)) σ) =
      ((2 * Real.sin (Real.pi * (2 * (C.form β (σ + C.rho) : ℝ)) /
        ((C.rootNorm C.highestRoot : ℝ) * ((k : ℝ) + (C.dualCoxeterNumber : ℝ))))) ^ 2 : ℝ) := by
  set x : ℝ := Real.pi * (2 * (C.form β (σ + C.rho) : ℝ)) /
    ((C.rootNorm C.highestRoot : ℝ) * ((k : ℝ) + (C.dualCoxeterNumber : ℝ))) with hx
  have h1 : torusCharacter C k (C.toWeight β) σ = Complex.exp (x * Complex.I) ^ 2 := by
    rw [AlcoveComplex.torusCharacter_eq_character, AlcoveComplex.character_toWeight hC,
      ← Complex.exp_nat_mul, hx]
    push_cast
    ring_nf
  have h2 : torusCharacter C k (C.toWeight (-β)) σ = Complex.exp (-x * Complex.I) ^ 2 := by
    rw [AlcoveComplex.torusCharacter_eq_character, AlcoveComplex.character_toWeight hC,
      ← Complex.exp_nat_mul, hx, form_neg_left]
    push_cast
    ring_nf
  have h3 : Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  rw [h1, h2]
  push_cast
  rw [Complex.sin]
  linear_combination (Complex.exp (x * Complex.I) * Complex.exp (-x * Complex.I) + 1) * h3 -
    (Complex.exp (x * Complex.I) - Complex.exp (-x * Complex.I)) ^ 2 * Complex.I_sq - 2 * h3

/-- The characters of the roots at a weight of the level are not one. -/
theorem torusCharacter_toWeight_ne_one {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) {β : I → ℤ}
    (hβ : β ∈ C.roots) : torusCharacter C k (C.toWeight β) σ ≠ 1 := by
  have key {β : I → ℤ} (hβ : β ∈ C.positiveRoots) :
      (1 - torusCharacter C k (C.toWeight β) σ) *
        (1 - torusCharacter C k (C.toWeight (-β)) σ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := LevelWeights.form_lt C k hσ hβ
    have h0' : (0 : ℝ) < 2 * (C.form β (σ + C.rho) : ℝ) := by exact_mod_cast h0
    have h1' : 2 * (C.form β (σ + C.rho) : ℝ) <
        (C.rootNorm C.highestRoot : ℝ) * ((k : ℝ) + (C.dualCoxeterNumber : ℝ)) := by
      rw [mul_comm (C.rootNorm C.highestRoot : ℝ)]
      exact_mod_cast h1
    rw [one_sub_torusCharacter_mul hC, Complex.ofReal_ne_zero]
    have := Real.pi_pos
    refine pow_ne_zero 2 (mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne')
    · exact div_pos (mul_pos this h0') (h0'.trans h1')
    · rw [div_lt_iff₀ (h0'.trans h1')]
      exact mul_lt_mul_of_pos_left h1' this
  intro h
  rcases hC.1.nonneg_or_nonpos_of_mem_roots hβ with h0 | h0
  · exact key ⟨hβ, h0⟩ (by rw [h, sub_self, zero_mul])
  · exact key ⟨C.neg_mem_roots hβ, neg_nonneg.2 h0⟩ (by rw [neg_neg, h, sub_self, mul_zero])

/-- The index of the lattice of the translations of the level is not zero. -/
theorem latticeIndex_ne_zero : ((k : ℝ) + (C.dualCoxeterNumber : ℝ)) ^ Fintype.card I *
    (C.cartan.det : ℝ) * ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ)) ≠ 0 := by
  have hN : (C.rootNorm C.highestRoot : ℝ) ≠ 0 :=
    Int.cast_ne_zero.2 (C.rootNorm_pos_of_mem_roots (AlcoveComplex.highestRoot_mem hC)).ne'
  have hd : (C.cartan.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hC.1.det_cartan_pos.ne'
  have hκ : (k : ℝ) + (C.dualCoxeterNumber : ℝ) ≠ 0 :=
    (add_pos_of_nonneg_of_pos k.cast_nonneg (Nat.cast_pos.2 (Nat.succ_pos _))).ne'
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) hd) (Finset.prod_ne_zero_iff.2 fun i _ =>
    div_ne_zero hN (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne')))

/-- **The product over the roots** of `1 - e^β` at a weight is the trace of its projector times the
index of the lattice of the translations of the level. -/
theorem prod_one_sub_torusCharacter (σ : I → ℤ) :
    ∏ β ∈ hC.1.finite_roots.toFinset, (1 - torusCharacter C k (C.toWeight β) σ) =
      (projectorTrace C k σ * (((k : ℝ) + (C.dualCoxeterNumber : ℝ)) ^ Fintype.card I *
        (C.cartan.det : ℝ) *
          ∏ i, (C.rootNorm C.highestRoot : ℝ) / (2 * (C.d i : ℝ))) : ℝ) := by
  have hfin := hC.1.finite_positiveRoots
  have hroots : hC.1.finite_roots.toFinset =
      hfin.toFinset ∪ hfin.toFinset.image Neg.neg := by
    ext β
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_image]
    refine ⟨fun hβ => (hC.1.nonneg_or_nonpos_of_mem_roots hβ).imp (fun h => ⟨hβ, h⟩) fun h =>
      ⟨-β, ⟨C.neg_mem_roots hβ, neg_nonneg.2 h⟩, neg_neg β⟩, ?_⟩
    rintro (hβ | ⟨γ, hγ, rfl⟩)
    exacts [hβ.1, C.neg_mem_roots hγ.1]
  have hdisj : Disjoint hfin.toFinset (hfin.toFinset.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro β hβ hβ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hβ'
    rw [Set.Finite.mem_toFinset] at hβ hγ
    exact ne_zero_of_mem_roots hγ.1 (le_antisymm (neg_nonneg.1 hβ.2) hγ.2)
  rw [hroots, Finset.prod_union hdisj, Finset.prod_image neg_injective.injOn,
    ← Finset.prod_mul_distrib, projectorTrace, div_mul_cancel₀,
    finprod_mem_eq_finite_toFinset_prod _ hfin, Complex.ofReal_prod]
  · exact Finset.prod_congr rfl fun β _ => one_sub_torusCharacter_mul hC k σ β
  · exact latticeIndex_ne_zero hC k

end Verlinde

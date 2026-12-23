/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineFactor

/-!
# The sum of two symbols on a product

Two symbols `c` and `d` on spaces `X` and `Y` give the symbol
`[[c ⊗ 1, -1 ⊗ dᴴ], [1 ⊗ d, cᴴ ⊗ 1]]` on `X × Y`.

## Main results

* `KTheory.CompactThom.sumSymbol`: the symbol.
* `KTheory.IsProperSymbol.sum`: it is a proper symbol when the two are.
-/

open Filter Matrix Topology
open scoped Kronecker

namespace KTheory

variable {G X Y ι κ ι' κ' : Type*}

namespace CompactThom

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']

/-- The symbol `[[c ⊗ 1, -1 ⊗ dᴴ], [1 ⊗ d, cᴴ ⊗ 1]]` on a product. -/
def sumSymbol (c : X → Matrix κ ι ℂ) (d : Y → Matrix κ' ι' ℂ) (p : X × Y) :
    Matrix ((κ × ι') ⊕ (ι × κ')) ((ι × ι') ⊕ (κ × κ')) ℂ :=
  fromBlocks (c p.1 ⊗ₖ 1) (-(1 ⊗ₖ (d p.2)ᴴ)) (1 ⊗ₖ d p.2) ((c p.1)ᴴ ⊗ₖ 1)

end CompactThom

open CompactThom

variable [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] [Fintype κ']
  [DecidableEq κ'] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {c : X → Matrix κ ι ℂ}
  {q : X → ℝ} {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ} {d : Y → Matrix κ' ι' ℂ}
  {r : Y → ℝ}

/-- The sum of two proper symbols is a proper symbol. -/
theorem IsProperSymbol.sum [T2Space X] [T2Space Y] (hc : IsProperSymbol ρ π c q)
    (hd : IsProperSymbol ρ' π' d r) :
    IsProperSymbol (blockRep (tensorRep ρ ρ') (tensorRep π π'))
      (blockRep (tensorRep π ρ') (tensorRep ρ π')) (sumSymbol c d) fun p => q p.1 + r p.2 where
  continuous_symbol := by
    have h₁ := hc.continuous_symbol.comp (continuous_fst (Y := Y))
    have h₂ := hd.continuous_symbol.comp (continuous_snd (X := X))
    refine Continuous.matrix_fromBlocks ?_ (Continuous.neg ?_) ?_ ?_ <;>
      refine continuous_matrix fun i j => ?_
    · exact (h₁.matrix_elem _ _).mul continuous_const
    · exact continuous_const.mul (h₂.matrix_conjTranspose.matrix_elem _ _)
    · exact continuous_const.mul (h₂.matrix_elem _ _)
    · exact (h₁.matrix_conjTranspose.matrix_elem _ _).mul continuous_const
  continuous_norm := (hc.continuous_norm.comp continuous_fst).add
    (hd.continuous_norm.comp continuous_snd)
  nonneg p := add_nonneg (hc.nonneg _) (hd.nonneg _)
  tendsto := by
    rw [coclosedCompact_eq_cocompact, ← Filter.coprod_cocompact, Filter.coprod, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun p => le_add_of_nonneg_right (hd.nonneg p.2)) ?_
      exact (coclosedCompact_eq_cocompact (X := X) ▸ hc.tendsto).comp tendsto_comap
    · refine tendsto_atTop_mono (fun p => le_add_of_nonneg_left (hc.nonneg p.1)) ?_
      exact (coclosedCompact_eq_cocompact (X := Y) ▸ hd.tendsto).comp tendsto_comap
  conjTranspose_mul p := by
    simp only [sumSymbol, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
      conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.neg_mul,
      Matrix.mul_neg, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc.conjTranspose_mul,
      hc.mul_conjTranspose, hd.conjTranspose_mul, hd.mul_conjTranspose]
    simp [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, smul_kronecker, kronecker_smul,
      add_smul, add_comm]
  mul_conjTranspose p := by
    simp only [sumSymbol, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_neg,
      conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.neg_mul,
      Matrix.mul_neg, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc.conjTranspose_mul,
      hc.mul_conjTranspose, hd.conjTranspose_mul, hd.mul_conjTranspose]
    simp [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, smul_kronecker, kronecker_smul,
      add_smul, add_comm]
  equivariant g p := by
    simp only [sumSymbol, blockRep_apply, tensorRep_apply, fromBlocks_multiply, Prod.smul_fst,
      Prod.smul_snd, Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_neg,
      Matrix.neg_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hc.equivariant,
      hc.equivariant_conjTranspose, hd.equivariant, hd.equivariant_conjTranspose, neg_zero,
      zero_add]
  invariant g p := by
    simp only [Prod.smul_fst, Prod.smul_snd, hc.invariant, hd.invariant]

end KTheory

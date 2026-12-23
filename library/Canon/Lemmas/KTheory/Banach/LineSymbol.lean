/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Collapse
import Canon.Lemmas.KTheory.Banach.SymbolClass

/-!
# The symbol that extends a symbol by a line

A symbol `m` on a space and the line of a character `χ` give the symbol
`[[z, -mᴴ], [m, z̄]]` on the product, the tensor product with the symbol `z` of the line.

## Main results

* `KTheory.charTwist`: a representation multiplied by a character.
* `KTheory.lineSymbol`: the extended symbol.
* `KTheory.IsProperSymbol.lineSymbol`: it is a proper symbol.
-/

open Filter Matrix Topology
open scoped ComplexConjugate OnePoint

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle) {X : Type*}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A representation multiplied by a character. -/
noncomputable def charTwist (π : G →* Matrix κ κ ℂ) : G →* Matrix κ κ ℂ where
  toFun g := (χ g : ℂ) • π g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]

/-- The values of a twisted representation. -/
@[simp]
theorem charTwist_apply (π : G →* Matrix κ κ ℂ) (g : G) :
    charTwist χ π g = (χ g : ℂ) • π g := rfl

/-- A twisted continuous representation is continuous. -/
theorem continuous_charTwist {π : G →* Matrix κ κ ℂ} (hπ : Continuous π) :
    Continuous (charTwist χ π) :=
  (continuous_subtype_val.comp χ.continuous).smul hπ

/-- The symbol `[[z, -mᴴ], [m, z̄]]` on the product with the line. -/
noncomputable def lineSymbol (m : X → Matrix κ ι ℂ) (p : WeightLine χ × X) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks (WeightLine.toComplex χ p.1 • 1) (-(m p.2)ᴴ) (m p.2)
    (conj (WeightLine.toComplex χ p.1) • 1)

/-- The function of the extended symbol. -/
noncomputable def lineNorm (q : X → ℝ) (p : WeightLine χ × X) : ℝ :=
  ‖WeightLine.toComplex χ p.1‖ ^ 2 + q p.2

variable [TopologicalSpace X] [MulAction G X] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
  {m : X → Matrix κ ι ℂ} {q : X → ℝ}

/-- The extended symbol is a proper symbol from `ρ ⊕ χπ` to `χρ ⊕ π`. -/
theorem IsProperSymbol.lineSymbol [T2Space X] (hm : IsProperSymbol ρ π m q) :
    IsProperSymbol (blockRep ρ (charTwist χ π)) (blockRep (charTwist χ ρ) π)
      (lineSymbol χ m) (lineNorm χ q) where
  continuous_symbol := by
    have hz := (WeightLine.toComplex χ).continuous.comp (continuous_fst (Y := X))
    have hm' := hm.continuous_symbol.comp (continuous_snd (X := WeightLine χ))
    exact (hz.smul continuous_const).matrix_fromBlocks hm'.matrix_conjTranspose.neg hm'
      ((Complex.continuous_conj.comp hz).smul continuous_const)
  continuous_norm := (((WeightLine.toComplex χ).continuous.comp continuous_fst).norm.pow 2).add
    (hm.continuous_norm.comp continuous_snd)
  nonneg p := add_nonneg (sq_nonneg _) (hm.nonneg _)
  tendsto := by
    rw [coclosedCompact_eq_cocompact, ← Filter.coprod_cocompact, Filter.coprod, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (fun p => le_add_of_nonneg_right (hm.nonneg p.2)) ?_
      exact ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop.comp
        (WeightLine.toComplex χ).toCocompactMap.cocompact_tendsto')).comp tendsto_comap
    · refine tendsto_atTop_mono (fun p => le_add_of_nonneg_left (sq_nonneg _)) ?_
      exact (coclosedCompact_eq_cocompact (X := X) ▸ hm.tendsto).comp tendsto_comap
  conjTranspose_mul p := by
    simp only [KTheory.lineSymbol, lineNorm, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_smul, conjTranspose_one, conjTranspose_neg, conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, hm.conjTranspose_mul, hm.mul_conjTranspose, neg_neg, Complex.star_def,
      Complex.conj_conj, smul_smul]
    simp [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, ← Complex.mul_conj', mul_comm,
      add_smul, add_comm]
  mul_conjTranspose p := by
    simp only [KTheory.lineSymbol, lineNorm, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_smul, conjTranspose_one, conjTranspose_neg, conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
      Matrix.mul_neg, hm.conjTranspose_mul, hm.mul_conjTranspose, neg_neg, Complex.star_def,
      Complex.conj_conj, smul_smul]
    simp [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, ← Complex.mul_conj', mul_comm,
      add_smul, add_comm]
  equivariant g p := by
    have hc : ∀ w : ℂ, (χ g : ℂ) * (conj (χ g : ℂ) * w) = w := fun w => by
      rw [← mul_assoc, Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul]
    simp only [KTheory.lineSymbol, blockRep_apply, charTwist_apply, fromBlocks_multiply,
      Prod.smul_fst, Prod.smul_snd, WeightLine.toComplex_smul]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm.equivariant,
      hm.equivariant_conjTranspose, mul_comm, hc]
  invariant g p := by
    simp [lineNorm, hm.invariant, WeightLine.toComplex_smul, Circle.norm_coe]

end KTheory

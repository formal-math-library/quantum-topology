/-
Semisimplicity of the category of finite-dimensional comodules of `O_q(SL_n)`, and generation
by the vector comodule.
-/
import Canon.Lemmas.KazhdanWenzl.WordEndomorphisms
import Canon.Lemmas.QuantumMatrix.OqSLCoeff

/-!
# The comodules of `O_q(SL_n)` are semisimple

Let `k` be a field and `q` a unit of `k` such that `q ^ 2` is admissible. The word comodules
`W_m`, on the words of length `m` in `n` letters, are the tensor powers of the vector
comodule.

* `QuantumGroup.OqSL.coeffSpan_wordComodule`: the matrix coefficients of `W_m` span the span
  of the word monomials of length `m`.
* `QuantumGroup.OqSL.iSup_coeffSpan_wordComodule`: the matrix coefficients of all the word
  comodules span `O_q(SL_n)`.
* `QuantumGroup.OqSL.isSemisimple_fdComod`: every finite-dimensional comodule is a semisimple
  object.
* `QuantumGroup.OqSL.exists_retract_wordComodule`,
  `QuantumGroup.OqSL.exists_retract_lpow_vectorComodule`: every simple comodule is a retract of
  a word comodule, that is, of a tensor power of the vector comodule.
-/

universe u

open CategoryTheory

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- The matrix coefficients of the comodule on the words of length `m` span the span of the
word monomials of length `m`. -/
theorem coeffSpan_wordComodule (m : ℕ) :
    FDComod.coeffSpan (wordComodule q n m) = wordSpan k q n m := by
  rw [wordSpan_eq_span_mono]
  refine FDComod.coeffSpan_eq_span_of_basis (wordComodule q n m) Finsupp.basisSingleOne
    (fun I J => mono q n I J) fun J => ?_
  simp only [Finsupp.coe_basisSingleOne]
  exact wordCoact_single q n m J

/-- The matrix coefficients of the word comodules of all lengths span `O_q(SL_n)`. -/
theorem iSup_coeffSpan_wordComodule :
    ⨆ m, FDComod.coeffSpan (wordComodule q n m) = ⊤ := by
  simp only [coeffSpan_wordComodule]
  exact iSup_wordSpan

/-- **The category of finite-dimensional comodules of `O_q(SL_n)` is semisimple**, when `q ^ 2`
is admissible: every finite-dimensional comodule is a direct sum of simple comodules. -/
theorem isSemisimple_fdComod (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) :
    TensorCat.IsSemisimple (FDComod k (OqSL k q n).1) :=
  FDComod.isSemisimple_of_iSup_coeffSpan_eq_top (wordComodule q n)
    (isActSemisimple_wordComodule q n ht) (iSup_coeffSpan_wordComodule q n)

/-- Every simple comodule of `O_q(SL_n)` is a retract of the comodule on the words of some
length, when `q ^ 2` is admissible. -/
theorem exists_retract_wordComodule (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2))
    (N : FDComod k (OqSL k q n).1) [Simple N] :
    ∃ (m : ℕ) (i : N ⟶ wordComodule q n m) (r : wordComodule q n m ⟶ N), i ≫ r = 𝟙 N :=
  FDComod.exists_retract_of_iSup_coeffSpan_eq_top (wordComodule q n)
    (isActSemisimple_wordComodule q n ht) (iSup_coeffSpan_wordComodule q n) N

/-- **The vector comodule generates.** Every simple comodule of `O_q(SL_n)` is a retract of a
left-normed tensor power of the vector comodule, when `q ^ 2` is admissible. -/
theorem exists_retract_lpow_vectorComodule (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2))
    (S : FDComod k (OqSL k q n).1) (hS : Simple S) :
    ∃ m, Nonempty (Retract S (KazhdanWenzl.lpow (vectorComodule q n) m)) := by
  obtain ⟨m, i, r, hir⟩ := exists_retract_wordComodule q n ht S
  refine ⟨m, ⟨⟨i ≫ (wordLpowIso q n m).hom, (wordLpowIso q n m).inv ≫ r, ?_⟩⟩⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc, hir]

end OqSL

end QuantumGroup

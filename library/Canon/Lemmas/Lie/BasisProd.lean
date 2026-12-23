import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lie.StandardRMatrix
import Mathlib.Algebra.Lie.Prod
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Chevalley generators of a product of Lie algebras

The Chevalley generators of two semisimple Lie algebras are together Chevalley generators of their
product, whose Cartan matrix has the two Cartan matrices as its blocks.

## Main results

* `LieAlgebra.Basis.prod`: the generators and the Cartan matrix of the product.
* `LieAlgebra.Basis.isChevalleyGenerators`,
  `LieAlgebra.Basis.lie_lie_e`: they are Chevalley generators with this matrix.
-/

open LieAlgebra LieSubalgebra

namespace LieAlgebra.Basis

variable {K ι₁ ι₂ L₁ L₂ : Type*} [Field K] [Fintype ι₁] [Fintype ι₂] [LieRing L₁] [LieAlgebra K L₁]
  [LieRing L₂] [LieAlgebra K L₂] {H₁ : LieSubalgebra K L₁} {H₂ : LieSubalgebra K L₂}

/-- The subalgebra of the product that the coroots of both factors span. -/
def prodCartan (b₁ : LieAlgebra.Basis ι₁ H₁) (b₂ : LieAlgebra.Basis ι₂ H₂) :
    LieSubalgebra K (L₁ × L₂) :=
  lieSpan K (L₁ × L₂) (Set.range (Sum.elim (fun i => (b₁.h i, 0)) fun i => (0, b₂.h i)))

/-- The generators of both factors are generators of the product. -/
def prod (b₁ : LieAlgebra.Basis ι₁ H₁) (b₂ : LieAlgebra.Basis ι₂ H₂) :
    LieAlgebra.Basis (ι₁ ⊕ ι₂) (prodCartan b₁ b₂) where
  A := Matrix.fromBlocks b₁.A 0 0 b₂.A
  h := Sum.elim (fun i => (b₁.h i, 0)) fun i => (0, b₂.h i)
  e := Sum.elim (fun i => (b₁.e i, 0)) fun i => (0, b₂.e i)
  f := Sum.elim (fun i => (b₁.f i, 0)) fun i => (0, b₂.f i)
  cartan_eq_lieSpan := rfl
  span_ef := by
    set S := lieSpan K (L₁ × L₂) (Set.range (Sum.elim (fun i => (b₁.e i, (0 : L₂)))
      fun i => ((0 : L₁), b₂.e i)) ∪ Set.range (Sum.elim (fun i => (b₁.f i, (0 : L₂)))
      fun i => ((0 : L₁), b₂.f i)))
    have h1 : (⊤ : LieSubalgebra K L₁) ≤ S.comap (LieHom.inl K L₁ L₂) := by
      rw [← b₁.span_ef, lieSpan_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact subset_lieSpan (.inl ⟨.inl i, rfl⟩)
      · exact subset_lieSpan (.inr ⟨.inl i, rfl⟩)
    have h2 : (⊤ : LieSubalgebra K L₂) ≤ S.comap (LieHom.inr K L₁ L₂) := by
      rw [← b₂.span_ef, lieSpan_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact subset_lieSpan (.inl ⟨.inr i, rfl⟩)
      · exact subset_lieSpan (.inr ⟨.inr i, rfl⟩)
    refine eq_top_iff.2 fun x _ => ?_
    have h3 : (x.1, (0 : L₂)) ∈ S := h1 (x := x.1) trivial
    have h4 : ((0 : L₁), x.2) ∈ S := h2 (x := x.2) trivial
    simpa using add_mem h3 h4
  linInd := linearIndependent_inl_union_inr' b₁.linInd b₂.linInd
  nondegen := by
    classical
    rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (Matrix.nondegenerate_iff_det_ne_zero.1 b₁.nondegen)
      (Matrix.nondegenerate_iff_det_ne_zero.1 b₂.nondegen)
  sl2 := by
    rintro (i | i)
    · have h := b₁.sl2 i
      exact ⟨fun h0 => h.h_ne_zero (congrArg Prod.fst h0), by simp [h.lie_e_f],
        by simp [h.lie_h_e_nsmul], by simp [h.lie_h_f_nsmul]⟩
    · have h := b₂.sl2 i
      exact ⟨fun h0 => h.h_ne_zero (congrArg Prod.snd h0), by simp [h.lie_e_f],
        by simp [h.lie_h_e_nsmul], by simp [h.lie_h_f_nsmul]⟩
  lie_h_h := by
    rintro (i | i) (j | j) <;> simp [b₁.lie_h_h, b₂.lie_h_h]
  lie_h_e := by
    rintro (i | i) (j | j) <;> simp [b₁.lie_h_e, b₂.lie_h_e]
  lie_h_f := by
    rintro (i | i) (j | j) <;> simp [b₁.lie_h_f, b₂.lie_h_f]
  lie_e_f_ne := by
    rintro (i | i) (j | j) hij
    · simp [b₁.lie_e_f_ne i j fun h => hij (congrArg Sum.inl h)]
    · simp
    · simp
    · simp [b₂.lie_e_f_ne i j fun h => hij (congrArg Sum.inr h)]

section Chevalley

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}

/-- The generators of a `LieAlgebra.Basis` are Chevalley generators. -/
theorem isChevalleyGenerators [CharZero K] [FiniteDimensional K L]
    (b : LieAlgebra.Basis ι H) :
    H.IsChevalleyGenerators b.baseSupp b.e b.f := by
  refine ⟨b.isRootBase, fun i => ⟨?_, ?_, fun x => ⟨(b.baseSupp_apply_smul_e i x).symm, ?_⟩⟩,
    b.lie_e_f_ne, eq_top_iff.2 ?_⟩
  · rw [(b.sl2 i).lie_e_f]
    exact (b.h' i).2
  · rw [(b.sl2 i).lie_e_f]
    exact b.sl2 i
  · rw [b.baseSupp_apply_smul_f, neg_neg]
    rfl
  · rw [← b.span_ef]
    exact lieSpan_mono (Set.union_subset_union_left _ Set.subset_union_right)

/-- The coroots act on the generators by the Cartan matrix. -/
theorem lie_lie_e (b : LieAlgebra.Basis ι H) (i j : ι) :
    ⁅⁅b.e i, b.f i⁆, b.e j⁆ = (b.A.transpose i j : K) • b.e j := by
  rw [(b.sl2 i).lie_e_f, b.lie_h_e, Matrix.transpose_apply, Int.cast_smul_eq_zsmul]

end Chevalley

end LieAlgebra.Basis

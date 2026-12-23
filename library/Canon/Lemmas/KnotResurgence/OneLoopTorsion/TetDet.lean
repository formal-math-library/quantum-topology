/-
The determinant of the frames in the tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.ProductRatio
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Canon.Lemmas.LinearAlgebra.SquareDet
import Canon.KnotResurgence.OneLoopInvariant

/-!
# Weights on the truncation triangles

The weights on the four triangles of a tetrahedron map onto the vectors of the tetrahedron and
the kernel is spanned by the relation.  So preimages of the standard vectors and rows times the
relations form a matrix whose determinant is that of the rows, up to the frames.

## Main definitions

* `TuraevViro.GluedTetrahedra.Decoration.scaledMatrix`: the scaled gluing matrix.

## Main results

* `TuraevViro.GluedTetrahedra.Decoration.sqDet_tetWeights`: this determinant.
-/

noncomputable section

open Finset Equiv Matrix Hyperbolic Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)
  {ι : Type*}

/-- The gluing matrix with each column scaled by the products of areas of its tetrahedron. -/
def scaledMatrix (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) :
    Matrix T.Tet T.Tet ℂ :=
  Matrix.of fun i t => D.scaledRow (fun t j => (T.gluingMatrix e r L j i t : ℂ)) t

open Classical in
/-- **Preimages of the standard vectors with rows times the relations.** -/
theorem sqDet_tetWeights (y : T.Tet × Fin 3 → T.Tet × Fin 4 → ℂ)
    (hy : ∀ p t i, D.tetVec (y p) t i = if (t, i) = p then 1 else 0)
    (N : Matrix T.Tet T.Tet ℂ) :
    (Matrix.of fun x c => Sum.elim (fun p => y p x)
        (fun i => D.relCoeff x.1 x.2 * N i x.1) c).sqDet * (∏ t, D.sideDet t 0) ^ 2 =
      ((∏ t, D.relCoeff t 0) * N.det) ^ 2 := by
  set Y : Matrix (T.Tet × Fin 4) (T.Tet × Fin 3 ⊕ T.Tet) ℂ :=
    Matrix.of fun x c => Sum.elim (fun p => y p x) (fun i => D.relCoeff x.1 x.2 * N i x.1) c
  let Q : Matrix (T.Tet × Fin 3 ⊕ T.Tet) (T.Tet × Fin 4) ℂ := Matrix.of fun c x =>
    Sum.elim (fun p => if x.1 = p.1 then sqVec (D.v p.1 x.2) p.2 else 0)
      (fun t => if x = (t, 0) then 1 else 0) c
  have hq : ∀ p (z : T.Tet × Fin 4 → ℂ), ∑ x, Q (.inl p) x * z x = D.tetVec z p.1 p.2 := by
    intro p z
    simp only [Q, Matrix.of_apply, Sum.elim_inl, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [sum_comm]
    simp [tetVec, sum_ite_eq', Finset.sum_apply, mul_comm]
  let Z : Matrix T.Tet (T.Tet × Fin 3) ℂ := Matrix.of fun t p => y p (t, 0)
  have hQY : Q * Y = fromBlocks 1 0 Z (diagonal (fun t => D.relCoeff t 0) * Nᵀ) := by
    ext (p | t) (p' | i)
    · rw [Matrix.mul_apply, hq p (fun x => Y x (.inl p')), fromBlocks_apply₁₁, Matrix.one_apply]
      exact hy p' p.1 p.2
    · rw [Matrix.mul_apply, hq p (fun x => Y x (.inr i)), fromBlocks_apply₁₂, Matrix.zero_apply]
      have h := congrFun (D.sum_relCoeff_smul p.1) p.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      simp only [tetVec, Y, Matrix.of_apply, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_zero (N i p.1), ← h, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    · simp [Matrix.mul_apply, Q, Y, Z]
    · simp [Matrix.mul_apply, Q, Y, diagonal_apply]
  let g : T.Tet × Fin 3 ⊕ T.Tet → T.Tet × Fin 4 :=
    Sum.elim (fun p => (p.1, p.2.succ)) fun t => (t, 0)
  have hg : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, ?_⟩
    · rintro (⟨t, i⟩ | t) (⟨t', i'⟩ | t') h <;>
        simp [g, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] at h ⊢ <;> exact h
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
  have hcard : Fintype.card (T.Tet × Fin 3 ⊕ T.Tet) = Fintype.card (T.Tet × Fin 4) :=
    Fintype.card_of_bijective hg
  have hQ : Q.sqDet = (∏ t, D.sideDet t 0) ^ 2 := by
    rw [← sqDet_submatrix Q (Equiv.refl _) (Equiv.ofBijective g hg), sqDet_eq_sq]
    let B : T.Tet → Matrix (Fin 3) (Fin 3) ℂ := fun t =>
      (Matrix.of fun i => sqVec (D.v t ((0 : Fin 4).succAbove i)))ᵀ
    let U : Matrix (T.Tet × Fin 3) T.Tet ℂ := Matrix.of fun p t =>
      if t = p.1 then sqVec (D.v p.1 0) p.2 else 0
    have e : Q.submatrix (Equiv.refl _) (Equiv.ofBijective g hg) = fromBlocks
        ((blockDiagonal B).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) U 0 1 := by
      ext (⟨t, i⟩ | t) (⟨t', j⟩ | t') <;>
        simp [Q, g, B, U, blockDiagonal_apply, Matrix.one_apply, Fin.succ_ne_zero,
          eq_comm (a := t)]
    rw [e, det_fromBlocks_zero₂₁, det_one, mul_one, det_submatrix_equiv_self, det_blockDiagonal]
    simp only [B, det_transpose]
    rfl
  rw [mul_comm, ← hQ, ← sqDet_mul Q Y hcard (by rw [hcard]), hQY, sqDet_eq_sq,
    det_fromBlocks_zero₁₂, det_one, one_mul, det_mul, det_diagonal, det_transpose]

end TuraevViro.GluedTetrahedra.Decoration

end

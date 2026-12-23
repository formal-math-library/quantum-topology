import Canon.Lemmas.Hecke.Bead.Coeff
import Canon.Lemmas.Hecke.Bead.Path
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The unitary path representation of the Hecke algebra at a root of unity

For `q = exp (2 π i / l)` with `l ≥ 3` the Hecke algebra on `n` strands acts on the functions on
the bead paths of length `n`: a generator exchanges the moves at two neighbouring steps with the
coefficients of `Canon.Lemmas.Hecke.Bead.Coeff`. The relations hold since the span of the paths
is stable under the exchange operators on all words of residues, and the matrices of the
generators are unitary.

## Main results

* `HeckeAlgebraB.Bead.rep`: the representation by matrices.
* `HeckeAlgebraB.Bead.star_genMat_mul`: the generators act by unitary matrices.
* `HeckeAlgebraB.Bead.rep_apply_eq_zero`: an element moves no path to one with another end.
-/

open scoped ComplexConjugate Matrix

namespace HeckeAlgebraB

namespace Bead

open TensorRep

variable {l k n : ℕ} [NeZero l]

/-- The matrix of a crossing on paths. -/
noncomputable def genMat (i : Fin (n - 1)) : Matrix (Path l k n) (Path l k n) ℂ := fun g f =>
  (if g = f then diag (f.1 (posL i)) (f.1 (posR i)) else 0) +
    if g.1 = f.1 ∘ Equiv.swap (posL i) (posR i) then off (f.1 (posL i)) (f.1 (posR i)) else 0

omit [NeZero l] in
/-- The two residues at neighbouring steps of a path are distinct. -/
theorem ne_posL_posR (f : Path l k n) (i : Fin (n - 1)) : f.1 (posL i) ≠ f.1 (posR i) :=
  f.2.ne_succ rfl

/-- The vector on words of a column of a matrix on paths. -/
noncomputable def column (M : Matrix (Path l k n) (Path l k n) ℂ) (f : Path l k n) :
    (Fin n → ZMod l) →₀ ℂ :=
  ∑ g, M g f • bas g.1

/-- A matrix is determined by the vectors of its columns. -/
theorem column_injective {M N : Matrix (Path l k n) (Path l k n) ℂ}
    (h : ∀ f, column M f = column N f) : M = N := by
  classical
  ext g f
  have h' := congrArg (fun v : (Fin n → ZMod l) →₀ ℂ => v g.1) (h f)
  simpa [column, bas, Finsupp.finsetSum_apply, Finsupp.single_apply, Subtype.coe_injective.eq_iff]
    using h'

/-- The columns of a product. -/
theorem column_mul {M N : Matrix (Path l k n) (Path l k n) ℂ}
    (L : ((Fin n → ZMod l) →₀ ℂ) →ₗ[ℂ] ((Fin n → ZMod l) →₀ ℂ))
    (hL : ∀ f, column M f = L (bas f.1)) (f : Path l k n) :
    column (M * N) f = L (column N f) := by
  simp only [column, Matrix.mul_apply, map_sum, map_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← hL h, column, Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]

/-- The columns of the matrix of a crossing are given by the crossing on words: the span of the
paths is stable under it. -/
theorem column_genMat (hl : 3 ≤ l) (i : Fin (n - 1)) (f : Path l k n) :
    column (genMat i) f = op (posL i) (posR i) (bas f.1) := by
  classical
  simp only [column, genMat, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, op, Seminormal.xop_bas]
  congr 1
  by_cases h : f.1 (posR i) = f.1 (posL i) + 1 ∨ f.1 (posL i) = f.1 (posR i) + 1
  · simp [off_eq_zero_of_adjacent (by omega) h]
  · push Not at h
    rw [Finset.sum_eq_single (⟨_, (f.2.swap rfl h.1 h.2).1⟩ : Path l k n)]
    · simp
    · intro g _ hg
      rw [if_neg fun e => hg (Subtype.ext e)]
    · simp

/-- The columns of the identity. -/
theorem column_one (f : Path l k n) : column (1 : Matrix _ _ ℂ) f = bas f.1 := by
  classical
  simp [column, Matrix.one_apply, ite_smul]

/-- The quadratic relation. -/
theorem genMat_mul_self (hl : 3 ≤ l) (i : Fin (n - 1)) :
    (genMat i : Matrix (Path l k n) _ ℂ) * genMat i =
      (root l - 1) • genMat i + algebraMap ℂ _ (root l) := by
  refine column_injective fun f => ?_
  rw [column_mul _ (column_genMat hl i), column_genMat hl i, op_quadratic _ _ _ (ne_posL_posR f i),
    Algebra.algebraMap_eq_smul_one, ← column_genMat hl i f, ← column_one f]
  simp [column, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

/-- The braid relation. -/
theorem genMat_braid (hl : 3 ≤ l) (i j : Fin (n - 1)) (h : j.val = Nat.succ i.val) :
    (genMat i : Matrix (Path l k n) _ ℂ) * genMat j * genMat i =
      genMat j * genMat i * genMat j := by
  have h4 : posL j = posR i := Fin.ext (by simpa [posL, posR] using h)
  refine column_injective fun f => ?_
  rw [mul_assoc, mul_assoc, column_mul _ (column_genMat hl i), column_mul _ (column_genMat hl j),
    column_genMat hl i, column_mul _ (column_genMat hl j), column_mul _ (column_genMat hl i),
    column_genMat hl j, h4]
  refine op_braid (Fin.ne_of_val_ne (by simp [posL, posR]))
    (Fin.ne_of_val_ne (by simp [posL, posR]; omega))
    (Fin.ne_of_val_ne (by simp [posR]; omega)) f.1 (ne_posL_posR f i) ?_ ?_
  · rw [← h4]
    exact ne_posL_posR f j
  · exact f.2.ne_succ_succ hl (j := posR i) rfl (by simp [posR]; omega)

/-- Crossings at distance at least two commute. -/
theorem genMat_comm (hl : 3 ≤ l) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (genMat i : Matrix (Path l k n) _ ℂ) * genMat j = genMat j * genMat i := by
  refine column_injective fun f => ?_
  rw [column_mul _ (column_genMat hl i), column_mul _ (column_genMat hl j), column_genMat hl j,
    column_genMat hl i]
  have h1 : posL j ≠ posL i := Fin.ne_of_val_ne (by simp only [posL]; omega)
  have h2 : posL j ≠ posR i := Fin.ne_of_val_ne (by simp only [posL, posR]; omega)
  have h3 : posR j ≠ posL i := Fin.ne_of_val_ne (by simp only [posL, posR]; omega)
  have h4 : posR j ≠ posR i := Fin.ne_of_val_ne (by simp only [posR]; omega)
  exact LinearMap.congr_fun
    (Seminormal.xop_comm (R := ℂ) (diag (l := l)) (off (l := l)) h1 h2 h3 h4) (bas f.1)

/-- The path representation of the Hecke algebra at `q = exp (2 π i / l)`. -/
noncomputable def rep (hl : 3 ≤ l) (k n : ℕ) :
    HeckeAlgebraB ℂ (root l - 1) (root l) n →ₐ[ℂ] Matrix (Path l k n) (Path l k n) ℂ :=
  lift _ _ genMat (genMat_mul_self hl) (genMat_braid hl) (genMat_comm hl)

/-- The representation on a generator. -/
@[simp] theorem rep_T (hl : 3 ≤ l) (i : Fin (n - 1)) :
    rep hl k n (T _ _ i) = genMat i :=
  lift_T _ _ _ _ _ _ i

/-- The adjoint of a crossing is `q⁻¹ (g - (q - 1))`, its inverse. -/
theorem star_genMat (i : Fin (n - 1)) :
    (genMat i : Matrix (Path l k n) _ ℂ)ᴴ =
      (root l)⁻¹ • (genMat i - (root l - 1) • (1 : Matrix (Path l k n) _ ℂ)) := by
  classical
  ext g f
  have hsw : g.1 = f.1 ∘ Equiv.swap (posL i) (posR i) ↔
      f.1 = g.1 ∘ Equiv.swap (posL i) (posR i) := by
    constructor <;> intro e <;> rw [e, Function.comp_assoc] <;> ext x <;> simp
  have hne : g = f → ¬g.1 = f.1 ∘ Equiv.swap (posL i) (posR i) := fun e e' => by
    subst e
    have h2 := congrFun e' (posL i)
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h2
    exact ne_posL_posR g i h2
  simp only [Matrix.conjTranspose_apply, genMat, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, star_add, apply_ite star, star_zero]
  by_cases h : g = f
  · subst h
    have h' := hne rfl
    simp only [if_true, if_neg h', add_zero, mul_one]
    rw [Complex.star_def, conj_diag (ne_posL_posR g i), div_eq_inv_mul]
  · rw [if_neg (Ne.symm h), if_neg h, if_neg h, mul_zero, sub_zero, zero_add, zero_add]
    by_cases e : g.1 = f.1 ∘ Equiv.swap (posL i) (posR i)
    · rw [if_pos e, if_pos (hsw.1 e), Complex.star_def, e]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← off_comm (ne_posL_posR f i), conj_off, div_eq_inv_mul]
    · rw [if_neg e, if_neg fun e' => e (hsw.2 e'), mul_zero]

/-- The adjoint of a crossing is its inverse. -/
theorem star_genMat_mul (hl : 3 ≤ l) (i : Fin (n - 1)) :
    (genMat i : Matrix (Path l k n) _ ℂ)ᴴ * genMat i = 1 := by
  rw [star_genMat, smul_mul_assoc, sub_mul, genMat_mul_self hl, smul_mul_assoc, one_mul,
    add_sub_cancel_left, Algebra.algebraMap_eq_smul_one, smul_smul,
    inv_mul_cancel₀ root_ne_zero, one_smul]

/-- A crossing joins only paths with the same end. -/
theorem genMat_apply_eq_zero (hl : 3 ≤ l) (i : Fin (n - 1)) {g f : Path l k n}
    (h : g.finish ≠ f.finish) : genMat i g f = 0 := by
  have hgf : g ≠ f := fun e => h (e ▸ rfl)
  rw [genMat, if_neg hgf, zero_add]
  split
  · rename_i e
    by_contra h0
    have hadj : ¬(f.1 (posR i) = f.1 (posL i) + 1 ∨ f.1 (posL i) = f.1 (posR i) + 1) :=
      fun ha => h0 (off_eq_zero_of_adjacent (by omega) ha)
    push Not at hadj
    refine h ?_
    show beads k g.1 n = beads k f.1 n
    rw [e]
    exact (f.2.swap rfl hadj.1 hadj.2).2 n le_rfl (by simp [posR]; omega)
  · rfl

/-- The image of the algebra joins only paths with the same end. -/
theorem rep_apply_eq_zero (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    ∀ {g f : Path l k n}, g.finish ≠ f.finish → rep hl k n x g f = 0 := by
  induction x using Induced.induction_left with
  | h1 =>
    intro g f h
    rw [map_one, Matrix.one_apply_ne fun e => h (by rw [e])]
  | hadd x y hx hy => intro g f h; rw [map_add, Matrix.add_apply, hx h, hy h, add_zero]
  | hsmul c x hx => intro g f h; rw [map_smul, Matrix.smul_apply, hx h, smul_zero]
  | hmul i x hx =>
    intro g f h
    rw [map_mul, rep_T, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases ne_or_eq g.finish m.finish with h' | h'
    · rw [genMat_apply_eq_zero hl i h', zero_mul]
    · rw [hx (h' ▸ h), mul_zero]

end Bead

end HeckeAlgebraB

import Canon.Lemmas.KTheory.GradedPoint
import Mathlib.Data.Matrix.Composition

/-!
# Copies of a band

The sum of finitely many copies of a band. A matrix of odd fields of the band is an odd field of the
sum, and the class of a diagonal sign field is the sum of the classes of its entries.

## Main definitions

* `RefinedNotions.BandCopies.copies`: the sum of copies of a band.

## Main results

* `RefinedNotions.BandCopies.isOddField_comp`: matrices of odd fields.
* `RefinedNotions.BandCopies.mk_diagonal`: the class of a diagonal sign field.
-/

noncomputable section

open Matrix KTheory
open KTheory renaming ModuleClasses → GradedClasses,
  ModuleClasses.mk_of_hasOddInvolution → GradedClasses.mk_of_hasOddAutomorphism
open Supplements renaming
  hasOddInvolution_of_gradation → Supplements.hasOddAutomorphism_of_gradation

namespace RefinedNotions.BandCopies

open FreeFermion (cj sgn)

section Comp

variable {n κ : Type}

/-- Matrices of matrices multiply like matrices. -/
theorem comp_mul [Fintype n] [Fintype κ] (X Y : Matrix κ κ (Matrix n n ℂ)) :
    comp κ κ n n ℂ X * comp κ κ n n ℂ Y = comp κ κ n n ℂ (X * Y) :=
  (map_mul (compRingEquiv κ n ℂ) X Y).symm

/-- Conjugation of a matrix of matrices. -/
theorem cj_comp (b : Bool) (X : Matrix κ κ (Matrix n n ℂ)) :
    cj b (comp κ κ n n ℂ X) = comp κ κ n n ℂ (X.map (cj b)) := by
  cases b <;> rfl

/-- The adjoint of a matrix of matrices. -/
theorem conjTranspose_comp (X : Matrix κ κ (Matrix n n ℂ)) :
    (comp κ κ n n ℂ X)ᴴ = comp κ κ n n ℂ Xᴴ :=
  rfl

/-- Scalars times a matrix of matrices. -/
theorem smul_comp (r : ℂ) (X : Matrix κ κ (Matrix n n ℂ)) :
    r • comp κ κ n n ℂ X = comp κ κ n n ℂ (r • X) :=
  rfl

/-- A matrix of matrices depends continuously on its entries. -/
theorem continuous_comp : Continuous (comp κ κ n n ℂ) :=
  continuous_matrix fun p q => (continuous_id.matrix_elem p.1 q.1).matrix_elem p.2 q.2

end Comp

variable {τ : EquivariantTwist} {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]

variable (κ) in
/-- The sum of copies of a band. -/
def copies (B : BandFrame τ n) : BandFrame τ (κ × n) where
  P := ⟨fun x => comp κ κ n n ℂ (diagonal fun _ => B.P x),
    continuous_comp.comp (continuous_pi fun _ => B.P.continuous).matrix_diagonal⟩
  U e := ⟨fun x => comp κ κ n n ℂ (diagonal fun _ => B.U e x),
    continuous_comp.comp (continuous_pi fun _ => (B.U e).continuous).matrix_diagonal⟩
  herm x := (conjTranspose_comp _).trans (by
    rw [diagonal_conjTranspose]
    exact congrArg (fun A => comp κ κ n n ℂ (diagonal fun _ => A)) (B.herm x))
  idem x := by
    simp only [ContinuousMap.coe_mk, comp_mul, diagonal_mul_diagonal, B.idem]
  proj_mul e x := by
    simp only [ContinuousMap.coe_mk, comp_mul, diagonal_mul_diagonal, B.proj_mul]
  mul_proj e x := by
    simp only [ContinuousMap.coe_mk, cj_comp, diagonal_map (FreeFermion.cj_zero _), comp_mul,
      diagonal_mul_diagonal, B.mul_proj]
  isometry e x := by
    simp only [ContinuousMap.coe_mk, cj_comp, diagonal_map (FreeFermion.cj_zero _),
      conjTranspose_comp, diagonal_conjTranspose, comp_mul, diagonal_mul_diagonal]
    exact congrArg (fun A => comp κ κ n n ℂ (diagonal fun _ => A)) (B.isometry e x)
  mul e e' x := by
    simp only [ContinuousMap.coe_mk, cj_comp, diagonal_map (FreeFermion.cj_zero _), comp_mul,
      diagonal_mul_diagonal, B.mul]
  inl z x := by
    simp only [ContinuousMap.coe_mk, smul_comp, B.inl, ← diagonal_smul]
    rfl
  lift k x := by
    simp only [ContinuousMap.coe_mk, smul_comp, B.lift, ← diagonal_smul]
    rfl

variable {B : BandFrame τ n}

/-- A matrix of odd fields is an odd field. -/
theorem isOddField_comp {X : τ.space → Matrix κ κ (Matrix n n ℂ)}
    (h : ∀ i j, B.IsOddField fun x => X x i j) :
    (copies κ B).IsOddField fun x => comp κ κ n n ℂ (X x) where
  continuous := continuous_comp.comp (continuous_matrix fun i j => (h i j).continuous)
  proj_mul x := by
    refine (comp_mul _ _).trans (congrArg _ (Matrix.ext fun i j => ?_))
    rw [diagonal_mul, (h i j).proj_mul]
  mul_proj x := by
    refine (comp_mul _ _).trans (congrArg _ (Matrix.ext fun i j => ?_))
    rw [mul_diagonal, (h i j).mul_proj]
  equiv e x := by
    show comp κ κ n n ℂ (diagonal fun _ => B.U e x) * cj (τ.antiFlag e) (comp κ κ n n ℂ (X x)) =
      sgn (τ.parity e) • (comp κ κ n n ℂ (X (τ.liftAct e x)) *
        comp κ κ n n ℂ (diagonal fun _ => B.U e x))
    rw [cj_comp, comp_mul, comp_mul, smul_comp]
    refine congrArg _ (Matrix.ext fun i j => ?_)
    rw [diagonal_mul, Matrix.smul_apply, mul_diagonal, map_apply, (h i j).equiv]

/-- The zero field is odd. -/
theorem isOddField_zero : B.IsOddField fun _ => 0 where
  continuous := continuous_const
  proj_mul _ := Matrix.mul_zero _
  mul_proj _ := Matrix.zero_mul _
  equiv e x := by rw [FreeFermion.cj_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- A block diagonal sign field. -/
theorem isSign_diagonal {A : κ → τ.space → Matrix n n ℂ} (hA : ∀ j, B.IsSign (A j)) :
    (copies κ B).IsSign fun x => comp κ κ n n ℂ (diagonal fun j => A j x) where
  odd := isOddField_comp fun i j => by
    rcases eq_or_ne i j with rfl | h
    · simpa only [diagonal_apply_eq] using (hA i).odd
    · simpa only [diagonal_apply_ne _ h] using isOddField_zero
  herm x := (conjTranspose_comp _).trans (by
    rw [diagonal_conjTranspose]
    exact congrArg (fun A => comp κ κ n n ℂ (diagonal A)) (funext fun j => (hA j).herm x))
  sq x := by
    rw [comp_mul, diagonal_mul_diagonal]
    exact congrArg (fun A => comp κ κ n n ℂ (diagonal A)) (funext fun j => (hA j).sq x)

/-- Equal bands with equal fields have one class. -/
theorem mk_graded_congr {m : Type} [Fintype m] [DecidableEq m] {B C : BandFrame τ m}
    {A A' : τ.space → Matrix m m ℂ} (hA : B.IsSign A) (hA' : C.IsSign A') (hP : B.P = C.P)
    (hU : B.U = C.U) (h : A = A') :
    ModuleClasses.mk (B.graded hA.odd hA.sq) = .mk (C.graded hA'.odd hA'.sq) := by
  obtain ⟨P, U⟩ := B
  obtain ⟨P', U'⟩ := C
  obtain rfl : P = P' := hP
  obtain rfl : U = U' := hU
  obtain rfl := h
  rfl

/-- A sign field with renamed basis. -/
theorem isSign_reindex {m : Type} [Fintype m] [DecidableEq m] {A : τ.space → Matrix n n ℂ}
    (hA : B.IsSign A) (e : n ≃ m) :
    (B.reindex e).IsSign fun x => (A x).submatrix e.symm e.symm where
  odd := hA.odd.reindex e
  herm x := (hA.herm x).submatrix _
  sq x := by
    rw [submatrix_mul_equiv, hA.sq]
    rfl

/-- The class does not depend on the names of the basis. -/
theorem mk_reindex {m : Type} [Fintype m] [DecidableEq m] {A : τ.space → Matrix n n ℂ}
    (hA : B.IsSign A) (e : n ≃ m) : ModuleClasses.mk (B.graded hA.odd hA.sq) =
      .mk ((B.reindex e).graded (isSign_reindex hA e).odd (isSign_reindex hA e).sq) := by
  obtain ⟨f, hf, hfv⟩ := B.exists_reindex_iso e
  refine ModuleClasses.mk_iso ⟨f, hf, fun x v => Subtype.ext ?_⟩
  show (f x _).1 = (A x).submatrix e.symm e.symm *ᵥ (f x v).1
  rw [hfv, hfv, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self]
  rfl

/-- The numbering of one copy and `k` further ones. -/
def firstCopy (k : ℕ) (n : Type) : Fin (k + 1) × n ≃ n ⊕ Fin k × n :=
  ((finSuccEquiv k).prodCongr (.refl n)).trans optionProdEquiv

/-- The first block of a block diagonal matrix. -/
theorem submatrix_firstCopy {k : ℕ} {n : Type} (A : Fin (k + 1) → Matrix n n ℂ) :
    (comp _ _ n n ℂ (diagonal A)).submatrix (firstCopy k n).symm (firstCopy k n).symm =
      fromBlocks (A 0) 0 0 (comp _ _ n n ℂ (diagonal fun j => A j.succ)) := by
  ext (i | ⟨a, i⟩) (j | ⟨b, j⟩)
  · simp [firstCopy]
  · simp [firstCopy, (Fin.succ_ne_zero b).symm]
  · simp [firstCopy]
  · simp [firstCopy, diagonal_apply]

/-- The class of a block diagonal field is the sum of the classes. -/
theorem mk_diagonal {k : ℕ} {A : Fin k → τ.space → Matrix n n ℂ} (hA : ∀ j, B.IsSign (A j)) :
    GradedClasses.mk ((copies (Fin k) B).graded (isSign_diagonal hA).odd (isSign_diagonal hA).sq) =
      ∑ j, GradedClasses.mk (B.graded (hA j).odd (hA j).sq) := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact GradedTwistedBundle.mk_of_subsingleton fun x => Subtype.coe_injective.subsingleton
  | succ k ih =>
    have hs := isSign_diagonal fun j : Fin k => hA j.succ
    have hP : ((copies (Fin (k + 1)) B).reindex (firstCopy k n)).P = (B.sum (copies (Fin k) B)).P :=
      ContinuousMap.ext fun x => submatrix_firstCopy fun _ => B.P x
    have hU : ((copies (Fin (k + 1)) B).reindex (firstCopy k n)).U = (B.sum (copies (Fin k) B)).U :=
      funext fun e => ContinuousMap.ext fun x => submatrix_firstCopy fun _ => B.U e x
    have h := mk_graded_congr (isSign_reindex (isSign_diagonal hA) (firstCopy k n)) ((hA 0).sum hs)
      hP hU (funext fun x => submatrix_firstCopy fun j => A j x)
    rw [Fin.sum_univ_succ, ← ih fun j => hA j.succ, ← BandFrame.mk_graded_sum (hA 0) hs, ← h]
    exact mk_reindex (isSign_diagonal hA) (firstCopy k n)

end RefinedNotions.BandCopies

end

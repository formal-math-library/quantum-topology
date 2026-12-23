/-
The seminormal representation of the Hecke algebra by matrices indexed by standard tableaux.
-/
import Canon.Lemmas.Hecke.Seminormal.Operators
import Canon.Lemmas.Hecke.Rank
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Young.StandardSwap
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Algebra.MatrixUnitsRange
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The seminormal representation on standard tableaux

Let `t` be an admissible unit of a commutative ring `R`. The content sequences of the standard
Young tableaux with `m` cells form a content system, and the seminormal representation attached
to it preserves their span. In the basis of the standard tableaux this gives a representation of
the Hecke algebra `HeckeAlgebraB R (t - 1) t m` by matrices whose rows and columns are indexed
by the standard tableaux with `m` cells.

## Main definitions and results

* `HeckeAlgebraB.ContentRep.repStd`: the representation on the free module on the standard
  tableaux.
* `HeckeAlgebraB.ContentRep.seminormalRep`: the same representation by matrices, with
  `seminormalRep_T_apply` for the generators and `seminormalRep_jm` for the Jucys–Murphy
  elements, which act by diagonal matrices.
* `HeckeAlgebraB.ContentRep.seminormalRep_apply_of_shape_ne`: the matrices vanish between
  tableaux of different shapes.
* `HeckeAlgebraB.ContentRep.mem_range_seminormalRep`: the image consists of all the matrices
  that vanish between tableaux of different shapes. The diagonal matrix units are polynomials in
  the Jucys–Murphy elements, since the contents separate the tableaux and the differences of
  distinct quantum integers are units; the other ones come from the generators, since tableaux
  of one shape are joined by exchanges of consecutive entries.
* `HeckeAlgebraB.ContentRep.seminormalRep_injective`: the representation is faithful, because
  the Hecke algebra is free of rank `m!`, the number of pairs of standard tableaux of the same
  shape.
* `HeckeAlgebraB.ContentRep.matUnit`: the matrix units of the Hecke algebra, with their
  multiplication table `matUnit_mul_matUnit`; the diagonal ones add up to `1`
  (`sum_matUnit_self`) and the matrix units span the algebra (`eq_sum_matUnit`).
* `HeckeAlgebraB.ContentRep.seminormalRep_incl`: the matrix of an element of the algebra on `m`
  strands, seen in the algebra on `m + 1` strands, is made of copies of its matrix on `m`
  strands, one for each last cell (the branching rule).
-/

namespace YoungDiagram

namespace Std

variable {m : ℕ}

/-- Two standard tableaux with the same truncation and the same last cell are equal. -/
theorem ext_trunc_last {U V : Std (m + 1)} (h : U.trunc = V.trunc)
    (hl : U.box (Fin.last m) = V.box (Fin.last m)) : U = V := by
  refine Std.ext fun j => ?_
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j => exact congrArg (fun W : Std m => W.box j) h

/-- A tableau of the shape of the truncation of a standard tableau `V` extends to a standard
tableau with the last cell of `V`. -/
theorem exists_trunc_eq (W : Std m) (V : Std (m + 1)) (h : W.shape = V.trunc.shape) :
    ∃ V' : Std (m + 1), V'.trunc = W ∧ V'.box (Fin.last m) = V.box (Fin.last m) := by
  have hc : W.shape ⋖ V.shape := h ▸ V.shape_trunc_covBy
  refine ⟨W.snoc hc, trunc_snoc W hc, ?_⟩
  rw [snoc_box_last]
  exact (eq_newCell hc (mem_shape.2 ⟨_, rfl⟩) (h ▸ V.box_last_notMem_shape_trunc)).symm

/-- Exchanging two entries other than the last one commutes with truncation. -/
theorem trunc_swap (V : Std (m + 1)) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |V.content ⟨i.castSucc.val + 1, Nat.lt_succ_of_lt h⟩ - V.content i.castSucc|)
    (hd' : 2 ≤ |V.trunc.content ⟨i.val + 1, h⟩ - V.trunc.content i|) :
    (V.swap i.castSucc (Nat.lt_succ_of_lt h) hd).trunc = V.trunc.swap i h hd' :=
  Std.ext fun j =>
    congrArg V.box ((Fin.castSucc_injective m).swap_apply i ⟨i.val + 1, h⟩ j)

/-- Exchanging two entries other than the last one does not move the last cell. -/
theorem swap_box_last (V : Std (m + 1)) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |V.content ⟨i.castSucc.val + 1, Nat.lt_succ_of_lt h⟩ - V.content i.castSucc|) :
    (V.swap i.castSucc (Nat.lt_succ_of_lt h) hd).box (Fin.last m) = V.box (Fin.last m) := by
  rw [swap_box, Equiv.swap_apply_of_ne_of_ne]
  · exact (Fin.castSucc_lt_last i).ne'
  · intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last, Fin.val_castSucc] at this
    omega

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The content sequences of the standard tableaux with `m` cells. -/
def stdContents (m : ℕ) : Set (Fin m → ℤ) :=
  Set.range (Std.content : Std m → Fin m → ℤ)

/-- The content sequence of a standard tableau belongs to the content sequences of the standard
tableaux. -/
theorem content_mem_stdContents (U : Std m) : U.content ∈ stdContents m :=
  ⟨U, rfl⟩

/-- The left position of a generator is not the last position. -/
theorem posL_val_succ_lt (i : Fin (m - 1)) : (posL i : Fin m).val + 1 < m := by
  have := i.isLt
  change i.val + 1 < m
  omega

/-- The content sequences of the standard tableaux form a content system. -/
theorem isContentSystem_stdContents (m : ℕ) : IsContentSystem (stdContents m) where
  swapClosed := by
    rintro i f ⟨T, rfl⟩ hd
    exact ⟨T.swap (posL i) (posL_val_succ_lt i) hd, rfl⟩
  succ_ne := by
    rintro i f ⟨T, rfl⟩
    exact T.content_succ_ne (posL i) (posL_val_succ_lt i)
  succ_succ_ne := by
    rintro i j hij f ⟨T, rfl⟩
    have h := T.content_succ_succ_ne (posL i) (by
      have := j.isLt
      change i.val + 2 < m
      omega)
    have e : (posR j : Fin m) = ⟨(posL i : Fin m).val + 2, by
        have := j.isLt; simp only [posL]; omega⟩ := by
      simp only [posR, posL, Fin.mk.injEq]
      omega
    rw [e]
    exact h

variable (R m) in
/-- The inclusion of the free module on the standard tableaux with `m` cells into the free
module on all integer sequences: a tableau goes to its content sequence. -/
noncomputable def inclStd : (Std m →₀ R) →ₗ[R] ((Fin m → ℤ) →₀ R) :=
  Finsupp.lmapDomain R R Std.content

variable (R m) in
/-- The coefficients of an element of the free module on all integer sequences at the content
sequences of the standard tableaux. -/
noncomputable def coeffStd : ((Fin m → ℤ) →₀ R) →ₗ[R] (Std m →₀ R) :=
  Finsupp.lcomapDomain Std.content Std.content_injective

theorem inclStd_single (T : Std m) : inclStd R m (Finsupp.single T 1) = bas T.content := by
  simp [inclStd, bas]

theorem coeffStd_apply (x : (Fin m → ℤ) →₀ R) (T : Std m) : coeffStd R m x T = x T.content :=
  rfl

theorem coeffStd_inclStd (y : Std m →₀ R) : coeffStd R m (inclStd R m y) = y :=
  Finsupp.comapDomain_mapDomain _ Std.content_injective y

theorem inclStd_mem_supported (y : Std m →₀ R) :
    inclStd R m y ∈ Finsupp.supported R R (stdContents m) := by
  classical
  rw [Finsupp.mem_supported]
  intro c hc
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  exact ⟨T, rfl⟩

theorem inclStd_coeffStd {x : (Fin m → ℤ) →₀ R}
    (hx : x ∈ Finsupp.supported R R (stdContents m)) : inclStd R m (coeffStd R m x) = x :=
  Finsupp.mapDomain_comapDomain _ Std.content_injective x ((Finsupp.mem_supported R x).1 hx)

variable {t : Rˣ}

/-- The seminormal representation of the Hecke algebra on `m` strands on the free module on the
standard tableaux with `m` cells. -/
noncomputable def repStd (ht : Admissible t) (m : ℕ) :
    HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] Module.End R (Std m →₀ R) where
  toFun a := coeffStd R m ∘ₗ rep ht (isContentSystem_stdContents m) a ∘ₗ inclStd R m
  map_one' := by
    refine LinearMap.ext fun y => ?_
    simp [coeffStd_inclStd]
  map_mul' a b := by
    refine LinearMap.ext fun y => ?_
    simp only [map_mul, LinearMap.comp_apply, Module.End.mul_apply]
    rw [inclStd_coeffStd (rep_mem_supported ht _ b (inclStd_mem_supported y))]
  map_zero' := by
    refine LinearMap.ext fun y => ?_
    simp
  map_add' a b := by
    refine LinearMap.ext fun y => ?_
    simp
  commutes' r := by
    refine LinearMap.ext fun y => ?_
    simp [coeffStd_inclStd]

/-- The coefficients of the seminormal representation on standard tableaux. -/
theorem repStd_single_apply (ht : Admissible t) (a : HeckeAlgebraB R ((t : R) - 1) t m)
    (T T' : Std m) :
    repStd ht m a (Finsupp.single T' 1) T =
      rep ht (isContentSystem_stdContents m) a (bas T'.content) T.content := by
  change coeffStd R m (rep ht _ a (inclStd R m (Finsupp.single T' 1))) T = _
  rw [coeffStd_apply, inclStd_single]

/-- The seminormal representation of the Hecke algebra on `m` strands by matrices whose rows and
columns are indexed by the standard tableaux with `m` cells. -/
noncomputable def seminormalRep (ht : Admissible t) (m : ℕ) :
    HeckeAlgebraB R ((t : R) - 1) t m →ₐ[R] Matrix (Std m) (Std m) R :=
  (LinearMap.toMatrixAlgEquiv (Finsupp.basisSingleOne (ι := Std m) (R := R))).toAlgHom.comp
    (repStd ht m)

/-- The entries of the seminormal matrices: the entry in row `T` and column `T'` is the
coefficient of the content sequence of `T` in the image of the content sequence of `T'`. -/
theorem seminormalRep_apply (ht : Admissible t) (a : HeckeAlgebraB R ((t : R) - 1) t m)
    (T T' : Std m) :
    seminormalRep ht m a T T' =
      rep ht (isContentSystem_stdContents m) a (bas T'.content) T.content := by
  rw [← repStd_single_apply]
  simp [seminormalRep, LinearMap.toMatrixAlgEquiv_apply]

/-- The matrix of a generator: the diagonal coefficient on the diagonal, and the off-diagonal
coefficient between a tableau and the tableau with the two entries exchanged. -/
theorem seminormalRep_T_apply (ht : Admissible t) (i : Fin (m - 1)) (U V : Std m) :
    seminormalRep ht m (T ((t : R) - 1) (t : R) i) U V =
      (if V = U then diagC t (V.content (posR i) - V.content (posL i)) else 0) +
        if V.content ∘ Equiv.swap (posL i) (posR i) = U.content then
          offC t (V.content (posR i) - V.content (posL i)) else 0 := by
  classical
  rw [seminormalRep_apply, rep_T_bas ht _ i (content_mem_stdContents V)]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, bas_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Std.content_injective.eq_iff]

/-- For an admissible parameter, `1 - 1 / [d]` is invertible when `|d| ≥ 2`. -/
theorem Admissible.isUnit_one_sub_qinv (ht : Admissible t) {d : ℤ} (hd : 2 ≤ |d|) :
    IsUnit (1 - qinv t d) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  have hd1 : d ≠ 1 := by
    rintro rfl
    simp at hd
  have h1 := ht.qinv_mul hd0
  have h2 : 1 - qinv t d = qinv t d * (qnum t d - qnum t 1) := by
    rw [qnum_one]
    linear_combination -h1
  rw [h2]
  exact (IsUnit.of_mul_eq_one _ h1).mul (ht.isUnit_qnum_sub hd1)

/-- The matrix of a generator between a tableau and the tableau with the two entries
exchanged. -/
theorem seminormalRep_T_apply_swap (ht : Admissible t) (V : Std m) (i : Fin m)
    (h : i.val + 1 < m) (hd : 2 ≤ |V.content ⟨i.val + 1, h⟩ - V.content i|) :
    seminormalRep ht m (T ((t : R) - 1) (t : R) ⟨i.val, by omega⟩) (V.swap i h hd) V =
      1 - qinv t (V.content ⟨i.val + 1, h⟩ - V.content i) := by
  rw [seminormalRep_T_apply, if_neg, zero_add]
  · exact (if_pos rfl).trans (offC_of_le t hd)
  · intro hV
    have := congrArg (fun W : Std m => W.content i) hV
    simp only [Std.swap_content, Equiv.swap_apply_left] at this
    exact V.content_succ_ne i h this.symm

/-- The seminormal matrices vanish between tableaux of different shapes. -/
theorem seminormalRep_apply_of_shape_ne (ht : Admissible t)
    (a : HeckeAlgebraB R ((t : R) - 1) t m) (U V : Std m) (h : U.shape ≠ V.shape) :
    seminormalRep ht m a U V = 0 := by
  induction a using HeckeAlgebraB.induction_on generalizing U V with
  | scalar r =>
    have hUV : U ≠ V := fun e => h (e ▸ rfl)
    rw [AlgHom.commutes, Matrix.algebraMap_matrix_apply, if_neg hUV]
  | gen i =>
    rw [seminormalRep_T_apply, if_neg (fun e : V = U => h (e ▸ rfl)), zero_add]
    split_ifs with hc
    · by_cases hd : 2 ≤ |V.content (posR i) - V.content (posL i)|
      · exfalso
        refine h ?_
        have hU : U = V.swap (posL i) (posL_val_succ_lt i) hd := Std.content_injective hc.symm
        subst hU
        exact Std.shape_swap V (posL i) (posL_val_succ_lt i) hd
      · exact offC_of_not_le t hd
    · rfl
  | add a b ha hb => rw [map_add, Matrix.add_apply, ha U V h, hb U V h, add_zero]
  | mul a b ha hb =>
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun W _ => ?_
    by_cases hW : U.shape = W.shape
    · rw [hb W V (hW ▸ h), mul_zero]
    · rw [ha U W hW, zero_mul]

/-- The Jucys–Murphy elements act by diagonal matrices: the entry at a tableau is the quantum
integer of the content of the cell of the corresponding entry. -/
theorem seminormalRep_jm (ht : Admissible t) (j : Fin m) :
    seminormalRep ht m (jm t m j.val) = Matrix.diagonal fun U : Std m => qnum t (U.content j) := by
  classical
  have h0 : ∀ f ∈ stdContents m, ∀ h : 0 < m, f ⟨0, h⟩ = 0 := by
    rintro f ⟨W, rfl⟩ h
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact W.content_zero
  ext U V
  rw [seminormalRep_apply, rep_jm_bas ht _ h0 j.val j.isLt (content_mem_stdContents V),
    Matrix.diagonal_apply]
  simp only [Finsupp.smul_apply, bas_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Std.content_injective.eq_iff, Fin.eta]
  by_cases hUV : V = U
  · subst hUV
    simp
  · rw [if_neg hUV, if_neg (fun e => hUV e.symm)]

/-- The image of the seminormal representation contains the diagonal matrix units. -/
theorem single_self_mem_range_seminormalRep (ht : Admissible t) (U : Std m) :
    Matrix.single U U (1 : R) ∈ (seminormalRep ht m).range :=
  MatrixRep.single_self_mem_range _ (fun j : Fin m => jm t m j.val)
    (fun j U => qnum t (U.content j)) (seminormalRep_jm ht) (fun U V hUV => by
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (Std.content_injective.ne hUV)
      exact ⟨j, ht.isUnit_qnum_sub hj⟩) U

/-- A tableau and the tableau with two consecutive entries exchanged are linked by the
seminormal representation. -/
theorem link_swap (ht : Admissible t) (V : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |V.content ⟨i.val + 1, h⟩ - V.content i|) :
    MatrixRep.Link (seminormalRep ht m) V (V.swap i h hd) :=
  ⟨T ((t : R) - 1) (t : R) ⟨i.val, by omega⟩, by
    rw [seminormalRep_T_apply_swap]
    exact ht.isUnit_one_sub_qinv hd⟩

/-- **The image of the seminormal representation.** For an admissible parameter the seminormal
matrices of the Hecke algebra on `m` strands are all the matrices, with rows and columns indexed
by the standard tableaux with `m` cells, that vanish between tableaux of different shapes. -/
theorem mem_range_seminormalRep (ht : Admissible t) (x : Matrix (Std m) (Std m) R) :
    x ∈ (seminormalRep ht m).range ↔ ∀ U V : Std m, U.shape ≠ V.shape → x U V = 0 :=
  MatrixRep.mem_range_iff Std.shape (single_self_mem_range_seminormalRep ht)
    (seminormalRep_apply_of_shape_ne ht)
    (fun U V hUV => Relation.ReflTransGen.mono
      (fun A _ ⟨i, h, hd, _, hB⟩ => hB ▸ link_swap ht A i h hd) _ _
      (Std.connected U V 0 hUV fun _ hj => absurd hj (Nat.not_lt_zero _))) x

/-- The image of the seminormal representation contains the matrix units between tableaux of
the same shape. -/
theorem single_mem_range_seminormalRep (ht : Admissible t) {U V : Std m}
    (h : U.shape = V.shape) : Matrix.single U V (1 : R) ∈ (seminormalRep ht m).range := by
  classical
  rw [mem_range_seminormalRep]
  intro A B hAB
  rw [Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact hAB h

/-- **The seminormal representation is faithful.** For an admissible parameter the Hecke
algebra on `m` strands is, by its seminormal matrices, the algebra of all matrices that vanish
between standard tableaux of different shapes. -/
theorem seminormalRep_injective (ht : Admissible t) (m : ℕ) :
    Function.Injective (seminormalRep ht m) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R (HeckeAlgebraB R ((t : R) - 1) t m)
    exact Function.injective_of_subsingleton _
  have := HeckeAlgebraB.free R ((t : R) - 1) (t : R) m
  have := HeckeAlgebraB.finite R ((t : R) - 1) (t : R) m
  exact MatrixRep.injective_of_finrank_eq Std.shape
    (fun U V h => single_mem_range_seminormalRep ht h)
    (by rw [finrank_eq_factorial, Std.natCard_pairs])

open Classical in
/-- The matrix units of the Hecke algebra with an admissible parameter: for standard tableaux
`U`, `V` of the same shape, the element whose seminormal matrix has the entry `1` in row `U` and
column `V` and the entry `0` elsewhere; for tableaux of different shapes, zero. -/
noncomputable def matUnit (ht : Admissible t) (U V : Std m) :
    HeckeAlgebraB R ((t : R) - 1) t m :=
  if h : U.shape = V.shape then
    ((AlgHom.mem_range _).1 (single_mem_range_seminormalRep ht h)).choose
  else 0

/-- The seminormal matrix of a matrix unit. -/
theorem seminormalRep_matUnit (ht : Admissible t) {U V : Std m} (h : U.shape = V.shape) :
    seminormalRep ht m (matUnit ht U V) = Matrix.single U V 1 := by
  rw [matUnit, dif_pos h]
  exact ((AlgHom.mem_range _).1 (single_mem_range_seminormalRep ht h)).choose_spec

/-- The matrix unit of two tableaux of different shapes is zero. -/
theorem matUnit_of_shape_ne (ht : Admissible t) {U V : Std m} (h : U.shape ≠ V.shape) :
    matUnit ht U V = 0 := by
  rw [matUnit, dif_neg h]

/-- The multiplication table of the matrix units. -/
theorem matUnit_mul_matUnit (ht : Admissible t) {U V V' W : Std m} (h₁ : U.shape = V.shape)
    (h₂ : V'.shape = W.shape) :
    matUnit ht U V * matUnit ht V' W = if V = V' then matUnit ht U W else 0 := by
  apply seminormalRep_injective ht m
  rw [map_mul, seminormalRep_matUnit ht h₁, seminormalRep_matUnit ht h₂]
  split_ifs with hV
  · subst hV
    rw [seminormalRep_matUnit ht (h₁.trans h₂), Matrix.single_mul_single_same, one_mul]
  · rw [map_zero, Matrix.single_mul_single_of_ne (h := hV)]

/-- The diagonal matrix units add up to `1`. -/
theorem sum_matUnit_self (ht : Admissible t) (m : ℕ) : ∑ U : Std m, matUnit ht U U = 1 := by
  apply seminormalRep_injective ht m
  rw [map_sum, map_one]
  ext V W
  rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single V]
  · rw [seminormalRep_matUnit ht rfl, Matrix.single_apply]
    simp
  · intro U _ hU
    rw [seminormalRep_matUnit ht rfl, Matrix.single_apply, if_neg fun h => hU h.1]
  · intro h
    exact (h (Finset.mem_univ V)).elim

/-- Every element of the Hecke algebra is the combination of the matrix units with its
seminormal matrix entries as coefficients. -/
theorem eq_sum_matUnit (ht : Admissible t) (x : HeckeAlgebraB R ((t : R) - 1) t m) :
    x = ∑ U : Std m, ∑ V : Std m, seminormalRep ht m x U V • matUnit ht U V := by
  apply seminormalRep_injective ht m
  conv_lhs => rw [Matrix.matrix_eq_sum_single (seminormalRep ht m x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [map_smul]
  by_cases h : U.shape = V.shape
  · rw [seminormalRep_matUnit ht h, Matrix.smul_single, smul_eq_mul, mul_one]
  · rw [seminormalRep_apply_of_shape_ne ht x U V h, zero_smul, Matrix.single_zero]

/-- **The seminormal representations along the tower.** The matrix of an element of the Hecke
algebra on `m` strands, seen in the Hecke algebra on `m + 1` strands, vanishes between tableaux
with different last cells, and between tableaux with the same last cell it is the matrix of the
element between the truncated tableaux. -/
theorem seminormalRep_incl (ht : Admissible t) (x : HeckeAlgebraB R ((t : R) - 1) t m)
    (U V : Std (m + 1)) :
    seminormalRep ht (m + 1) (incl ((t : R) - 1) (t : R) (Nat.le_succ m) x) U V =
      if U.box (Fin.last m) = V.box (Fin.last m) then seminormalRep ht m x U.trunc V.trunc
      else 0 := by
  classical
  induction x using HeckeAlgebraB.induction_on generalizing U V with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply]
    by_cases hUV : U = V
    · subst hUV
      simp
    · rw [if_neg hUV]
      split_ifs with hl htr
      · exact absurd (Std.ext_trunc_last htr hl) hUV
      · rfl
      · rfl
  | gen i =>
    rw [incl_T, seminormalRep_T_apply, seminormalRep_T_apply]
    have hlt : (posL i : Fin m).val + 1 < m := posL_val_succ_lt i
    -- the tableau `V` with the two entries exchanged, when this is allowed
    have key : ∀ hd : 2 ≤ |V.content ⟨(posL i : Fin m).castSucc.val + 1, Nat.lt_succ_of_lt hlt⟩ -
        V.content (posL i : Fin m).castSucc|,
        (V.content ∘ Equiv.swap (posL (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i))
          (posR (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i)) = U.content ↔
          U = V.swap (posL i : Fin m).castSucc (Nat.lt_succ_of_lt hlt) hd) ∧
        (V.trunc.content ∘ Equiv.swap (posL i) (posR i) = U.trunc.content ↔
          U.trunc = (V.swap (posL i : Fin m).castSucc (Nat.lt_succ_of_lt hlt) hd).trunc) := by
      intro hd
      refine ⟨⟨fun hc => Std.content_injective hc.symm, fun hU => ?_⟩,
        ⟨fun hc => ?_, fun hU => ?_⟩⟩
      · rw [hU]
        rfl
      · rw [Std.trunc_swap V (posL i) hlt hd hd]
        exact Std.content_injective hc.symm
      · rw [hU, Std.trunc_swap V (posL i) hlt hd hd]
        rfl
    by_cases hd : 2 ≤ |V.content ⟨(posL i : Fin m).castSucc.val + 1, Nat.lt_succ_of_lt hlt⟩ -
        V.content (posL i : Fin m).castSucc|
    · obtain ⟨k1, k2⟩ := key hd
      by_cases hl : U.box (Fin.last m) = V.box (Fin.last m)
      · rw [if_pos hl]
        congr 1
        · by_cases hUV : V = U
          · subst hUV
            rw [if_pos rfl, if_pos rfl]
            rfl
          · rw [if_neg hUV, if_neg fun htr => hUV (Std.ext_trunc_last htr hl.symm)]
        · by_cases hc : U = V.swap (posL i : Fin m).castSucc (Nat.lt_succ_of_lt hlt) hd
          · rw [if_pos (k1.2 hc), if_pos (k2.2 (congrArg Std.trunc hc))]
            rfl
          · rw [if_neg fun h => hc (k1.1 h), if_neg fun h => hc (Std.ext_trunc_last (k2.1 h)
              (hl.trans (Std.swap_box_last V (posL i) hlt hd).symm))]
      · rw [if_neg hl, if_neg fun e : V = U => hl (e ▸ rfl), zero_add, if_neg]
        intro hc
        refine hl ?_
        rw [k1.1 hc]
        exact Std.swap_box_last V (posL i) hlt hd
    · have h0 : offC t (V.content ⟨(posL i : Fin m).castSucc.val + 1, Nat.lt_succ_of_lt hlt⟩ -
          V.content (posL i : Fin m).castSucc) = 0 := offC_of_not_le t hd
      have e1 : offC t (V.content (posR (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i)) -
          V.content (posL (Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ m) 1) i))) = 0 := h0
      have e2 : offC t (V.trunc.content (posR i) - V.trunc.content (posL i)) = 0 := h0
      rw [e1, e2, ite_self, ite_self, add_zero, add_zero]
      by_cases hl : U.box (Fin.last m) = V.box (Fin.last m)
      · rw [if_pos hl]
        by_cases hUV : V = U
        · subst hUV
          rw [if_pos rfl, if_pos rfl]
          rfl
        · rw [if_neg hUV, if_neg fun htr => hUV (Std.ext_trunc_last htr hl.symm)]
      · rw [if_neg hl, if_neg fun e : V = U => hl (e ▸ rfl)]
  | add x y hx hy =>
    rw [map_add, map_add, Matrix.add_apply, hx, hy, map_add, Matrix.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Matrix.mul_apply]
    simp only [hx, hy]
    by_cases hl : U.box (Fin.last m) = V.box (Fin.last m)
    · rw [if_pos hl, map_mul, Matrix.mul_apply]
      have hne : ∀ W : Std (m + 1),
          ((if U.box (Fin.last m) = W.box (Fin.last m) then
              seminormalRep ht m x U.trunc W.trunc else 0) *
            if W.box (Fin.last m) = V.box (Fin.last m) then
              seminormalRep ht m y W.trunc V.trunc else 0) ≠ 0 →
          U.box (Fin.last m) = W.box (Fin.last m) := by
        intro W hW
        by_contra hcon
        exact hW (by rw [if_neg hcon, zero_mul])
      refine Finset.sum_bij_ne_zero (fun W _ _ => W.trunc) (fun _ _ _ => Finset.mem_univ _)
        (fun W₁ _ h₁ W₂ _ h₂ htr => Std.ext_trunc_last htr ((hne W₁ h₁).symm.trans (hne W₂ h₂)))
        (fun W' _ hW' => ?_) (fun W _ hW => ?_)
      · have hsh : W'.shape = V.trunc.shape := by
          by_contra hcon
          exact hW' (by rw [seminormalRep_apply_of_shape_ne ht y W' V.trunc hcon, mul_zero])
        obtain ⟨W, hW, hWl⟩ := Std.exists_trunc_eq W' V hsh
        refine ⟨W, Finset.mem_univ _, ?_, hW⟩
        rw [if_pos (hl.trans hWl.symm), if_pos hWl, hW]
        exact hW'
      · rw [if_pos (hne W hW), if_pos ((hne W hW).symm.trans hl)]
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun W _ => ?_
      by_cases h1 : U.box (Fin.last m) = W.box (Fin.last m)
      · rw [if_neg fun h2 => hl (h1.trans h2), mul_zero]
      · rw [if_neg h1, zero_mul]

end ContentRep

end HeckeAlgebraB

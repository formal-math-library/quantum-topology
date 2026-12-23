import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.KTheory.IdemOperations
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The Euler form of the Grothendieck group of a graded algebra

For a graded algebra `A` over a field `k`, the Euler form on the Grothendieck group of the
finitely generated graded projective modules is `⟨[P], [P']⟩ = dim_q Hom(P, P')`: the
coefficient of `T ^ n` is the dimension over `k` of the space of the homomorphisms `P → P'`
that raise the degree by `n`, which are the degree-preserving homomorphisms `P⟦n⟧ ⟶ P'`.

For the modules `(⊕ᵢ A{dᵢ}) p` cut out by homogeneous idempotent matrices, the homomorphisms of
degree `n` are the right multiplications by the matrices `u` with `p u p' = u` whose entry
`u i j` has degree `n + dᵢ - d'ⱼ`. With this description the file proves, for the Euler form
with values in the Laurent polynomials, that it is antilinear in the first variable and linear
in the second for the shift, that `dim_q Hom(A e, A e') = dim_q e A e'` for idempotents of
degree `0`, and that a finite-dimensional graded algebra has such an Euler form. The Euler form
with values in the Laurent series is in `Canon.Lemmas.KTheory.EulerSeries`.

## Main definitions

* `IdemModule.homSpace P P' n`: the space of the matrices of the homomorphisms of degree `n`.
* `IdemModule.homEquiv P P' n`: its identification with the homomorphisms `P⟦n⟧ ⟶ P'`.
* `IdemModule.corner 𝒜 e e' m`: the component of degree `m` of `e A e'`.
* `KTheory.GradedK0.IsEulerForm B`: the biadditive map `B` is the Euler form.
* `KTheory.blockForm`, `KTheory.sumForm`: the restriction of a biadditive map on a direct sum
  to a summand, and the orthogonal sum of biadditive maps on the summands.
-/

universe u v

open CategoryTheory GradedModuleCatB

namespace IdemModule

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ι ι' κ : Type} [Fintype ι] [Fintype ι']
  [Fintype κ]

/-- The space of the matrices of the homomorphisms of degree `n` between the graded modules
`(⊕ᵢ A{dᵢ}) p` and `(⊕ⱼ A{d'ⱼ}) p'` cut out by homogeneous idempotent matrices: the matrices
`u` with `p u p' = u` whose entry `u i j` has degree `n + dᵢ - d'ⱼ`. Right multiplication by
such a matrix sends row vectors of degree `m` to row vectors of degree `m + n`. -/
def homSpace (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) : Submodule k (Matrix ι ι' A) where
  carrier := {u | P.matrix * u * P'.matrix = u ∧ ∀ i j, u i j ∈ 𝒜 (n + P.shift i - P'.shift j)}
  add_mem' := by
    rintro u u' ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨?_, fun i j => add_mem (hu' i j) (hv' i j)⟩
    rw [Matrix.mul_add, Matrix.add_mul, hu, hv]
  zero_mem' := ⟨by rw [Matrix.mul_zero, Matrix.zero_mul], fun i j => zero_mem _⟩
  smul_mem' := by
    rintro a u ⟨hu, hu'⟩
    refine ⟨?_, fun i j => Submodule.smul_mem _ a (hu' i j)⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hu]

omit [GradedAlgebra 𝒜] in
/-- A matrix lies in `homSpace P P' n` exactly when it is fixed by the two idempotent matrices
and its entries have the degrees of a homomorphism of degree `n`. -/
theorem mem_homSpace {P : Datum 𝒜 ι} {P' : Datum 𝒜 ι'} {n : ℤ} {u : Matrix ι ι' A} :
    u ∈ homSpace P P' n ↔
      P.matrix * u * P'.matrix = u ∧ ∀ i j, u i j ∈ 𝒜 (n + P.shift i - P'.shift j) :=
  Iff.rfl

omit [GradedAlgebra 𝒜] in
/-- A matrix of `homSpace P P' n` is fixed by right multiplication by the second idempotent
matrix. -/
theorem mul_eq_of_mem_homSpace {P : Datum 𝒜 ι} {P' : Datum 𝒜 ι'} {n : ℤ} {u : Matrix ι ι' A}
    (hu : u ∈ homSpace P P' n) : u * P'.matrix = u := by
  rw [← hu.1, Matrix.mul_assoc, P'.idem]

omit [GradedAlgebra 𝒜] in
/-- A matrix of `homSpace P P' n` is fixed by left multiplication by the first idempotent
matrix. -/
theorem eq_mul_of_mem_homSpace {P : Datum 𝒜 ι} {P' : Datum 𝒜 ι'} {n : ℤ} {u : Matrix ι ι' A}
    (hu : u ∈ homSpace P P' n) : P.matrix * u = u := by
  rw [← hu.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, P.idem]

/-- The matrix of a homomorphism of degree `n` between the modules cut out by two homogeneous
idempotent matrices lies in `homSpace`. -/
theorem matrixOfMap_mem_homSpace [DecidableEq ι] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ)
    (f : P.module⟦n⟧ ⟶ P'.module) :
    matrixOfMap P.idem (p' := P'.matrix) f.1 ∈ homSpace P P' n := by
  have h1 : P.matrix * matrixOfMap P.idem (p' := P'.matrix) f.1 =
      matrixOfMap P.idem (p' := P'.matrix) f.1 := by
    ext i j
    have h := congrFun (vecMul_matrixOfMap P.idem (p' := P'.matrix) f.1 (row P.idem i)) j
    rw [Matrix.mul_apply]
    rw [Matrix.vecMul, dotProduct] at h
    simp only [coe_row] at h
    exact h
  have h2 : matrixOfMap P.idem (p' := P'.matrix) f.1 * P'.matrix =
      matrixOfMap P.idem (p' := P'.matrix) f.1 := by
    ext i j
    have h := congrFun (mem_carrier.1 (f.1 (row P.idem i)).2) j
    rw [Matrix.mul_apply]
    exact h
  refine ⟨by rw [h1, h2], fun i j => ?_⟩
  have hrow : row P.idem i ∈ piece 𝒜 P.shift P.matrix (P.shift i + n - n) := by
    rw [add_sub_cancel_right]
    exact row_mem_piece 𝒜 P.idem P.homog i
  have h := f.2 (P.shift i + n) (row P.idem i) hrow j
  rw [show n + P.shift i - P'.shift j = P.shift i + n - P'.shift j by ring]
  exact h

/-- Right multiplication by a matrix of `homSpace P P' n`, as a homomorphism of degree `n`
between the modules cut out by the two homogeneous idempotent matrices. -/
def homOfMatrix (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) (u : homSpace P P' n) :
    P.module⟦n⟧ ⟶ P'.module :=
  ⟨mapOfMatrix P.matrix u.1 (mul_eq_of_mem_homSpace u.2), fun m x hx => by
    have hu : IsHomog 𝒜 (fun i => P.shift i + n) P'.shift u.1 := fun i j => by
      rw [show P.shift i + n - P'.shift j = n + P.shift i - P'.shift j by ring]
      exact u.2.2 i j
    have hx' : x ∈ piece 𝒜 (fun i => P.shift i + n) P.matrix m := fun i => by
      rw [show m - (P.shift i + n) = m - n - P.shift i by ring]
      exact hx i
    exact mapOfMatrix_mem_piece 𝒜 P.matrix (mul_eq_of_mem_homSpace u.2) hu hx'⟩

/-- The homomorphisms of degree `n` between the modules cut out by two homogeneous idempotent
matrices correspond to the matrices of `homSpace`, linearly over the ground field: a
homomorphism goes to its matrix, and a matrix to the right multiplication by it. -/
def homEquiv [DecidableEq ι] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) :
    (P.module⟦n⟧ ⟶ P'.module) ≃ₗ[k] homSpace P P' n where
  toFun f := ⟨matrixOfMap P.idem (p' := P'.matrix) f.1, matrixOfMap_mem_homSpace P P' n f⟩
  map_add' f g := Subtype.ext (by
    ext i j
    rfl)
  map_smul' r f := Subtype.ext (by
    ext i j
    change (algebraMap k A r • f.1 (row P.idem i) : carrier P'.matrix).1 j = _
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, Algebra.smul_def]
    rfl)
  invFun u := homOfMatrix P P' n u
  left_inv f := hom_ext_apply fun x => Subtype.ext (vecMul_matrixOfMap P.idem f.1 x)
  right_inv u := Subtype.ext (by
    ext i j
    have h := congrFun (congrFun (eq_mul_of_mem_homSpace u.2) i) j
    rw [Matrix.mul_apply] at h
    change Matrix.vecMul (row P.idem i : ι → A) u.1 j = u.1 i j
    rw [Matrix.vecMul, dotProduct]
    simp only [coe_row]
    exact h)

omit [GradedAlgebra 𝒜] in
/-- Raising the shifts of the first matrix by `a` turns the homomorphisms of degree `n` into
those of degree `n + a`. -/
theorem homSpace_shiftBy_left (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (a n : ℤ) :
    homSpace (P.shiftBy a) P' n = homSpace P P' (n + a) := by
  ext u
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  change u i j ∈ 𝒜 (n + (P.shift i + a) - P'.shift j) ↔ _
  rw [show n + (P.shift i + a) - P'.shift j = n + a + P.shift i - P'.shift j by ring]

omit [GradedAlgebra 𝒜] in
/-- Raising the shifts of the second matrix by `a` turns the homomorphisms of degree `n` into
those of degree `n - a`. -/
theorem homSpace_shiftBy_right (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (a n : ℤ) :
    homSpace P (P'.shiftBy a) n = homSpace P P' (n - a) := by
  ext u
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => ?_)
  change u i j ∈ 𝒜 (n + P.shift i - (P'.shift j + a)) ↔ _
  rw [show n + P.shift i - (P'.shift j + a) = n - a + P.shift i - P'.shift j by ring]

omit [GradedAlgebra 𝒜] in
/-- A matrix with two blocks of rows lies in the space of a block sum in the first variable
exactly when its blocks lie in the spaces of the summands. -/
theorem fromRows_mem_homSpace_iff {P : Datum 𝒜 ι} {Q : Datum 𝒜 κ} {P' : Datum 𝒜 ι'} {n : ℤ}
    {w₁ : Matrix ι ι' A} {w₂ : Matrix κ ι' A} :
    Matrix.fromRows w₁ w₂ ∈ homSpace (P.sum Q) P' n ↔
      w₁ ∈ homSpace P P' n ∧ w₂ ∈ homSpace Q P' n := by
  change (Matrix.fromBlocks P.matrix 0 0 Q.matrix * Matrix.fromRows w₁ w₂ * P'.matrix =
      Matrix.fromRows w₁ w₂ ∧ ∀ i j, Matrix.fromRows w₁ w₂ i j ∈
        𝒜 (n + Sum.elim P.shift Q.shift i - P'.shift j)) ↔ _
  simp only [mem_homSpace, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul,
    add_zero, zero_add, Matrix.fromRows_mul, Matrix.fromRows_inj.eq_iff, Sum.forall,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Sum.elim_inl, Sum.elim_inr]
  tauto

omit [GradedAlgebra 𝒜] in
/-- A matrix with two blocks of columns lies in the space of a block sum in the second
variable exactly when its blocks lie in the spaces of the summands. -/
theorem fromCols_mem_homSpace_iff {P : Datum 𝒜 ι} {P' : Datum 𝒜 ι'} {Q' : Datum 𝒜 κ} {n : ℤ}
    {w₁ : Matrix ι ι' A} {w₂ : Matrix ι κ A} :
    Matrix.fromCols w₁ w₂ ∈ homSpace P (P'.sum Q') n ↔
      w₁ ∈ homSpace P P' n ∧ w₂ ∈ homSpace P Q' n := by
  change (P.matrix * Matrix.fromCols w₁ w₂ * Matrix.fromBlocks P'.matrix 0 0 Q'.matrix =
      Matrix.fromCols w₁ w₂ ∧ ∀ i j, Matrix.fromCols w₁ w₂ i j ∈
        𝒜 (n + P.shift i - Sum.elim P'.shift Q'.shift j)) ↔ _
  simp only [mem_homSpace, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, zero_add, Matrix.fromCols_inj.eq_iff, Sum.forall,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun i j => (h3 i).1 j⟩, h2, fun i j => (h3 i).2 j⟩,
    fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, fun i => ⟨h3 i, h4 i⟩⟩⟩

/-- The space of a block sum in the first variable is the product of the spaces of the
summands. -/
def homSpaceSumLeft (P : Datum 𝒜 ι) (Q : Datum 𝒜 κ) (P' : Datum 𝒜 ι') (n : ℤ) :
    homSpace (P.sum Q) P' n ≃ₗ[k] homSpace P P' n × homSpace Q P' n where
  toFun w :=
    (⟨w.1.toRows₁, (fromRows_mem_homSpace_iff.1
      (by rw [Matrix.fromRows_toRows]; exact w.2)).1⟩,
     ⟨w.1.toRows₂, (fromRows_mem_homSpace_iff.1
      (by rw [Matrix.fromRows_toRows]; exact w.2)).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Matrix.fromRows x.1.1 x.2.1, fromRows_mem_homSpace_iff.2 ⟨x.1.2, x.2.2⟩⟩
  left_inv w := Subtype.ext (Matrix.fromRows_toRows _)
  right_inv x := Prod.ext (Subtype.ext (Matrix.toRows₁_fromRows _ _))
    (Subtype.ext (Matrix.toRows₂_fromRows _ _))

/-- The space of a block sum in the second variable is the product of the spaces of the
summands. -/
def homSpaceSumRight (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (Q' : Datum 𝒜 κ) (n : ℤ) :
    homSpace P (P'.sum Q') n ≃ₗ[k] homSpace P P' n × homSpace P Q' n where
  toFun w :=
    (⟨w.1.toCols₁, (fromCols_mem_homSpace_iff.1
      (by rw [Matrix.fromCols_toCols]; exact w.2)).1⟩,
     ⟨w.1.toCols₂, (fromCols_mem_homSpace_iff.1
      (by rw [Matrix.fromCols_toCols]; exact w.2)).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Matrix.fromCols x.1.1 x.2.1, fromCols_mem_homSpace_iff.2 ⟨x.1.2, x.2.2⟩⟩
  left_inv w := Subtype.ext (Matrix.fromCols_toCols _)
  right_inv x := Prod.ext (Subtype.ext (Matrix.toCols₁_fromCols _ _))
    (Subtype.ext (Matrix.toCols₂_fromCols _ _))

/-- The spaces of matrices of homomorphisms of two equivalent homogeneous idempotent matrices
into a third are isomorphic. -/
theorem nonempty_homSpace_equiv_left {P : Datum 𝒜 ι} {Q : Datum 𝒜 κ}
    (h : Equivalent 𝒜 P.shift P.matrix Q.shift Q.matrix) (P' : Datum 𝒜 ι') (n : ℤ) :
    Nonempty (homSpace P P' n ≃ₗ[k] homSpace Q P' n) := by
  classical
  obtain ⟨e⟩ := (P.nonempty_iso_iff Q).2 h
  exact ⟨(homEquiv P P' n).symm ≪≫ₗ
    Linear.homCongr k ((shiftFunctor (GradedModuleCatB 𝒜) n).mapIso e) (Iso.refl P'.module) ≪≫ₗ
    homEquiv Q P' n⟩

/-- The spaces of matrices of homomorphisms from a homogeneous idempotent matrix into two
equivalent ones are isomorphic. -/
theorem nonempty_homSpace_equiv_right (P : Datum 𝒜 ι) {P' : Datum 𝒜 ι'} {Q' : Datum 𝒜 κ}
    (h : Equivalent 𝒜 P'.shift P'.matrix Q'.shift Q'.matrix) (n : ℤ) :
    Nonempty (homSpace P P' n ≃ₗ[k] homSpace P Q' n) := by
  classical
  obtain ⟨e⟩ := (P'.nonempty_iso_iff Q').2 h
  exact ⟨(homEquiv P P' n).symm ≪≫ₗ
    Linear.homCongr k (Iso.refl (P.module⟦n⟧)) e ≪≫ₗ homEquiv P Q' n⟩

/-- Over a finite-dimensional graded algebra only finitely many homogeneous components are
nonzero. -/
theorem finite_setOf_grading_ne_bot [Module.Finite k A] : {m : ℤ | 𝒜 m ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep
    (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep

/-- Over a finite-dimensional graded algebra there are nonzero homomorphisms between two
finitely generated graded projective modules in finitely many degrees only. -/
theorem finite_setOf_homSpace_ne_bot [Module.Finite k A] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') :
    {n : ℤ | homSpace P P' n ≠ ⊥}.Finite := by
  have hS : {m : ℤ | 𝒜 m ≠ ⊥}.Finite := finite_setOf_grading_ne_bot
  refine ((Set.finite_univ (α := ι × ι')).biUnion fun x _ =>
    hS.image fun m => m - P.shift x.1 + P'.shift x.2).subset ?_
  intro n hn
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hn
  obtain ⟨i, j, hij⟩ : ∃ i j, u i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu0 (Matrix.ext hcon)
  refine Set.mem_biUnion (Set.mem_univ (i, j)) ⟨n + P.shift i - P'.shift j, ?_, by ring⟩
  intro hbot
  have h := hu.2 i j
  rw [hbot, Submodule.mem_bot] at h
  exact hij h

/-- The component of degree `m` of the corner `e A e'` of a graded algebra: the elements `x` of
degree `m` with `e x e' = x`. -/
def corner (𝒜 : ℤ → Submodule k A) (e e' : A) (m : ℤ) : Submodule k A where
  carrier := {x | e * x * e' = x ∧ x ∈ 𝒜 m}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [mul_add, add_mul, hx, hy], add_mem hx' hy'⟩
  zero_mem' := ⟨by rw [mul_zero, zero_mul], zero_mem _⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨by rw [mul_smul_comm, smul_mul_assoc, hx], Submodule.smul_mem _ a hx'⟩

omit [GradedAlgebra 𝒜] in
/-- An element lies in the component of degree `m` of the corner `e A e'` exactly when it has
degree `m` and is fixed by the two idempotents. -/
theorem mem_corner {e e' : A} {m : ℤ} {x : A} :
    x ∈ corner 𝒜 e e' m ↔ e * x * e' = x ∧ x ∈ 𝒜 m :=
  Iff.rfl

omit [GradedAlgebra 𝒜] in
/-- The corner of the idempotent `1` is the whole homogeneous component. -/
theorem corner_one_one (m : ℤ) : corner 𝒜 1 1 m = 𝒜 m := by
  ext x
  rw [mem_corner, one_mul, mul_one]
  exact and_iff_right rfl

/-- The homomorphisms of degree `n` from `A e {a}` to `A e' {a'}`, for idempotents `e` and `e'`
of degree `0`, are the right multiplications by the elements of degree `n + a - a'` of the
corner `e A e'`. -/
def homSpaceSingle (e : A) (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) (e' : A)
    (he' : e' * e' = e') (hdeg' : e' ∈ 𝒜 0) (a' n : ℤ) :
    homSpace (Datum.single e he hdeg a) (Datum.single e' he' hdeg' a') n ≃ₗ[k]
      corner 𝒜 e e' (n + a - a') where
  toFun w := ⟨w.1 () (), by
    have h := congrFun (congrFun w.2.1 ()) ()
    simp only [Datum.single, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.of_apply] at h
    exact ⟨h, w.2.2 () ()⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨Matrix.of fun _ _ => x.1, by
    refine ⟨?_, fun _ _ => x.2.2⟩
    ext i j
    simp only [Datum.single, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.of_apply]
    exact x.2.1⟩
  left_inv w := Subtype.ext (Matrix.ext fun _ _ => rfl)
  right_inv x := Subtype.ext rfl

end IdemModule

namespace KTheory

namespace GradedK0

open IdemModule LaurentPolynomial

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- The biadditive map `B` on the Grothendieck group of a graded algebra over a field `k`,
with values in the Laurent polynomials, is the Euler form `⟨[P], [P']⟩ = dim_q Hom(P, P')`: for
finitely generated graded projective modules `P` and `P'` and every integer `n`, the space
`P⟦n⟧ ⟶ P'` of the homomorphisms `P → P'` that raise the degree by `n` is finite-dimensional
over `k`, and its dimension is the coefficient of `T ^ n` in `B [P] [P']`. -/
def IsEulerForm (B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ) : Prop :=
  ∀ (P P' : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P) (hP' : isFGProjective 𝒜 P') (n : ℤ),
    Module.Finite k (P⟦n⟧ ⟶ P') ∧
      (B (of P hP) (of P' hP')).coeff n = (Module.finrank k (P⟦n⟧ ⟶ P') : ℤ)

/-- The coefficient of `T ^ n` in a product with the monomial `T ^ a`. -/
theorem coeff_T_mul (a n : ℤ) (f : LaurentPolynomial ℤ) :
    (T a * f).coeff n = f.coeff (n - a) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (n - a) fun m _ => by omega, one_mul]

/-- The Euler form on the classes of two homogeneous idempotent matrices: the space of the
matrices of the homomorphisms of degree `n` is finite-dimensional, and its dimension is the
coefficient of `T ^ n`. -/
theorem IsEulerForm.coeff_ofIdem {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) :
    Module.Finite k (homSpace P P' n) ∧
      (B (ofIdem P) (ofIdem P')).coeff n = (Module.finrank k (homSpace P P' n) : ℤ) := by
  classical
  obtain ⟨h1, h2⟩ := h P.module P'.module P.isFGProjective_module P'.isFGProjective_module n
  refine ⟨Module.Finite.equiv (homEquiv P P' n), ?_⟩
  rw [← (homEquiv P P' n).finrank_eq]
  exact h2

/-- A biadditive map is the Euler form as soon as it has the dimensions of the spaces of
matrices of homomorphisms as coefficients on the classes of homogeneous idempotent
matrices. -/
theorem isEulerForm_of_coeff_ofIdem {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : ∀ (m m' : ℕ) (P : Datum 𝒜 (Fin m)) (P' : Datum 𝒜 (Fin m')) (n : ℤ),
      Module.Finite k (homSpace P P' n) ∧
        (B (ofIdem P) (ofIdem P')).coeff n = (Module.finrank k (homSpace P P' n) : ℤ)) :
    IsEulerForm B := by
  intro M M' hM hM' n
  obtain ⟨m, P, ⟨e⟩⟩ := Datum.exists_iso_module ⟨M, hM⟩
  obtain ⟨m', P', ⟨e'⟩⟩ := Datum.exists_iso_module ⟨M', hM'⟩
  obtain ⟨h1, h2⟩ := h m m' P P' n
  have E : (M⟦n⟧ ⟶ M') ≃ₗ[k] homSpace P P' n :=
    Linear.homCongr k ((shiftFunctor (GradedModuleCatB 𝒜) n).mapIso e) e' ≪≫ₗ homEquiv P P' n
  refine ⟨Module.Finite.equiv E.symm, ?_⟩
  rw [E.finrank_eq, ← h2, of_eq_of_iso e hM P.isFGProjective_module,
    of_eq_of_iso e' hM' P'.isFGProjective_module]
  rfl

/-- The Euler form is antilinear in the first variable: shifting the first module up by `a`
multiplies the form by `T ^ (-a)`. -/
theorem IsEulerForm.T_smul_left {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) (a : ℤ) (x y : GradedK0 𝒜) :
    B ((T a : LaurentPolynomial ℤ) • x) y = T (-a) * B x y := by
  have key : (B.comp (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (T a : LaurentPolynomial ℤ))) =
      (AddMonoidHom.mulLeft (T (-a) : LaurentPolynomial ℤ)).compHom.comp B := by
    refine hom_ext_ofIdem fun m P => hom_ext_ofIdem fun m' P' => LaurentPolynomial.ext fun n => ?_
    change (B ((T a : LaurentPolynomial ℤ) • ofIdem P) (ofIdem P')).coeff n =
      (T (-a) * B (ofIdem P) (ofIdem P')).coeff n
    rw [T_smul_ofIdem, (h.coeff_ofIdem (P.shiftBy a) P' n).2, homSpace_shiftBy_left,
      coeff_T_mul, (h.coeff_ofIdem P P' (n - -a)).2, sub_neg_eq_add]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- The Euler form is linear in the second variable: shifting the second module up by `a`
multiplies the form by `T ^ a`. -/
theorem IsEulerForm.T_smul_right {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) (a : ℤ) (x y : GradedK0 𝒜) :
    B x ((T a : LaurentPolynomial ℤ) • y) = T a * B x y := by
  have key : (AddMonoidHom.compHom' (DistribSMul.toAddMonoidHom (GradedK0 𝒜)
      (T a : LaurentPolynomial ℤ))).comp B =
      (AddMonoidHom.mulLeft (T a : LaurentPolynomial ℤ)).compHom.comp B := by
    refine hom_ext_ofIdem fun m P => hom_ext_ofIdem fun m' P' => LaurentPolynomial.ext fun n => ?_
    change (B (ofIdem P) ((T a : LaurentPolynomial ℤ) • ofIdem P')).coeff n =
      (T a * B (ofIdem P) (ofIdem P')).coeff n
    rw [T_smul_ofIdem, (h.coeff_ofIdem P (P'.shiftBy a) n).2, homSpace_shiftBy_right,
      coeff_T_mul, (h.coeff_ofIdem P P' (n - a)).2]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- The Euler form on the classes of the modules `A e {a}` and `A e' {a'}` of two idempotents
of degree `0`: the component of degree `n + a - a'` of the corner `e A e'` is
finite-dimensional, and its dimension is the coefficient of `T ^ n`. -/
theorem IsEulerForm.coeff_ofIdem_single {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) (e : A) (he : e * e = e) (hdeg : e ∈ 𝒜 0) (a : ℤ) (e' : A)
    (he' : e' * e' = e') (hdeg' : e' ∈ 𝒜 0) (a' n : ℤ) :
    Module.Finite k (corner 𝒜 e e' (n + a - a')) ∧
      (B (ofIdem (Datum.single e he hdeg a)) (ofIdem (Datum.single e' he' hdeg' a'))).coeff n =
        (Module.finrank k (corner 𝒜 e e' (n + a - a')) : ℤ) := by
  obtain ⟨h1, h2⟩ := h.coeff_ofIdem (Datum.single e he hdeg a) (Datum.single e' he' hdeg' a') n
  refine ⟨Module.Finite.equiv (homSpaceSingle e he hdeg a e' he' hdeg' a' n), ?_⟩
  rw [h2, (homSpaceSingle e he hdeg a e' he' hdeg' a' n).finrank_eq]

/-- The Euler form with the variable inverted counts the homomorphisms that lower the degree:
the space `P ⟶ P'⟦n⟧` is finite-dimensional, and its dimension is the coefficient of `T ^ n`
in the image of `B [P] [P']` under the involution that inverts the variable. -/
theorem IsEulerForm.coeff_invert {B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ}
    (h : IsEulerForm B) (P P' : GradedModuleCatB 𝒜) (hP : isFGProjective 𝒜 P)
    (hP' : isFGProjective 𝒜 P') (n : ℤ) :
    Module.Finite k (P ⟶ P'⟦n⟧) ∧
      (invert (B (of P hP) (of P' hP'))).coeff n = (Module.finrank k (P ⟶ P'⟦n⟧) : ℤ) := by
  obtain ⟨h1, h2⟩ := h P P' hP hP' (-n)
  refine ⟨Module.Finite.equiv (homShiftEquiv P P' n), ?_⟩
  rw [invert_apply, h2, (homShiftEquiv P P' n).finrank_eq]

/-- Over a finite-dimensional graded algebra, the Laurent polynomial whose coefficient of
`T ^ n` is the dimension of the space of matrices of the homomorphisms of degree `n` between
the modules cut out by two homogeneous idempotent matrices. -/
noncomputable def eulerPoly [Module.Finite k A] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') :
    LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite
    (fun n => (Module.finrank k (homSpace P P' n) : ℤ))
    ((finite_setOf_homSpace_ne_bot P P').subset fun n hn hbot => hn (by
      change (Module.finrank k (homSpace P P' n) : ℤ) = 0
      rw [hbot, finrank_bot, Nat.cast_zero])))

/-- The coefficients of `eulerPoly` are the dimensions of the spaces of matrices. -/
theorem coeff_eulerPoly [Module.Finite k A] (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (n : ℤ) :
    (eulerPoly P P').coeff n = (Module.finrank k (homSpace P P' n) : ℤ) :=
  rfl

/-- A finite-dimensional graded algebra over a field has an Euler form. -/
theorem exists_isEulerForm [Module.Finite k A] :
    ∃ B : GradedK0 𝒜 →+ GradedK0 𝒜 →+ LaurentPolynomial ℤ, IsEulerForm B := by
  refine ⟨liftIdem₂ (fun ι ι' _ _ P P' => eulerPoly P P') ?_ ?_ ?_ ?_,
    isEulerForm_of_coeff_ofIdem fun m m' P P' n => ⟨inferInstance, ?_⟩⟩
  · intro ι κ ι' _ _ _ P Q P' h
    refine LaurentPolynomial.ext fun n => ?_
    obtain ⟨e⟩ := nonempty_homSpace_equiv_left h P' n
    rw [coeff_eulerPoly, coeff_eulerPoly, e.finrank_eq]
  · intro ι ι' κ' _ _ _ P P' Q' h
    refine LaurentPolynomial.ext fun n => ?_
    obtain ⟨e⟩ := nonempty_homSpace_equiv_right P h n
    rw [coeff_eulerPoly, coeff_eulerPoly, e.finrank_eq]
  · intro ι κ ι' _ _ _ P Q P'
    refine LaurentPolynomial.ext fun n => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eulerPoly, coeff_eulerPoly,
      coeff_eulerPoly, (homSpaceSumLeft P Q P' n).finrank_eq, Module.finrank_prod,
      Nat.cast_add]
  · intro ι ι' κ' _ _ _ P P' Q'
    refine LaurentPolynomial.ext fun n => ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eulerPoly, coeff_eulerPoly,
      coeff_eulerPoly, (homSpaceSumRight P P' Q' n).finrank_eq, Module.finrank_prod,
      Nat.cast_add]
  · rw [liftIdem₂_ofIdem, coeff_eulerPoly]

end GradedK0

section OrthogonalSum

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] {R : Type*}
  [AddCommGroup R]

open DirectSum

/-- The restriction of a biadditive map on a direct sum of abelian groups to the summand of
the index `i`. -/
def blockForm (B : (⨁ i, G i) →+ (⨁ i, G i) →+ R) (i : ι) : G i →+ G i →+ R :=
  (AddMonoidHom.compHom' (DirectSum.of G i)).comp (B.comp (DirectSum.of G i))

/-- The biadditive map on a direct sum of abelian groups with orthogonal summands that is a
given biadditive map on each summand. -/
def sumForm (B : ∀ i, G i →+ G i →+ R) : (⨁ i, G i) →+ (⨁ i, G i) →+ R :=
  DirectSum.toAddMonoid fun i =>
    (AddMonoidHom.compHom' (DirectSum.component ℤ ι G i).toAddMonoidHom).comp (B i)

/-- The value of `sumForm` on two elements of the same summand. -/
theorem sumForm_of_of_self (B : ∀ i, G i →+ G i →+ R) (i : ι) (x y : G i) :
    sumForm B (DirectSum.of G i x) (DirectSum.of G i y) = B i x y := by
  rw [sumForm, DirectSum.toAddMonoid_of]
  change B i x (DirectSum.component ℤ ι G i (DirectSum.lof ℤ ι G i y)) = _
  rw [DirectSum.component.lof_self]

/-- The value of `sumForm` on elements of two different summands is `0`. -/
theorem sumForm_of_of_ne (B : ∀ i, G i →+ G i →+ R) {i j : ι} (h : i ≠ j) (x : G i)
    (y : G j) : sumForm B (DirectSum.of G i x) (DirectSum.of G j y) = 0 := by
  rw [sumForm, DirectSum.toAddMonoid_of]
  change B i x (DirectSum.component ℤ ι G i (DirectSum.lof ℤ ι G j y)) = _
  rw [DirectSum.component.of, dif_neg (Ne.symm h), map_zero]

end OrthogonalSum

end KTheory

/-
Classes in the reduced group `K̄₁` of linear equivalences in bases indexed by finite types.
-/
import Canon.Lemmas.KTheory.ScalingTorsion
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Classes in `K̄₁` in bases indexed by finite types

A linear equivalence of free modules with bases indexed by `Fin n` has a class in `K₁`
(`BasedModule.k1Class`).  In the reduced group `K̄₁ = K₁ / {±1}` the class does not depend on
the order of the basis: the matrix of a transposition is the product of three elementary
matrices and the diagonal matrix `diag(-1, 1, …, 1)`.  So a linear equivalence in bases indexed
by finite types of equal cardinality has a class in `K̄₁`, `BasedModule.reducedClass`.

## Main definitions and results

* `BasedModule.mk_k1Class_reindex_perm`: the class in `K̄₁` of the identity from a basis to a
  permutation of it is trivial.
* `BasedModule.reducedClass b b' e`: the class in `K̄₁` of `e` in the bases `b`, `b'`.
* `BasedModule.reducedClass_eq_mk_k1Class`, `BasedModule.reducedClass_fin`: it is computed in
  any enumerations of the bases.
* `BasedModule.reducedClass_trans`: it is multiplicative.
* `BasedModule.reducedClass_reindex_refl`: it is trivial on the identity from a basis to a
  reindexing of it.
* `BasedModule.reducedClass_prod_lower`: the class of a block lower triangular equivalence of
  products is the product of the classes of its diagonal blocks.
-/

universe u v

open Matrix AlgebraicKTheory Matrix.StableGeneralLinearGroup

namespace Matrix.GeneralLinearGroup

variable {R : Type u} [Ring R]

/-- The product of the three elementary matrices `e_{zy}(1) e_{yz}(-1) e_{zy}(1)` and the
diagonal matrix with `-1` at the place `z` is the matrix of the transposition of `z` and `y`. -/
theorem elementary_mul_sign_eq {n : ℕ} (z y : Fin n) (h : z ≠ y) :
    (1 + Matrix.single z y (1 : R)) * (1 + Matrix.single y z (-1 : R)) *
        (1 + Matrix.single z y (1 : R)) *
        (1 - Matrix.single z z (1 : R) - Matrix.single z z (1 : R)) =
      1 - Matrix.single z z (1 : R) - Matrix.single y y (1 : R) + Matrix.single z y (1 : R) +
        Matrix.single y z (1 : R) := by
  have hneg : Matrix.single y z (-1 : R) = -Matrix.single y z (1 : R) := by
    ext i j
    simp only [Matrix.single_apply, Matrix.neg_apply]
    split_ifs <;> simp
  rw [hneg]
  simp only [mul_add, add_mul, mul_sub, mul_one, one_mul, mul_neg, neg_mul,
    Matrix.single_mul_single_same, ne_eq, h.symm, not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, neg_zero]
  abel

/-- The stabilisation of the matrix `(-1)` of size one is the diagonal matrix with `-1` at the
first place. -/
theorem coe_stabilize_neg_one {n : ℕ} (hn : 1 ≤ n) :
    ((stabilize R 1 n hn (Units.map
        (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom (-1)) :
        GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      1 - Matrix.single (⟨0, hn⟩ : Fin n) ⟨0, hn⟩ (1 : R) - Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ 1 := by
  ext i j
  rw [stabilize_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hi : (i : ℕ) < 1
  · by_cases hj : (j : ℕ) < 1
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by simpa using hi)
      have hj0 : j = ⟨0, hn⟩ := Fin.ext (by simpa using hj)
      subst hi0 hj0
      simp
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext (by simpa using hi)
      have hj0 : ¬ j = ⟨0, hn⟩ := fun h => hj (by simp [h])
      subst hi0
      simp [hj, Ne.symm hj0]
  · have hi0 : ¬ i = ⟨0, hn⟩ := fun h => hi (by simp [h])
    simp [hi, Ne.symm hi0]

end Matrix.GeneralLinearGroup

namespace Matrix.StableGeneralLinearGroup

open Matrix.GeneralLinearGroup

variable {R : Type u} [Ring R]

/-- The class in the stable general linear group of an invertible matrix over a finite index
type, in an enumeration of the index type. -/
noncomputable def ofEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : ι ≃ Fin n) :
    GL ι R →* StableGeneralLinearGroup R :=
  (of R n).comp (Units.map (reindexHom e))

/-- The class of an elementary matrix over a finite index type lies in the elementary
subgroup. -/
theorem ofEquiv_transvection_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : ι ≃ Fin n) (p q : ι) (h : p ≠ q) (r : R) :
    ofEquiv e (transvection p q h r) ∈ elementarySubgroup R := by
  refine Subgroup.subset_closure ⟨n, e p, e q, fun h' => h (e.injective h'), r,
    congrArg (of R n) (Units.ext ?_)⟩
  show (1 : Matrix (Fin n) (Fin n) R) + Matrix.single _ _ r =
    ((1 : Matrix ι ι R) + Matrix.single p q r).submatrix e.symm e.symm
  rw [Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, Matrix.submatrix_one_equiv,
    Matrix.submatrix_single_equiv, Equiv.symm_symm]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The lower block unipotent matrix with the rectangular block `N` in the lower left corner. -/
def lowerRect (N : Matrix κ ι R) : GL (ι ⊕ κ) R where
  val := Matrix.fromBlocks 1 0 N 1
  inv := Matrix.fromBlocks 1 0 (-N) 1
  val_inv := by simp [Matrix.fromBlocks_multiply]
  inv_val := by simp [Matrix.fromBlocks_multiply]

/-- Lower block unipotent matrices multiply by adding their blocks. -/
theorem lowerRect_add (N N' : Matrix κ ι R) : lowerRect (N + N') = lowerRect N * lowerRect N' :=
  Units.ext (by
    show Matrix.fromBlocks 1 0 (N + N') 1 = Matrix.fromBlocks 1 0 N 1 * Matrix.fromBlocks 1 0 N' 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.one_mul, zero_add, Matrix.zero_mul])

/-- The lower block unipotent matrix of the zero block is the identity. -/
theorem lowerRect_zero : lowerRect (0 : Matrix κ ι R) = 1 :=
  Units.ext Matrix.fromBlocks_one

/-- The lower block unipotent matrix of a block with one nonzero entry is elementary. -/
theorem lowerRect_single (i : κ) (j : ι) (r : R) :
    lowerRect (Matrix.single i j r) = transvection (Sum.inr i) (Sum.inl j) Sum.inr_ne_inl r :=
  Units.ext (by
    show Matrix.fromBlocks 1 0 (Matrix.single i j r) 1 = 1 + Matrix.single (Sum.inr i) (Sum.inl j) r
    ext (a | a) (b | b) <;>
      simp [Matrix.single_apply, Matrix.one_apply])

/-- The class of a lower block unipotent matrix lies in the elementary subgroup. -/
theorem ofEquiv_lowerRect_mem {n : ℕ} (e : ι ⊕ κ ≃ Fin n) (N : Matrix κ ι R) :
    ofEquiv e (lowerRect N) ∈ elementarySubgroup R := by
  induction N using Matrix.induction_on' with
  | h_zero => rw [lowerRect_zero, map_one]; exact one_mem _
  | h_add X Y hX hY => rw [lowerRect_add, map_mul]; exact mul_mem hX hY
  | h_std_basis i j r => rw [lowerRect_single]; exact ofEquiv_transvection_mem e _ _ _ r

end Matrix.StableGeneralLinearGroup

namespace BasedModule

open Matrix.GeneralLinearGroup

variable {R : Type u} [Ring R]

/-- The matrix of the identity from a basis to the same basis with two members exchanged is the
matrix of the transposition. -/
theorem toMatrix_reindex_swap {n : ℕ} {X : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis (Fin n) Rᵐᵒᵖ X) (z y : Fin n) (h : z ≠ y) :
    toMatrix b (b.reindex (Equiv.swap z y)) (LinearMap.id : X →ₗ[Rᵐᵒᵖ] X) =
      1 - Matrix.single z z (1 : R) - Matrix.single y y (1 : R) + Matrix.single z y (1 : R) +
        Matrix.single y z (1 : R) := by
  ext i j
  simp only [toMatrix, Matrix.of_apply, LinearMap.id_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_swap, Module.Basis.repr_self, Finsupp.single_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hiz : i = z
  · subst hiz
    rw [Equiv.swap_apply_left]
    by_cases hj : j = y
    · subst hj; simp [h, h.symm]
    · by_cases hj' : j = i
      · subst hj'; simp [h, h.symm]
      · simp [hj, Ne.symm hj, Ne.symm hj', h.symm]
  · by_cases hiy : i = y
    · subst hiy
      rw [Equiv.swap_apply_right]
      by_cases hj : j = z
      · subst hj; simp [h, h.symm]
      · by_cases hj' : j = i
        · subst hj'; simp [h, h.symm]
        · simp [hj, Ne.symm hj, Ne.symm hj', h]
    · rw [Equiv.swap_apply_of_ne_of_ne hiz hiy]
      by_cases hj : j = i
      · subst hj; simp [Ne.symm hiz, Ne.symm hiy]
      · simp [hj, Ne.symm hj, Ne.symm hiz, Ne.symm hiy]

/-- The class in `K̄₁` of the identity from a basis to the same basis with the first member
exchanged with another one is trivial. -/
theorem mk_k1Class_reindex_swap_zero {n : ℕ} {X : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis (Fin n) Rᵐᵒᵖ X) (hn : 1 ≤ n) (y : Fin n) (hy : (⟨0, hn⟩ : Fin n) ≠ y) :
    (QuotientGroup.mk (k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex (Equiv.swap ⟨0, hn⟩ y)⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1 := by
  have key : k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex (Equiv.swap ⟨0, hn⟩ y)⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl =
      QuotientGroup.mk (of R n (elementary ⟨0, hn⟩ y hy 1 * elementary y ⟨0, hn⟩ hy.symm (-1) *
        elementary ⟨0, hn⟩ y hy 1 * stabilize R 1 n hn (Units.map
          (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom (-1)))) := by
    unfold k1Class
    refine congrArg (fun A => (QuotientGroup.mk (of R n A) : K₁ R)) (Units.ext ?_)
    have e : (b.reindex (Equiv.swap ⟨0, hn⟩ y)).reindex (finCongr (rfl : n = n)) =
        b.reindex (Equiv.swap ⟨0, hn⟩ y) := by
      ext i; simp
    show toMatrix b ((b.reindex (Equiv.swap ⟨0, hn⟩ y)).reindex (finCongr rfl))
        (LinearEquiv.refl Rᵐᵒᵖ X).toLinearMap =
      (1 + Matrix.single ⟨0, hn⟩ y (1 : R)) * (1 + Matrix.single y ⟨0, hn⟩ (-1 : R)) *
        (1 + Matrix.single ⟨0, hn⟩ y (1 : R)) *
        ((stabilize R 1 n hn (Units.map
          (Matrix.scalar (Fin 1) : R →+* Matrix (Fin 1) (Fin 1) R).toMonoidHom (-1)) :
          GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
    rw [e, coe_stabilize_neg_one, elementary_mul_sign_eq _ y hy]
    exact toMatrix_reindex_swap b _ y hy
  have hel : ∀ (i j : Fin n) (hij : i ≠ j) (r : R),
      (QuotientGroup.mk (of R n (elementary i j hij r)) : K₁ R) = 1 := fun i j hij r =>
    (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (Subgroup.subset_closure ⟨n, i, j, hij, r, rfl⟩))
  rw [key, map_mul, map_mul, map_mul, of_stabilize]
  simp only [QuotientGroup.mk_mul, hel, one_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

/-- If the classes in `K̄₁` of the identity from a basis to its permutation by `σ`, and from
there to the further permutation by `τ`, are trivial, then so is the class of the identity from
the basis to its permutation by `τ * σ`. -/
theorem mk_k1Class_reindex_mul {n : ℕ} {X : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis (Fin n) Rᵐᵒᵖ X) (σ τ : Equiv.Perm (Fin n))
    (hσ : (QuotientGroup.mk (k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex σ⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1)
    (hτ : (QuotientGroup.mk (k1Class ⟨X, n, b.reindex σ⟩ ⟨X, n, (b.reindex σ).reindex τ⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1) :
    (QuotientGroup.mk (k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex (τ * σ)⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1 := by
  have e : b.reindex (τ * σ) = (b.reindex σ).reindex τ := by
    ext i; simp only [Module.Basis.reindex_apply]; rfl
  have h := k1Class_trans ⟨X, n, b⟩ ⟨X, n, b.reindex σ⟩ ⟨X, n, (b.reindex σ).reindex τ⟩
    (LinearEquiv.refl Rᵐᵒᵖ X) (LinearEquiv.refl Rᵐᵒᵖ X) rfl rfl
  rw [e]
  have h' : (LinearEquiv.refl Rᵐᵒᵖ X).trans (LinearEquiv.refl Rᵐᵒᵖ X) =
      LinearEquiv.refl Rᵐᵒᵖ X := rfl
  rw [h'] at h
  rw [h, QuotientGroup.mk_mul, hσ, hτ, one_mul]

/-- The class in `K̄₁` of the identity from a basis to the same basis with two members
exchanged is trivial. -/
theorem mk_k1Class_reindex_swap {n : ℕ} {X : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis (Fin n) Rᵐᵒᵖ X) (x y : Fin n) (hxy : x ≠ y) :
    (QuotientGroup.mk (k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex (Equiv.swap x y)⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1 := by
  have hn : 1 ≤ n := x.pos
  by_cases hx : x = ⟨0, hn⟩
  · subst hx
    exact mk_k1Class_reindex_swap_zero b hn y hxy
  · by_cases hy : y = ⟨0, hn⟩
    · subst hy
      rw [Equiv.swap_comm]
      exact mk_k1Class_reindex_swap_zero b hn x hxy.symm
    · have e : Equiv.swap x y =
          Equiv.swap ⟨0, hn⟩ y * (Equiv.swap ⟨0, hn⟩ x * Equiv.swap ⟨0, hn⟩ y) := by
        rw [← mul_assoc, Equiv.swap_comm ⟨0, hn⟩ x, Equiv.swap_mul_swap_mul_swap hx hxy,
          Equiv.swap_comm]
      rw [e]
      refine mk_k1Class_reindex_mul b _ _ (mk_k1Class_reindex_mul b _ _ ?_ ?_) ?_
      · exact mk_k1Class_reindex_swap_zero b hn y (Ne.symm hy)
      · exact mk_k1Class_reindex_swap_zero _ hn x (Ne.symm hx)
      · exact mk_k1Class_reindex_swap_zero _ hn y (Ne.symm hy)

/-- The class in `K̄₁` of the identity from a basis to a permutation of it is trivial. -/
theorem mk_k1Class_reindex_perm {n : ℕ} {X : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis (Fin n) Rᵐᵒᵖ X) (σ : Equiv.Perm (Fin n)) :
    (QuotientGroup.mk (k1Class ⟨X, n, b⟩ ⟨X, n, b.reindex σ⟩
      (LinearEquiv.refl Rᵐᵒᵖ X) rfl) : ReducedK₁ R) = 1 := by
  induction σ using Equiv.Perm.swap_induction_on generalizing b with
  | one =>
    have e : b.reindex (1 : Equiv.Perm (Fin n)) = b := by
      ext i; simp only [Module.Basis.reindex_apply]; rfl
    rw [e]
    exact congrArg _ (k1Class_refl ⟨X, n, b⟩)
  | swap_mul f x y hxy ih =>
    exact mk_k1Class_reindex_mul b f _ (ih b) (mk_k1Class_reindex_swap _ x y hxy)

/-- The class in `K̄₁` of a linear equivalence of free modules with bases indexed by finite
types does not depend on the enumerations of the two bases. -/
theorem mk_k1Class_reindex_eq {ι ι' : Type*} {X Y : Type v} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis ι' Rᵐᵒᵖ Y)
    (e : X ≃ₗ[Rᵐᵒᵖ] Y) {n n' m m' : ℕ} (α : ι ≃ Fin n) (β : ι' ≃ Fin n') (h : n = n')
    (α' : ι ≃ Fin m) (β' : ι' ≃ Fin m') (h' : m = m') :
    (QuotientGroup.mk (k1Class ⟨X, n, b.reindex α⟩ ⟨Y, n', b'.reindex β⟩ e h) : ReducedK₁ R) =
      QuotientGroup.mk (k1Class ⟨X, m, b.reindex α'⟩ ⟨Y, m', b'.reindex β'⟩ e h') := by
  subst h h'
  have hnm : n = m := by simpa using Fintype.card_congr (α.symm.trans α')
  subst hnm
  have e1 : b.reindex α = (b.reindex α').reindex (α'.symm.trans α) := by
    ext i; simp
  have e2 : b'.reindex β' = (b'.reindex β).reindex (β.symm.trans β') := by
    ext i; simp
  have hl := mk_k1Class_reindex_perm (R := R) (b.reindex α') (α'.symm.trans α)
  have hr := mk_k1Class_reindex_perm (R := R) (b'.reindex β) (β.symm.trans β')
  rw [← e1] at hl
  rw [← e2] at hr
  have h1 := k1Class_trans ⟨X, n, b.reindex α'⟩ ⟨X, n, b.reindex α⟩ ⟨Y, n, b'.reindex β⟩
    (LinearEquiv.refl Rᵐᵒᵖ X) e rfl rfl
  have h2 := k1Class_trans ⟨X, n, b.reindex α'⟩ ⟨Y, n, b'.reindex β⟩ ⟨Y, n, b'.reindex β'⟩
    ((LinearEquiv.refl Rᵐᵒᵖ X).trans e) (LinearEquiv.refl Rᵐᵒᵖ Y) rfl rfl
  have he : ((LinearEquiv.refl Rᵐᵒᵖ X).trans e).trans (LinearEquiv.refl Rᵐᵒᵖ Y) = e :=
    LinearEquiv.ext fun _ => rfl
  rw [he, h1] at h2
  rw [h2, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hl, hr, one_mul, mul_one]

/-- The class in `K₁` of a linear equivalence taking the basis to the basis is trivial. -/
theorem k1Class_eq_one_of_forall_apply_eq (M M' : BasedModule.{u, v} R)
    (f : M.carrier ≃ₗ[Rᵐᵒᵖ] M'.carrier) (h : M.rank = M'.rank)
    (hf : ∀ i, f (M.basis i) = M'.basis (Fin.cast h i)) : k1Class M M' f h = 1 := by
  obtain ⟨X, r, b⟩ := M
  obtain ⟨X', r', b'⟩ := M'
  dsimp only at h f hf
  subst h
  unfold k1Class
  rw [← QuotientGroup.mk_one, ← map_one (of R r)]
  refine congrArg (fun A => (QuotientGroup.mk (of R r A) : K₁ R)) (Units.ext ?_)
  have e : b'.reindex (finCongr (rfl : r = r)) = b' := by ext i; simp
  show toMatrix b (b'.reindex (finCongr rfl)) f.toLinearMap = 1
  rw [e]
  ext i j
  simp only [toMatrix, Matrix.of_apply, LinearEquiv.coe_coe, hf, Fin.cast_eq_self,
    Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The class in `K̄₁(R)` of a linear equivalence in bases indexed by finite types of equal
cardinality (`1` if the cardinalities differ). -/
noncomputable def reducedClass {ι ι' : Type} [Fintype ι] [Fintype ι'] {X Y : Type v}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis ι' Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) :
    ReducedK₁ R :=
  if h : Fintype.card ι = Fintype.card ι' then
    QuotientGroup.mk (k1Class ⟨X, Fintype.card ι, b.reindex (Fintype.equivFin ι)⟩
      ⟨Y, Fintype.card ι', b'.reindex (Fintype.equivFin ι')⟩ e h)
  else 1

variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] {X Y Z : Type v}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Rᵐᵒᵖ Z]

/-- The class in `K̄₁` of a linear equivalence is computed in any enumerations of the two
bases. -/
theorem reducedClass_eq_mk_k1Class (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis ι' Rᵐᵒᵖ Y)
    (e : X ≃ₗ[Rᵐᵒᵖ] Y) {n n' : ℕ} (α : ι ≃ Fin n) (β : ι' ≃ Fin n') (h : n = n') :
    reducedClass b b' e =
      QuotientGroup.mk (k1Class ⟨X, n, b.reindex α⟩ ⟨Y, n', b'.reindex β⟩ e h) := by
  have hc : Fintype.card ι = Fintype.card ι' := by
    rw [Fintype.card_congr α, Fintype.card_congr β, Fintype.card_fin, Fintype.card_fin, h]
  rw [reducedClass, dif_pos hc]
  exact mk_k1Class_reindex_eq b b' e _ _ hc α β h

/-- For bases indexed by `Fin N`, the class in `K̄₁` of a linear equivalence is the image of
its class in `K₁`. -/
theorem reducedClass_fin {N N' : ℕ} (b : Module.Basis (Fin N) Rᵐᵒᵖ X)
    (b' : Module.Basis (Fin N') Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) (h : N = N') :
    reducedClass b b' e = QuotientGroup.mk (k1Class ⟨X, N, b⟩ ⟨Y, N', b'⟩ e h) := by
  have h1 := reducedClass_eq_mk_k1Class b b' e (Equiv.refl (Fin N)) (Equiv.refl (Fin N')) h
  rwa [Module.Basis.reindex_refl, Module.Basis.reindex_refl] at h1

/-- The class in `K̄₁` of a composite of linear equivalences is the product of the classes. -/
theorem reducedClass_trans (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis ι' Rᵐᵒᵖ Y)
    (b'' : Module.Basis ι'' Rᵐᵒᵖ Z) (e : X ≃ₗ[Rᵐᵒᵖ] Y) (e' : Y ≃ₗ[Rᵐᵒᵖ] Z)
    (h : Fintype.card ι = Fintype.card ι') (h' : Fintype.card ι' = Fintype.card ι'') :
    reducedClass b b'' (e.trans e') = reducedClass b b' e * reducedClass b' b'' e' := by
  rw [reducedClass, reducedClass, reducedClass, dif_pos h, dif_pos h', dif_pos (h.trans h'),
    k1Class_trans ⟨X, Fintype.card ι, b.reindex (Fintype.equivFin ι)⟩
      ⟨Y, Fintype.card ι', b'.reindex (Fintype.equivFin ι')⟩
      ⟨Z, Fintype.card ι'', b''.reindex (Fintype.equivFin ι'')⟩ e e' h h',
    QuotientGroup.mk_mul, ReducedK₁.mul_comm]

/-- The class in `K̄₁` of a linear equivalence taking the basis to the basis, up to a bijection
of the index types, is trivial. -/
theorem reducedClass_eq_one_of_forall (b : Module.Basis ι Rᵐᵒᵖ X)
    (b' : Module.Basis ι' Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) (σ : ι ≃ ι')
    (h : ∀ i, e (b i) = b' (σ i)) : reducedClass b b' e = 1 := by
  rw [reducedClass_eq_mk_k1Class b b' e (Fintype.equivFin ι)
    (σ.symm.trans (Fintype.equivFin ι)) rfl,
    k1Class_eq_one_of_forall_apply_eq ⟨X, Fintype.card ι, b.reindex (Fintype.equivFin ι)⟩
      ⟨Y, Fintype.card ι, b'.reindex (σ.symm.trans (Fintype.equivFin ι))⟩ e rfl
      (fun i => by simp [h]), QuotientGroup.mk_one]

/-- The class in `K̄₁` of the identity from a basis to a reindexing of it is trivial. -/
theorem reducedClass_reindex_refl (b : Module.Basis ι Rᵐᵒᵖ X) (σ : ι ≃ ι') :
    reducedClass b (b.reindex σ) (LinearEquiv.refl Rᵐᵒᵖ X) = 1 :=
  reducedClass_eq_one_of_forall b (b.reindex σ) (LinearEquiv.refl Rᵐᵒᵖ X) σ
    (fun i => by simp)

/-- The matrix of a linear map in reindexed bases is the reindexed matrix. -/
theorem toMatrix_reindex {ι κ ι' κ' X Y : Type*} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis κ Rᵐᵒᵖ Y)
    (α : ι ≃ ι') (β : κ ≃ κ') (f : X →ₗ[Rᵐᵒᵖ] Y) :
    toMatrix (b.reindex α) (b'.reindex β) f = (toMatrix b b' f).submatrix β.symm α.symm := by
  ext i j
  simp [toMatrix]

/-- The class in `K₁` of a linear equivalence of based modules is the class of any invertible
matrix whose underlying matrix is the matrix of the equivalence. -/
theorem k1Class_eq_mk_of (M M' : BasedModule.{u, v} R) (f : M.carrier ≃ₗ[Rᵐᵒᵖ] M'.carrier)
    (h : M.rank = M'.rank) (V : GL (Fin M.rank) R)
    (hV : (V : Matrix (Fin M.rank) (Fin M.rank) R) =
      toMatrix M.basis (M'.basis.reindex (finCongr h.symm)) f.toLinearMap) :
    k1Class M M' f h = QuotientGroup.mk (of R M.rank V) := by
  unfold k1Class
  exact congrArg (fun A => (QuotientGroup.mk (of R M.rank A) : K₁ R)) (Units.ext hV.symm)

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    {X₁ X₂ Y₁ Y₂ : Type v} [AddCommGroup X₁] [Module Rᵐᵒᵖ X₁] [AddCommGroup X₂]
    [Module Rᵐᵒᵖ X₂] [AddCommGroup Y₁] [Module Rᵐᵒᵖ Y₁] [AddCommGroup Y₂] [Module Rᵐᵒᵖ Y₂]

/-- The class in `K̄₁` of a unipotent automorphism of a product, `(x, y) ↦ (x, N x + y)`, is
trivial. -/
theorem reducedClass_prod_of_unipotent (b₁ : Module.Basis ι₁ Rᵐᵒᵖ X₁)
    (b₂ : Module.Basis ι₂ Rᵐᵒᵖ X₂) (u : (X₁ × X₂) ≃ₗ[Rᵐᵒᵖ] (X₁ × X₂))
    (hu₁ : ∀ x y, (u (x, y)).1 = x) (hu₂ : ∀ y, u (0, y) = (0, y)) :
    reducedClass (b₁.prod b₂) (b₁.prod b₂) u = 1 := by
  classical
  let ε := Fintype.equivFin (ι₁ ⊕ ι₂)
  let N : Matrix ι₂ ι₁ R := Matrix.of fun i j => MulOpposite.unop (b₂.repr (u (b₁ j, 0)).2 i)
  have hm : toMatrix (b₁.prod b₂) (b₁.prod b₂) u.toLinearMap = Matrix.fromBlocks 1 0 N 1 := by
    ext (i | i) (j | j)
    · simp only [toMatrix, Module.Basis.prod_apply, Matrix.of_apply, LinearEquiv.coe_coe,
        Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, Module.Basis.prod_repr_inl, hu₁,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.one_apply, eq_comm (a := i)]
      split_ifs <;> rfl
    · simp [toMatrix, Module.Basis.prod_apply, hu₂]
    · simp [toMatrix, Module.Basis.prod_apply, N]
    · simp only [toMatrix, Module.Basis.prod_apply, Matrix.of_apply, LinearEquiv.coe_coe,
        Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply, Module.Basis.prod_repr_inr, hu₂,
        Module.Basis.repr_self, Finsupp.single_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, eq_comm (a := i)]
      split_ifs <;> rfl
  have hk := k1Class_eq_mk_of ⟨X₁ × X₂, _, (b₁.prod b₂).reindex ε⟩
    ⟨X₁ × X₂, _, (b₁.prod b₂).reindex ε⟩ u rfl (Units.map (reindexHom ε) (lowerRect N)) (by
      have e : ((b₁.prod b₂).reindex ε).reindex (finCongr rfl) = (b₁.prod b₂).reindex ε := by
        ext i <;> simp
      show (Matrix.fromBlocks 1 0 N 1).submatrix ε.symm ε.symm =
        toMatrix ((b₁.prod b₂).reindex ε) (((b₁.prod b₂).reindex ε).reindex (finCongr rfl))
          u.toLinearMap
      rw [e, toMatrix_reindex, hm])
  rw [reducedClass_eq_mk_k1Class _ _ u ε ε rfl, hk]
  have h1 : (QuotientGroup.mk (of R _ (Units.map (reindexHom ε) (lowerRect N))) : K₁ R) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (ofEquiv_lowerRect_mem ε N))
  rw [h1, QuotientGroup.mk_one]

/-- The class in `K₁` of `P × id` in the product bases is the class of `P`. -/
theorem k1Class_prodCongr_refl {n m : ℕ} (b₁ : Module.Basis (Fin n) Rᵐᵒᵖ X₁)
    (c₁ : Module.Basis (Fin n) Rᵐᵒᵖ Y₁) (b₂ : Module.Basis (Fin m) Rᵐᵒᵖ X₂)
    (P : X₁ ≃ₗ[Rᵐᵒᵖ] Y₁) :
    k1Class ⟨X₁ × X₂, n + m, (b₁.prod b₂).reindex finSumFinEquiv⟩
        ⟨Y₁ × X₂, n + m, (c₁.prod b₂).reindex finSumFinEquiv⟩
        (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ X₂)) rfl =
      k1Class ⟨X₁, n, b₁⟩ ⟨Y₁, n, c₁⟩ P rfl := by
  obtain ⟨U, hU, hk⟩ : ∃ U : GL (Fin n) R, (U : Matrix (Fin n) (Fin n) R) =
      toMatrix b₁ (c₁.reindex (finCongr rfl)) P.toLinearMap ∧
      k1Class ⟨X₁, n, b₁⟩ ⟨Y₁, n, c₁⟩ P rfl = QuotientGroup.mk (of R n U) := ⟨_, rfl, rfl⟩
  rw [hk, ← of_stabilize n (n + m) (Nat.le_add_right n m) U]
  refine k1Class_eq_mk_of ⟨X₁ × X₂, n + m, _⟩ ⟨Y₁ × X₂, n + m, _⟩ _ rfl _ ?_
  have e1 : c₁.reindex (finCongr (rfl : n = n)) = c₁ := by ext i; simp
  have e2 : ((c₁.prod b₂).reindex finSumFinEquiv).reindex (finCongr (rfl : n + m = n + m)) =
      (c₁.prod b₂).reindex finSumFinEquiv := by
    ext i <;> simp
  show (stabilize R n (n + m) (Nat.le_add_right n m) U : Matrix (Fin (n + m)) (Fin (n + m)) R) =
    toMatrix ((b₁.prod b₂).reindex finSumFinEquiv)
      (((c₁.prod b₂).reindex finSumFinEquiv).reindex (finCongr rfl))
      (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ X₂)).toLinearMap
  rw [e2, toMatrix_reindex]
  ext i j
  rw [stabilize_apply, hU, e1, Matrix.submatrix_apply]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd,
        dif_pos ⟨by simp, by simp⟩]
      simp [toMatrix, Module.Basis.prod_apply]
    | right j =>
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        dif_neg (fun h => absurd h.2 (by simp)),
        if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
      simp [toMatrix, Module.Basis.prod_apply]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        dif_neg (fun h => absurd h.1 (by simp)),
        if_neg (fun h => absurd (congrArg Fin.val h) (by simp; omega))]
      simp [toMatrix, Module.Basis.prod_apply]
    | right j =>
      rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd,
        dif_neg (fun h => absurd h.1 (by simp))]
      simp only [toMatrix, Module.Basis.prod_apply, Finsupp.single_apply, Fin.natAdd_inj,
        Matrix.of_apply, LinearEquiv.coe_coe, Sum.elim_inr, Function.comp_apply,
        LinearMap.inr_apply, LinearEquiv.prodCongr_apply, map_zero,
        LinearEquiv.refl_apply, Module.Basis.prod_repr_inr, Module.Basis.repr_self,
        eq_comm (a := i)]
      split_ifs <;> rfl

/-- The class in `K̄₁` of `P × id` in the product bases is the class of `P`. -/
theorem reducedClass_prod_fst (b₁ : Module.Basis ι₁ Rᵐᵒᵖ X₁)
    (c₁ : Module.Basis κ₁ Rᵐᵒᵖ Y₁) (b₂ : Module.Basis ι₂ Rᵐᵒᵖ X₂)
    (h₁ : Fintype.card ι₁ = Fintype.card κ₁) (P : X₁ ≃ₗ[Rᵐᵒᵖ] Y₁) :
    reducedClass (b₁.prod b₂) (c₁.prod b₂) (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ X₂)) =
      reducedClass b₁ c₁ P := by
  let α := Fintype.equivFin ι₁
  let γ : κ₁ ≃ Fin (Fintype.card ι₁) := (Fintype.equivFin κ₁).trans (finCongr h₁.symm)
  let β := Fintype.equivFin ι₂
  have e1 : (b₁.prod b₂).reindex ((α.sumCongr β).trans finSumFinEquiv) =
      ((b₁.reindex α).prod (b₂.reindex β)).reindex finSumFinEquiv := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [Module.Basis.prod_apply]
  have e2 : (c₁.prod b₂).reindex ((γ.sumCongr β).trans finSumFinEquiv) =
      ((c₁.reindex γ).prod (b₂.reindex β)).reindex finSumFinEquiv := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [Module.Basis.prod_apply]
  rw [reducedClass_eq_mk_k1Class (b₁.prod b₂) (c₁.prod b₂) _
    ((α.sumCongr β).trans finSumFinEquiv) ((γ.sumCongr β).trans finSumFinEquiv) rfl,
    reducedClass_eq_mk_k1Class b₁ c₁ P α γ rfl, e1, e2, k1Class_prodCongr_refl]

/-- The class in `K̄₁` of `id × T` in the product bases is the class of `T`. -/
theorem reducedClass_prod_snd (b₁ : Module.Basis ι₁ Rᵐᵒᵖ X₁)
    (b₂ : Module.Basis ι₂ Rᵐᵒᵖ X₂) (c₂ : Module.Basis κ₂ Rᵐᵒᵖ Y₂)
    (h₂ : Fintype.card ι₂ = Fintype.card κ₂) (T : X₂ ≃ₗ[Rᵐᵒᵖ] Y₂) :
    reducedClass (b₁.prod b₂) (b₁.prod c₂) ((LinearEquiv.refl Rᵐᵒᵖ X₁).prodCongr T) =
      reducedClass b₂ c₂ T := by
  have he : (LinearEquiv.refl Rᵐᵒᵖ X₁).prodCongr T = (LinearEquiv.prodComm Rᵐᵒᵖ X₁ X₂).trans
      ((T.prodCongr (LinearEquiv.refl Rᵐᵒᵖ X₁)).trans (LinearEquiv.prodComm Rᵐᵒᵖ Y₂ X₁)) :=
    LinearEquiv.ext fun _ => rfl
  have hc1 : Fintype.card (ι₁ ⊕ ι₂) = Fintype.card (ι₂ ⊕ ι₁) := by simp [add_comm]
  have hc2 : Fintype.card (ι₂ ⊕ ι₁) = Fintype.card (κ₂ ⊕ ι₁) := by simp [h₂]
  have hc3 : Fintype.card (κ₂ ⊕ ι₁) = Fintype.card (ι₁ ⊕ κ₂) := by simp [add_comm]
  rw [he, reducedClass_trans (b₁.prod b₂) (b₂.prod b₁) (b₁.prod c₂) _ _ hc1 (hc2.trans hc3),
    reducedClass_trans (b₂.prod b₁) (c₂.prod b₁) (b₁.prod c₂) _ _ hc2 hc3,
    reducedClass_eq_one_of_forall (b₁.prod b₂) (b₂.prod b₁)
      (LinearEquiv.prodComm Rᵐᵒᵖ X₁ X₂) (Equiv.sumComm ι₁ ι₂)
      (by rintro (i | i) <;> simp [Module.Basis.prod_apply]),
    reducedClass_eq_one_of_forall (c₂.prod b₁) (b₁.prod c₂)
      (LinearEquiv.prodComm Rᵐᵒᵖ Y₂ X₁) (Equiv.sumComm κ₂ ι₁)
      (by rintro (i | i) <;> simp [Module.Basis.prod_apply]),
    reducedClass_prod_fst b₂ c₂ b₁ h₂ T, one_mul, mul_one]

/-- The class in `K̄₁` of a block lower triangular linear equivalence of products,
`(x, y) ↦ (P x, C x + T y)`, is the product of the classes of the diagonal blocks `P`
and `T`. -/
theorem reducedClass_prod_lower (b₁ : Module.Basis ι₁ Rᵐᵒᵖ X₁) (b₂ : Module.Basis ι₂ Rᵐᵒᵖ X₂)
    (c₁ : Module.Basis κ₁ Rᵐᵒᵖ Y₁) (c₂ : Module.Basis κ₂ Rᵐᵒᵖ Y₂)
    (h₁ : Fintype.card ι₁ = Fintype.card κ₁) (h₂ : Fintype.card ι₂ = Fintype.card κ₂)
    (e : (X₁ × X₂) ≃ₗ[Rᵐᵒᵖ] (Y₁ × Y₂)) (P : X₁ ≃ₗ[Rᵐᵒᵖ] Y₁) (T : X₂ ≃ₗ[Rᵐᵒᵖ] Y₂)
    (hP : ∀ x y, (e (x, y)).1 = P x) (hT : ∀ y, e (0, y) = (0, T y)) :
    reducedClass (b₁.prod b₂) (c₁.prod c₂) e = reducedClass b₁ c₁ P * reducedClass b₂ c₂ T := by
  have hPT : P.prodCongr T = (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ X₂)).trans
      ((LinearEquiv.refl Rᵐᵒᵖ Y₁).prodCongr T) := LinearEquiv.ext fun _ => rfl
  have he : e = (e.trans (P.prodCongr T).symm).trans (P.prodCongr T) := by
    ext x <;> simp
  have hc : Fintype.card (ι₁ ⊕ ι₂) = Fintype.card (κ₁ ⊕ κ₂) := by simp [h₁, h₂]
  have hc' : Fintype.card (ι₁ ⊕ ι₂) = Fintype.card (κ₁ ⊕ ι₂) := by simp [h₁]
  have hc'' : Fintype.card (κ₁ ⊕ ι₂) = Fintype.card (κ₁ ⊕ κ₂) := by simp [h₂]
  have hu := reducedClass_prod_of_unipotent b₁ b₂ (e.trans (P.prodCongr T).symm)
    (fun x y => by simp [hP]) (fun y => by simp [hT])
  conv_lhs => rw [he]
  rw [reducedClass_trans (b₁.prod b₂) (b₁.prod b₂) (c₁.prod c₂) _ _ rfl hc, hu, one_mul, hPT,
    reducedClass_trans (b₁.prod b₂) (c₁.prod b₂) (c₁.prod c₂) _ _ hc' hc'',
    reducedClass_prod_fst b₁ c₁ b₂ h₁ P, reducedClass_prod_snd c₁ b₂ c₂ h₂ T]

end BasedModule

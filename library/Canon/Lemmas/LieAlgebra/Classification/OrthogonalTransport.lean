import Canon.Lemmas.LieAlgebra.Classification.CartanConnected
import Canon.Lemmas.LieAlgebra.Classification.SimpleOfBasis
import Canon.Lemmas.LieAlgebra.Classification.TraceForm
import Mathlib.Algebra.Lie.Basis.Prod
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# From the split models to the classical Lie algebras

The classical Lie algebras of types `B` and `D` have two forms in Mathlib: the split forms
`typeB`, `typeD`, in which the Cartan subalgebra is diagonal, and the Lie algebra `so` of the
skew-symmetric matrices. Over a field with a square root of `-1` in which `2` is invertible they
are isomorphic; this file records the isomorphisms onto `so (Fin m)`, and the form in which the
isomorphism theorem for Lie algebras with a basis is applied to the matrix models: a simple Lie
algebra with a basis whose matrix is that of a basis of a model with non-degenerate trace form
is isomorphic to the model.

## Main definitions

* `LieAlgebra.Orthogonal.soReindex`: `so ι R ≃ₗ⁅R⁆ so ι' R` along a bijection `ι ≃ ι'`.
* `LieAlgebra.Orthogonal.typeDEquivSo`, `LieAlgebra.Orthogonal.typeBEquivSo`: the split forms
  are isomorphic to `so`, given a square root of `-1`.

## Main results

* `LieAlgebra.Orthogonal.nonempty_typeD_lieEquiv_so`,
  `LieAlgebra.Orthogonal.nonempty_typeB_lieEquiv_so`: over an algebraically closed field,
  `typeD (Fin n) K ≃ₗ⁅K⁆ so (Fin (2 * n)) K` and `typeB (Fin n) K ≃ₗ⁅K⁆ so (Fin (2 * n + 1)) K`.
* `LieAlgebra.Basis.nonempty_lieEquiv_of_nondegenerate`: a simple Lie algebra with a basis is
  isomorphic to every Lie algebra with a basis of the same, indecomposable, matrix and a
  non-degenerate invariant form.
* `LieAlgebra.Basis.nonempty_lieEquiv_sl`, `…_sp`, `…_so_of_typeB`, `…_so_of_typeD`: the four
  classical families, given a basis of the model with the Cartan matrix of the family.
-/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (R : Type*) [CommRing R]

/-- The Lie algebras of skew-symmetric matrices on two index types in bijection are
isomorphic. -/
noncomputable def soReindex (e : ι ≃ ι') : so ι R ≃ₗ⁅R⁆ so ι' R :=
  LieEquiv.ofSubalgebras _ _ (Matrix.reindexAlgEquiv R R e).toLieEquiv <| by
    ext A
    suffices ((Matrix.reindexAlgEquiv R R e).symm A)ᵀ = -(Matrix.reindexAlgEquiv R R e).symm A ↔
        Aᵀ = -A by
      simpa [-LieSubalgebra.mem_map, LieSubalgebra.mem_map_submodule]
    rw [← (Matrix.reindexAlgEquiv R R e).injective.eq_iff, map_neg, AlgEquiv.apply_symm_apply]
    simp [Matrix.coe_reindexAlgEquiv]

/-- The matrix of `soReindex R e A` is the matrix of `A` with rows and columns reindexed along `e`.
-/
@[simp]
theorem soReindex_apply (e : ι ≃ ι') (A : so ι R) :
    (soReindex R e A : Matrix ι' ι' R) = Matrix.reindex e e (A : Matrix ι ι R) :=
  rfl

variable (l : Type*) [Fintype l] [DecidableEq l]

/-- The split form `typeD l R` is isomorphic to the Lie algebra of skew-symmetric matrices, if
`2` is invertible and `-1` is a square. -/
noncomputable def typeDEquivSo [Invertible (2 : R)] {i : R} (hi : i * i = -1) :
    typeD l R ≃ₗ⁅R⁆ so (l ⊕ l) R :=
  (typeDEquivSo' l R).trans (soIndefiniteEquiv l l R hi)

/-- The split form `typeB l R` is isomorphic to the Lie algebra of skew-symmetric matrices, if
`2` is invertible and `-1` is a square. -/
noncomputable def typeBEquivSo [Invertible (2 : R)] {i : R} (hi : i * i = -1) :
    typeB l R ≃ₗ⁅R⁆ so ((Unit ⊕ l) ⊕ l) R :=
  (typeBEquivSo' l R).trans (soIndefiniteEquiv (Unit ⊕ l) l R hi)

variable (K : Type*) [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field of characteristic not two, the split form of type `D`
of rank `n` is the Lie algebra of the skew-symmetric matrices of size `2 n`. -/
theorem nonempty_typeD_lieEquiv_so (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Nonempty (typeD (Fin n) K ≃ₗ⁅K⁆ so (Fin (2 * n)) K) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  have := invertibleOfNonzero h2
  exact ⟨(typeDEquivSo K (Fin n) hi.symm).trans
    (soReindex K (Fintype.equivFinOfCardEq (by simp [two_mul])))⟩

/-- Over an algebraically closed field of characteristic not two, the split form of type `B`
of rank `n` is the Lie algebra of the skew-symmetric matrices of size `2 n + 1`. -/
theorem nonempty_typeB_lieEquiv_so (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Nonempty (typeB (Fin n) K ≃ₗ⁅K⁆ so (Fin (2 * n + 1)) K) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  have := invertibleOfNonzero h2
  exact ⟨(typeBEquivSo K (Fin n) hi.symm).trans
    (soReindex K (Fintype.equivFinOfCardEq (by simp; omega)))⟩

end LieAlgebra.Orthogonal

namespace LieAlgebra.Basis

open LieAlgebra

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSimple K L]
  {ι : Type*} [Finite ι] {H : LieSubalgebra K L}

/-- **The isomorphism theorem for a model with an invariant form.** Over an algebraically
closed field of characteristic zero, a finite-dimensional simple Lie algebra with a basis is
isomorphic to every finite-dimensional Lie algebra that has a basis with the same matrix, up to
a bijection of the indices, if this matrix is indecomposable and the second Lie algebra carries
a non-degenerate invariant bilinear form. -/
theorem nonempty_lieEquiv_of_nondegenerate {L₂ : Type*} [LieRing L₂] [LieAlgebra K L₂]
    [FiniteDimensional K L₂] {ι₂ : Type*} [Finite ι₂] [Nonempty ι₂] {H₂ : LieSubalgebra K L₂}
    (b : Basis ι H) (b₂ : Basis ι₂ H₂) (e : ι ≃ ι₂) (hA : b.A.reindex e e = b₂.A)
    {Φ : LinearMap.BilinForm K L₂} (hΦ : Φ.Nondegenerate) (hinv : Φ.lieInvariant L₂)
    (hconn : ∀ (p : ι₂ → Prop) (i j : ι₂), p i → (∀ i j, p i → b₂.A j i ≠ 0 → p j) → p j) :
    Nonempty (L ≃ₗ⁅K⁆ L₂) := by
  have := Fintype.ofFinite ι₂
  have := b₂.isCartanSubalgebra
  have : LieAlgebra.IsSimple K L₂ := b₂.isSimple_of_nondegenerate hΦ hinv hconn
  exact ⟨equivOfReindex e b b₂ hA⟩

/-! ### The four classical families

Each statement takes a basis of the matrix model with the Cartan matrix of the family. -/

/-- A simple Lie algebra with a basis of type `A n` is isomorphic to `sl (n + 1)`, given a basis
of `sl (n + 1)` with the Cartan matrix `A n`. -/
theorem nonempty_lieEquiv_sl (b : Basis ι H) {n : ℕ} (e : ι ≃ Fin n)
    (h : b.A.reindex e e = CartanMatrix.A n) (hn : 1 ≤ n)
    {H₂ : LieSubalgebra K (SpecialLinear.sl (Fin (n + 1)) K)} (b₂ : Basis (Fin n) H₂)
    (hb₂ : b₂.A = CartanMatrix.A n) :
    Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin (n + 1)) K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine b.nonempty_lieEquiv_of_nondegenerate b₂ e (h.trans hb₂.symm)
    (LieSubalgebra.matrixTraceForm_nondegenerate_sl K (Fin (n + 1)) ?_)
    (LieSubalgebra.matrixTraceForm_lieInvariant _)
    fun p i j hi hstep => CartanMatrix.A_connected n p i j hi (hb₂ ▸ hstep)
  rw [Fintype.card_fin]
  exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)).isUnit

/-- A simple Lie algebra with a basis of type `C n` is isomorphic to `sp (2 n)`, given a basis
of `sp (2 n)` with the Cartan matrix `C n`. -/
theorem nonempty_lieEquiv_sp (b : Basis ι H) {n : ℕ} (e : ι ≃ Fin n)
    (h : b.A.reindex e e = CartanMatrix.C n) (hn : 1 ≤ n)
    {H₂ : LieSubalgebra K (Symplectic.sp (Fin n) K)} (b₂ : Basis (Fin n) H₂)
    (hb₂ : b₂.A = CartanMatrix.C n) :
    Nonempty (L ≃ₗ⁅K⁆ Symplectic.sp (Fin n) K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact b.nonempty_lieEquiv_of_nondegenerate b₂ e (h.trans hb₂.symm)
    (LieSubalgebra.matrixTraceForm_nondegenerate_sp K (Fin n) two_ne_zero.isUnit)
    (LieSubalgebra.matrixTraceForm_lieInvariant _)
    fun p i j hi hstep => CartanMatrix.C_connected n p i j hi (hb₂ ▸ hstep)

/-- A simple Lie algebra with a basis of type `B n` is isomorphic to `so (2 n + 1)`, given a
basis of the split form `typeB` with the Cartan matrix `B n`. -/
theorem nonempty_lieEquiv_so_of_typeB (b : Basis ι H) {n : ℕ} (e : ι ≃ Fin n)
    (h : b.A.reindex e e = CartanMatrix.B n) (hn : 1 ≤ n)
    {H₂ : LieSubalgebra K (Orthogonal.typeB (Fin n) K)} (b₂ : Basis (Fin n) H₂)
    (hb₂ : b₂.A = CartanMatrix.B n) :
    Nonempty (L ≃ₗ⁅K⁆ Orthogonal.so (Fin (2 * n + 1)) K) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f⟩ := b.nonempty_lieEquiv_of_nondegenerate b₂ e (h.trans hb₂.symm)
    (LieSubalgebra.matrixTraceForm_nondegenerate_typeB K (Fin n) two_ne_zero.isUnit)
    (LieSubalgebra.matrixTraceForm_lieInvariant _)
    fun p i j hi hstep => CartanMatrix.B_connected n p i j hi (hb₂ ▸ hstep)
  obtain ⟨f'⟩ := Orthogonal.nonempty_typeB_lieEquiv_so K two_ne_zero n
  exact ⟨f.trans f'⟩

/-- A simple Lie algebra with a basis of type `D n`, `3 ≤ n`, is isomorphic to `so (2 n)`, given
a basis of the split form `typeD` with the Cartan matrix `D n`. -/
theorem nonempty_lieEquiv_so_of_typeD (b : Basis ι H) {n : ℕ} (e : ι ≃ Fin n)
    (h : b.A.reindex e e = CartanMatrix.D n) (hn : 3 ≤ n)
    {H₂ : LieSubalgebra K (Orthogonal.typeD (Fin n) K)} (b₂ : Basis (Fin n) H₂)
    (hb₂ : b₂.A = CartanMatrix.D n) :
    Nonempty (L ≃ₗ⁅K⁆ Orthogonal.so (Fin (2 * n)) K) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f⟩ := b.nonempty_lieEquiv_of_nondegenerate b₂ e (h.trans hb₂.symm)
    (LieSubalgebra.matrixTraceForm_nondegenerate_typeD K (Fin n) two_ne_zero.isUnit)
    (LieSubalgebra.matrixTraceForm_lieInvariant _)
    fun p i j hi hstep => CartanMatrix.D_connected n hn p i j hi (hb₂ ▸ hstep)
  obtain ⟨f'⟩ := Orthogonal.nonempty_typeD_lieEquiv_so K two_ne_zero n
  exact ⟨f.trans f'⟩

end LieAlgebra.Basis

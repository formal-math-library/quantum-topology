/-
The relations `R T₁ T₂ = T₂ T₁ R` and the bialgebra that they present.
-/
import Canon.Lemmas.Hopf.FRT.Comatrix
import Mathlib.Data.Matrix.Basic

/-!
# The relations of Faddeev, Reshetikhin and Takhtajan

For a matrix `R` indexed by pairs of indices and a square matrix `X` over an algebra, the relation
`R X₁ X₂ = X₂ X₁ R` says `R * kr X = kr' X * R` for the two matrices `kr X` and `kr' X` of products
of two entries. It is kept by algebra homomorphisms, holds for the identity matrix, and holds for
the product of two matrices with commuting entries which satisfy it. So an algebra that is
universal for it carries the bialgebra structure with `Δ T i j = ∑ l, T i l ⊗ T l j`.
-/

open scoped TensorProduct

open Matrix

universe u v

namespace Bialgebra.FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The relation `R X₁ X₂ = X₂ X₁ R`, entry by entry. -/
def IsRTT (R : Matrix (ι × ι) (ι × ι) k) {B : Type v} [Semiring B] [Algebra k B]
    (X : Matrix ι ι B) : Prop :=
  ∀ i j m n : ι, ∑ a, ∑ b, R (i, j) (a, b) • (X a m * X b n) =
    ∑ a, ∑ b, R (a, b) (m, n) • (X j b * X i a)

/-- The algebra `A` with the matrix `T` is universal for the relation `R T₁ T₂ = T₂ T₁ R` among
algebras in the universe of `k`. -/
structure IsUniversal (R : Matrix (ι × ι) (ι × ι) k) {A : Type u} [Ring A] [Algebra k A]
    (T : Matrix ι ι A) : Prop where
  rel : IsRTT R T
  exists_hom : ∀ {B : Type u} [Ring B] [Algebra k B] (X : Matrix ι ι B), IsRTT R X →
    ∃ f : A →ₐ[k] B, ∀ i j, f (T i j) = X i j
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) = ⊤

variable {R : Matrix (ι × ι) (ι × ι) k}

omit [DecidableEq ι] in
/-- Two homomorphisms out of a universal algebra agree when they agree on the entries of `T`. -/
theorem IsUniversal.hom_ext {A : Type u} [Ring A] [Algebra k A] {T : Matrix ι ι A}
    (h : IsUniversal R T) {B : Type v} [Semiring B] [Algebra k B] {f g : A →ₐ[k] B}
    (hfg : ∀ i j, f (T i j) = g (T i j)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top h.adjoin_eq_top (by rintro _ ⟨p, rfl⟩; exact hfg p.1 p.2)

section Relation

variable {B : Type v} [Semiring B] [Algebra k B]

omit [DecidableEq ι] in
/-- An algebra homomorphism keeps the relation. -/
theorem IsRTT.map {C : Type*} [Semiring C] [Algebra k C] {X : Matrix ι ι B} (h : IsRTT R X)
    (f : B →ₐ[k] C) : IsRTT R (X.map f) := by
  intro i j m n
  simpa only [map_sum, map_smul, map_mul, Matrix.map_apply] using congrArg f (h i j m n)

/-- The matrix of the products `X a m * X b n`. -/
private def kr (X : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  of fun p q => X p.1 q.1 * X p.2 q.2

/-- The matrix of the products `X b n * X a m`. -/
private def kr' (X : Matrix ι ι B) : Matrix (ι × ι) (ι × ι) B :=
  of fun p q => X p.2 q.2 * X p.1 q.1

omit [DecidableEq ι] in
/-- The relation in the form of an equation between products of matrices. -/
private theorem isRTT_iff (X : Matrix ι ι B) :
    IsRTT R X ↔ R.map (algebraMap k B) * kr X = kr' X * R.map (algebraMap k B) := by
  constructor
  · intro h
    ext ⟨i, j⟩ ⟨m, n⟩
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, kr, kr', Algebra.smul_def,
      ← Algebra.commutes] using h i j m n
  · intro h i j m n
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, kr, kr', Algebra.smul_def,
      ← Algebra.commutes] using congrFun (congrFun h (i, j)) (m, n)

omit [DecidableEq ι] in
/-- The product of two solutions with commuting entries is a solution. -/
theorem IsRTT.mul {X Y : Matrix ι ι B} (hX : IsRTT R X) (hY : IsRTT R Y)
    (hXY : ∀ a b c d, Commute (X a b) (Y c d)) : IsRTT R (X * Y) := by
  rw [isRTT_iff] at hX hY ⊢
  have h1 : kr (X * Y) = kr X * kr Y := by
    ext p q
    simp only [kr, of_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (hXY _ _ _ _).symm.mul_mul_mul_comm _ _
  have h2 : kr' (X * Y) = kr' X * kr' Y := by
    ext p q
    simp only [kr', of_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (hXY _ _ _ _).symm.mul_mul_mul_comm _ _
  rw [h1, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, ← Matrix.mul_assoc, h2]

/-- The identity matrix is a solution. -/
theorem isRTT_one : IsRTT R (1 : Matrix ι ι B) := by
  have h1 : kr (1 : Matrix ι ι B) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kr, of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have h2 : kr' (1 : Matrix ι ι B) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kr', of_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [isRTT_iff, h1, h2, Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq ι] in
/-- A two-sided inverse of `R`, with both pairs of indices exchanged, has the same solutions. -/
theorem IsRTT.swap_inverse [DecidableEq ι] {S : Matrix (ι × ι) (ι × ι) k} {X : Matrix ι ι B}
    (h : IsRTT R X) (hRS : R * S = 1) (hSR : S * R = 1) :
    IsRTT (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) X := by
  rw [isRTT_iff] at h
  have h₁ : S.map (algebraMap k B) * kr' X = kr X * S.map (algebraMap k B) := by
    calc S.map (algebraMap k B) * kr' X
        = S.map (algebraMap k B) *
            (kr' X * R.map (algebraMap k B)) * S.map (algebraMap k B) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, hRS,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
      _ = kr X * S.map (algebraMap k B) := by
          rw [← h, ← Matrix.mul_assoc, ← Matrix.map_mul, hSR,
            Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  intro i j m n
  have e := congrFun (congrFun h₁ (j, i)) (n, m)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kr, kr', Matrix.map_apply, of_apply,
    ← Algebra.smul_def, ← Algebra.commutes] at e
  simp only [Matrix.reindex_apply, submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  rw [Finset.sum_comm, e, Finset.sum_comm]

end Relation

section Structure

variable {A : Type u} [Ring A] [Algebra k A] {T : Matrix ι ι A}

omit [DecidableEq ι] in
/-- Existence and uniqueness of the comultiplication and the counit of a universal algebra. -/
theorem IsUniversal.existsUnique_comul (h : IsUniversal R T) :
    ∃! Δ : A →ₐ[k] A ⊗[k] A, ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j := by
  have hrel := (h.rel.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)).mul
    (h.rel.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A))
    (fun a b c d => by simp [Commute, SemiconjBy])
  obtain ⟨f, hf⟩ := h.exists_hom _ hrel
  refine ⟨f, fun i j => ?_, fun g hg => h.hom_ext fun i j => ?_⟩
  · simpa [Matrix.mul_apply] using hf i j
  · rw [hg, hf]
    simp [Matrix.mul_apply]

/-- Existence and uniqueness of the counit of a universal algebra. -/
theorem IsUniversal.existsUnique_counit (h : IsUniversal R T) :
    ∃! ε : A →ₐ[k] k, ∀ i j, ε (T i j) = if i = j then 1 else 0 := by
  obtain ⟨f, hf⟩ := h.exists_hom (1 : Matrix ι ι k) isRTT_one
  exact ⟨f, fun i j => by simpa [Matrix.one_apply] using hf i j,
    fun g hg => h.hom_ext fun i j => by simp [hg, hf, Matrix.one_apply]⟩

/-- Homomorphisms with the matrix values on `T` satisfy the coalgebra axioms. -/
theorem IsUniversal.coalgebra_axioms (h : IsUniversal R T) (Δ : A →ₐ[k] A ⊗[k] A) (ε : A →ₐ[k] k)
    (hΔ : ∀ i j, Δ (T i j) = ∑ l, T i l ⊗ₜ[k] T l j)
    (hε : ∀ i j, ε (T i j) = if i = j then 1 else 0) :
    (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (AlgHom.id k A)).comp Δ) =
      (Algebra.TensorProduct.map (AlgHom.id k A) Δ).comp Δ ∧
    (Algebra.TensorProduct.map ε (AlgHom.id k A)).comp Δ =
      (Algebra.TensorProduct.lid k A).symm ∧
    (Algebra.TensorProduct.map (AlgHom.id k A) ε).comp Δ =
      (Algebra.TensorProduct.rid k k A).symm := by
  refine ⟨h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_, h.hom_ext fun i j => ?_⟩
  · simp only [AlgHom.comp_apply, hΔ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum]
    exact Finset.sum_comm
  · simp [hΔ, hε, TensorProduct.ite_tmul]
  · simp [hΔ, hε, TensorProduct.tmul_ite]

end Structure

end Bialgebra.FRT

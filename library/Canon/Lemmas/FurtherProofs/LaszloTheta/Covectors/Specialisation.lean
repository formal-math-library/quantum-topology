/-
General covectors: from the generic point to points.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Covectors.GenericPoint
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# General covectors

Linear maps `E i` on a finite-dimensional space and covectors `lam i` give the equations
`∑ s, lam i s • E i (v s) = 0` for families of vectors.  For general covectors in given subspaces
they have no solution but zero when no subspace has too small images under the `E i`: this holds at
the generic point, and finitely many elements of a field over an algebraically closed one
specialise together.

## Main results

* `LaszloTheta.exists_specialisation`: finitely many elements specialise.
* `LaszloTheta.exists_covectors`: general covectors.
-/

open Module

namespace LaszloTheta

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]

/-- Finitely many elements of an extension of an algebraically closed field lie in a subalgebra
with a homomorphism to the field. -/
theorem exists_specialisation {F : Set K} (hF : F.Finite) :
    ∃ A : Subalgebra k K, F ⊆ A ∧ Nonempty (A →ₐ[k] k) := by
  lift F to Finset K using hF
  have : Algebra.FiniteType k (Algebra.adjoin k (F : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset F)⟩
  refine ⟨Algebra.adjoin k F, Algebra.subset_adjoin, ?_⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Algebra.adjoin k (F : Set K))
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (Algebra.adjoin k (F : Set K) ⧸ m)
  have h := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
    (K := Algebra.adjoin k (F : Set K) ⧸ m)
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k _) h).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

section Matrices

variable {A : Subalgebra k K} (φ : A →ₐ[k] k)

/-- The value of a matrix with entries in a subalgebra under a homomorphism. -/
def valueMatrix {m n : Type*} (M : Matrix m n K) (hM : ∀ i j, M i j ∈ A) : Matrix m n k :=
  Matrix.of fun i j => φ ⟨M i j, hM i j⟩

omit [IsAlgClosed k] in
/-- Products of matrices specialise. -/
theorem valueMatrix_mul {m n o : Type*} [Fintype n] {M : Matrix m n K} {M' : Matrix n o K}
    {P : Matrix m o K} (hM : ∀ i j, M i j ∈ A) (hM' : ∀ i j, M' i j ∈ A) (hP : ∀ i j, P i j ∈ A)
    (h : M * M' = P) : valueMatrix φ M hM * valueMatrix φ M' hM' = valueMatrix φ P hP := by
  subst h
  ext i j
  simp only [Matrix.mul_apply, valueMatrix, Matrix.of_apply, ← map_mul, ← map_sum]
  congr 1
  ext1
  simp

omit [IsAlgClosed k] in
/-- The entries of constant matrices lie in every subalgebra. -/
theorem map_algebraMap_mem (A : Subalgebra k K) {m n : Type*} (M : Matrix m n k) (i : m) (j : n) :
    M.map (algebraMap k K) i j ∈ A :=
  A.algebraMap_mem _

omit [IsAlgClosed k] in
/-- Constant matrices specialise to themselves. -/
theorem valueMatrix_map {m n : Type*} (M : Matrix m n k) :
    valueMatrix φ (M.map (algebraMap k K)) (map_algebraMap_mem A M) = M := by
  ext i j
  exact φ.commutes (M i j)

end Matrices

variable {ι b e : Type*} [Finite ι] [Fintype b] [Finite e]

/-- Next to a subspace over the larger field there is one over the small field of the same
dimension whose images under given maps are no larger. -/
theorem exists_submodule_specialisation (E : ι → Matrix e b k) (S : Submodule K (b → K)) :
    ∃ S₀ : Submodule k (b → k), finrank k S₀ = finrank K S ∧
      ∀ i, finrank k (S₀.map (E i).mulVecLin) ≤ finrank K (S.map (constantMap K (E i))) := by
  classical
  let B := Module.finBasis K S
  let C := fun i => Module.finBasis K (S.map (constantMap K (E i)))
  let F : Matrix b (Fin (finrank K S)) K := Matrix.of fun x j => (B j : b → K) x
  have hF : ∀ r, F.mulVec r = ∑ j, r j • (B j : b → K) := fun r => by
    funext x
    simp [F, Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨g, hg⟩ := F.mulVecLin.exists_leftInverse_of_injective <|
    (LinearMap.ker_eq_bot').2 fun r hr => by
      have h : ∑ j, r j • B j = 0 := Subtype.ext (by simpa [hF] using hr)
      exact funext (Fintype.linearIndependent_iff.1 B.linearIndependent r h)
  let G : Matrix (Fin (finrank K S)) b K := LinearMap.toMatrix' g
  have hGF : G * F = (1 : Matrix _ _ k).map (algebraMap k K) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _), ← LinearMap.toMatrix'_id, ← hg,
      LinearMap.toMatrix'_comp]
    exact congrArg (G * ·) (LinearMap.toMatrix'_toLin' F).symm
  let H : ∀ i, Matrix e (Fin (finrank K (S.map (constantMap K (E i))))) K := fun i =>
    Matrix.of fun x j => (C i j : e → K) x
  let V : ∀ i, Matrix (Fin (finrank K (S.map (constantMap K (E i))))) (Fin (finrank K S)) K :=
    fun i => Matrix.of fun l j =>
      (C i).repr ⟨constantMap K (E i) (B j), Submodule.mem_map_of_mem (B j).2⟩ l
  have hHV : ∀ i, H i * V i = (E i).map (algebraMap k K) * F := fun i => by
    ext x j
    have h := congrArg (fun w : S.map (constantMap K (E i)) => (w : e → K) x) ((C i).sum_repr
      ⟨constantMap K (E i) (B j), Submodule.mem_map_of_mem (B j).2⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun l _ => mul_comm _ _).trans h
  obtain ⟨A, hA, ⟨φ⟩⟩ := exists_specialisation (k := k) (K := K)
    (F := (Set.range fun q : b × Fin _ => F q.1 q.2) ∪ (Set.range fun q : Fin _ × b => G q.1 q.2) ∪
      (⋃ i, Set.range fun q : e × Fin _ => H i q.1 q.2) ∪
      ⋃ i, Set.range fun q : Fin _ × Fin _ => V i q.1 q.2)
    ((((Set.finite_range _).union (Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _))
  have hFA : ∀ x j, F x j ∈ A := fun x j => hA (.inl (.inl (.inl ⟨(x, j), rfl⟩)))
  have hGA : ∀ j x, G j x ∈ A := fun j x => hA (.inl (.inl (.inr ⟨(j, x), rfl⟩)))
  have hHA : ∀ i x l, H i x l ∈ A := fun i x l =>
    hA (.inl (.inr (Set.mem_iUnion.2 ⟨i, (x, l), rfl⟩)))
  have hVA : ∀ i l j, V i l j ∈ A := fun i l j => hA (.inr (Set.mem_iUnion.2 ⟨i, (l, j), rfl⟩))
  set F₀ := valueMatrix φ F hFA
  have h1 : valueMatrix φ G hGA * F₀ = 1 :=
    (valueMatrix_mul φ hGA hFA (map_algebraMap_mem A 1) hGF).trans (valueMatrix_map φ 1)
  have hinj : Function.Injective F₀.mulVecLin := fun r r' h => by
    have h' := congrArg (valueMatrix φ G hGA).mulVec h
    simpa [Matrix.mulVec_mulVec, h1] using h'
  refine ⟨F₀.mulVecLin.range, ?_, fun i => ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · have h2 : valueMatrix φ (H i) (hHA i) * valueMatrix φ (V i) (hVA i) = E i * F₀ := by
      have hEF : ∀ x j, ((E i).map (algebraMap k K) * F) x j ∈ A := fun x j => by
        rw [← hHV, Matrix.mul_apply]
        exact A.sum_mem fun l _ => A.mul_mem (hHA i _ _) (hVA i _ _)
      rw [valueMatrix_mul φ (hHA i) (hVA i) hEF (hHV i),
        ← valueMatrix_mul φ (map_algebraMap_mem A (E i)) hFA hEF rfl, valueMatrix_map]
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul, ← h2, Matrix.mulVecLin_mul]
    refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
    exact (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fin_fun k)

end LaszloTheta

/-
A square presentation of the Alexander module of a closed braid along any surjective class.
-/
import Canon.Lemmas.Alexander.BraidExteriorTorsion.Presentation

/-!
# A square presentation along any surjective class

When no generator of a closed braid has the value `t`, the differential of a word of value `t`
takes the place of the redundant relator `q`.  The determinant `d` of the square presentation
then satisfies `d (t ^ a_q - 1) = (t - 1) A_qq`, `A_qq` the principal cofactor of the matrix of
the relators and `a_q` the exponent of the value of the generator `q`.

* `FloerLinks.Greene.exists_square_presentation_artinRelator_of_surjective`
-/

open Matrix LaurentPolynomial

namespace FloerLinks.Greene

variable {n : ℕ} {G : Type*} [Group G]

/-- Cramer's rule for a right-hand side with one entry. -/
theorem det_mul_apply_eq_of_mulVec_eq_single {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι R) {v : ι → R} {q : ι} {c : R}
    (h : B *ᵥ v = Pi.single q c) : B.det * v q = c * B.adjugate q q := by
  have h' := congrArg (B.adjugate *ᵥ ·) h
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at h'
  have := congrFun h' q
  rw [Pi.smul_apply, smul_eq_mul, mulVec_single] at this
  rw [this]
  simp [mul_comm]

/-- **A square presentation matrix along a surjective class.**  For every slot `q` the
determinant times `t ^ a_q - 1` is `t - 1` times the principal cofactor at `q`. -/
theorem exists_square_presentation_artinRelator_of_surjective
    (w : List (Fin (n + 1 - 1) × Bool))
    (e : PresentedGroup (Set.range (Braid.artinRelator w)) ≃* G) (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (q : Fin (n + 1)) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹],
      P.det * (T (φ (e (PresentedGroup.of q))).toAdd - 1) =
        (T 1 - 1) * (Alexander.multiMatrix (Braid.artinRelator w) (φ.comp (e.toMonoidHom.comp
          (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))).adjugate q q ∧
      Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
        (Fin (n + 1) → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) := by
  classical
  set π : FreeGroup (Fin (n + 1)) →* G :=
    e.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w))) with hπdef
  have hπ := Alexander.surjective_comp_presentedGroup_mk _ e
  have hker := Alexander.ker_comp_presentedGroup_mk _ e
  set χ := φ.comp π with hχdef
  have hχ : ∀ k, χ (Braid.artinRelator w k) = 1 :=
    Alexander.comp_relator_eq_one (Braid.artinRelator w) π φ hker
  obtain ⟨w₀, hw₀⟩ := (hφ.comp hπ) (Multiplicative.ofAdd 1)
  replace hw₀ : φ (π w₀) = Multiplicative.ofAdd 1 := hw₀
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹] :=
    Alexander.multiMatrix (Braid.artinRelator w) χ with hA
  -- the rows are dependent, with a unit at every row
  let l : Fin (n + 1) → ℤ[T;T⁻¹] := fun k => Alexander.multiRow χ (Braid.initialProd (n + 1)
    (n + 1)) k * -AddMonoidAlgebra.single (χ (FreeGroup.of k)).toAdd (1 : ℤ)
  have hl : Matrix.vecMul l A = 0 := by
    have hd : Matrix.vecMul l (Matrix.diagonal fun k : Fin (n + 1) =>
        (-AddMonoidAlgebra.single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ) : ℤ[T;T⁻¹])) =
        Alexander.multiRow χ (Braid.initialProd (n + 1) (n + 1)) := funext fun k => by
      rw [Matrix.vecMul_diagonal]
      simp only [l]
      rw [mul_assoc, neg_mul_neg, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def, mul_one]
    rw [hA, Burau.multiMatrix_artinRelator, ← Matrix.vecMul_vecMul, hd,
      Burau.multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ]
  have hlq : IsUnit (l q) :=
    ((Burau.multiRow_initialProd χ (n + 1) q).1 q.isLt).mul (Burau.isUnit_single_one _).neg
  have hspan := A.row_mem_span_of_vecMul_eq_zero hl q hlq
  -- in the place of the relator `q`, the differential of the word of value `t`
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹] :=
    A.updateRow q (Alexander.laurentRow χ w₀)
  have hBq : B q = Alexander.laurentRow χ w₀ := Matrix.updateRow_self
  have hBi : ∀ i, i ≠ q → B i = A i := fun i hi => Matrix.updateRow_ne hi
  have hrange : Alexander.relSubmodule (Braid.artinRelator w) π φ w₀ =
      LinearMap.range B.transpose.mulVecLin := by
    rw [Matrix.range_mulVecLin, Alexander.relSubmodule, Matrix.col_transpose]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_ | i, rfl⟩
      · exact Submodule.subset_span ⟨q, hBq⟩
      · show A i ∈ _
        by_cases hi : i = q
        · subst hi
          refine Submodule.span_mono ?_ hspan
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, hBi j hj⟩
        · exact Submodule.subset_span ⟨i, hBi i hi⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = q
      · subst hi
        exact Submodule.subset_span ⟨none, hBq.symm⟩
      · exact Submodule.subset_span ⟨some i, (hBi i hi).symm⟩
  refine ⟨B.transpose, ?_, ⟨(Alexander.Module.presentationEquiv (Braid.artinRelator w) π φ
      w₀ hπ hker hφ hw₀).trans (Submodule.quotEquivOfEq _ _ hrange)⟩⟩
  -- Cramer's rule on the values of the degree
  let v : Fin (n + 1) → ℤ[T;T⁻¹] := fun j => T (χ (FreeGroup.of j)).toAdd - 1
  have hBv : B *ᵥ v = Pi.single q (T 1 - 1) := funext fun i => by
    by_cases hi : i = q
    · subst hi
      rw [Matrix.mulVec, hBq, Pi.single_eq_same]
      refine (Alexander.sum_laurentRow_mul χ w₀).trans ?_
      rw [hχdef, MonoidHom.comp_apply, hw₀, toAdd_ofAdd]
    · rw [Matrix.mulVec, hBi i hi, Pi.single_eq_of_ne hi]
      refine (Alexander.sum_laurentRow_mul χ (Braid.artinRelator w i)).trans ?_
      rw [hχ, toAdd_one, T_zero, sub_self]
  have hadj : B.adjugate q q = A.adjugate q q := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
  rw [Matrix.det_transpose, ← hadj]
  have h := det_mul_apply_eq_of_mulVec_eq_single B hBv
  have hq : χ (FreeGroup.of q) = φ (e (PresentedGroup.of q)) := rfl
  simp only [v, hq] at h
  exact h

end FloerLinks.Greene

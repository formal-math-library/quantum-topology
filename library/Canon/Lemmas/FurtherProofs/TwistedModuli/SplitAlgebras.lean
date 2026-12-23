/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.CentralSimple.ReducedNorm
import Canon.Lemmas.ComplementaryLemmas.CentralSimple.SeparablyClosed
import Canon.Lemmas.FurtherProofs.CurveTorsor.Norms

/-!
# Central simple algebras over the function field of a curve

The reduced norm of a central division algebra of degree `n` is a form of degree `n` in `n ^ 2`
variables without zeros, so over the function field of a curve over an algebraically closed field
the degree is one.

## Main results

* `TwistedModuli.exists_algEquiv_matrix_of_isCurveField`: central simple algebras over the function
  field of a curve are algebras of matrices.
-/

open Module TensorProduct MvPolynomial CurveField CurveTorsor ComplementaryLemmas.CentralSimple

namespace TwistedModuli

/-- The determinant of a matrix of linear forms is a form. -/
theorem isHomogeneous_det_sum_smul {L ι : Type*} [Field L] [Fintype ι] {n : ℕ}
    (a : ι → Matrix (Fin n) (Fin n) L) :
    (∑ i, (X i : MvPolynomial ι L) • (a i).map (C (σ := ι))).det.IsHomogeneous n := by
  set A := ∑ i, (X i : MvPolynomial ι L) • (a i).map (C (σ := ι))
  have hA (i j) : (A i j).IsHomogeneous 1 := by
    simp only [A, Matrix.sum_apply]
    refine IsHomogeneous.sum _ _ _ fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
    exact isHomogeneous_C_mul_X _ _
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (C : L →+* MvPolynomial ι L)]
  refine IsHomogeneous.C_mul ?_ _
  simpa using IsHomogeneous.prod Finset.univ (fun i => A (σ i) i) (fun _ => 1) fun i _ => hA _ _

/-- A finite-dimensional central division algebra over the function field of a curve is the
field. -/
theorem algebraMap_surjective_of_isCurveField (k : Type*) {K D : Type*} [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [IsCurveField k K] [DivisionRing D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D] : Function.Surjective (algebraMap K D) := by
  have := isSimpleRing_baseChange K (AlgebraicClosure K) D
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure K)
    (AlgebraicClosure K ⊗[K] D)
  have hD : finrank K D = n ^ 2 := by
    rw [← finrank_baseChange (R := AlgebraicClosure K), e.toLinearEquiv.finrank_eq,
      finrank_matrix]
    simp [sq]
  have := isSimpleRing_baseChange K (FractionRing K) D
  have := isCentral_baseChange K (FractionRing K) D
  let b := finBasis K D
  obtain ⟨P, u, hP⟩ := exists_map_eq_det K (D := D) (n := n) (by rw [finrank_baseChange, hD]) b
  set L := AlgebraicClosure (FractionRing K)
  have hev (x : Fin (finrank K D) → K) :
      algebraMap K L (eval x P) = (u (1 ⊗ₜ ∑ i, x i • b i)).det := by
    have h1 : algebraMap K L (eval x P) =
        eval (fun i => algebraMap K L (x i)) (P.map (algebraMap K L)) := by
      rw [eval_map, ← eval₂_id (g := x), eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [h1, hP, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, tmul_sum,
      Matrix.smul_apply, smul_eq_mul, map_mul, eval_X, eval_C]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tmul_smul, ← algebraMap_smul L, map_smul, Matrix.smul_apply, smul_eq_mul]
  have h1 : finrank K D = 1 := by
    by_contra h
    have hn1 : 1 < n := by
      have := NeZero.pos n
      refine lt_of_le_of_ne this fun h1 => h ?_
      rw [hD, ← h1, one_pow]
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_eval_eq_zero k (F := P) (NeZero.pos n)
      (.of_map (algebraMap K L).injective (hP ▸ isHomogeneous_det_sum_smul _)) (by
        rw [Fintype.card_fin, hD, sq]
        exact lt_mul_of_one_lt_left (NeZero.pos n) hn1)
    have hd : ∑ i, x i • b i ≠ 0 := fun h0 => hx (funext fun i =>
      Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 i)
    have h2 := hev x
    rw [hx0, map_zero] at h2
    have h3 : IsUnit (u (1 ⊗ₜ ∑ i, x i • b i)) :=
      ((isUnit_iff_ne_zero.2 hd).map (Algebra.TensorProduct.includeRight : D →ₐ[K] L ⊗[K] D)).map u
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h3).ne_zero h2.symm
  intro d
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).1 h1 d
  exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

/-- **A central simple algebra over the function field of a curve is an algebra of matrices.** -/
theorem exists_algEquiv_matrix_of_isCurveField (k : Type*) (K A : Type*) [Field k] [IsAlgClosed k]
    [Field K] [Algebra k K] [IsCurveField k K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [IsSimpleRing A] [Algebra.IsCentral K A] :
    ∃ (n : ℕ) (_ : NeZero n), Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  have := IsArtinianRing.of_finite K A
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K A
  have : Algebra.IsCentral K D := by
    have := Algebra.IsCentral.of_algEquiv K _ _ e
    refine ⟨fun d hd => ?_⟩
    have h1 : Matrix.scalar (Fin n) d ∈ Subalgebra.center K (Matrix (Fin n) (Fin n) D) :=
      Subalgebra.mem_center_iff.2 fun M =>
        (Matrix.scalar_commute d (fun r => (Subalgebra.mem_center_iff.1 hd r).symm) M).symm
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff K).1 h1
    exact ⟨c, by simpa [Matrix.algebraMap_matrix_apply] using (congrFun (congrFun hc 0) 0).symm⟩
  exact ⟨n, hn, ⟨e.trans (.mapMatrix (.symm (.ofBijective (Algebra.ofId K D)
    ⟨(algebraMap K D).injective, algebraMap_surjective_of_isCurveField k⟩)))⟩⟩

end TwistedModuli

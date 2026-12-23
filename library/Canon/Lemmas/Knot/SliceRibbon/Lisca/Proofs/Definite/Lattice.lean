/-
A lattice spanning a negative definite intersection form up to finite index.
-/
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Manifold.Diagonalisation.Proofs.IntersectionForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lattices embedded in a diagonal intersection form

Integral classes of a closed oriented four-manifold whose Gram matrix is minus a positive
definite `A`, such that only torsion is orthogonal to all of them, make the intersection form
negative definite of the same rank.  If that form is diagonal then `A = M * Mᵀ` for a square
integral matrix `M`.

## Main results

* `Knot.SliceRibbon.Lisca.Definite.exists_mul_transpose_eq_of_classes`.
-/

open AlgebraicTopology Module Matrix BordismB

noncomputable section

namespace Knot.SliceRibbon.Lisca.Definite

/-- **Lattices in a negative definite form.**  Classes with Gram matrix `-A` spanning up to
finite index embed the lattice of `A` in the standard lattice of its rank, provided that negative
definite intersection forms of the manifold are diagonal. -/
theorem exists_mul_transpose_eq_of_classes (Z : ClosedOrientedManifold (2 + 2))
    (hDiag : ∀ Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ Z.carrier ℤ 2 ⧸
        Submodule.torsion ℤ (singularCohomologyB ℤ Z.carrier ℤ 2)),
      Z.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
        (∀ x, x ≠ 0 → Q x x < 0) →
          ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ Z.carrier ℤ 2 ⧸
              Submodule.torsion ℤ (singularCohomologyB ℤ Z.carrier ℤ 2))),
            ∀ i j, Q (b i) (b j) = if i = j then -1 else 0)
    {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hAs : A.IsSymm)
    (hA : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v) {z : singularChain Z.carrier (2 + 2)}
    (hz : Manifold.IsFundamentalCycle Z.orientation z)
    (E : Fin r → singularCocyclesB ℤ Z.carrier ℤ 2)
    (hE : ∀ i j, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 (E i).1 (E j).1) z = -A i j)
    (hspan : ∀ φ : singularCocyclesB ℤ Z.carrier ℤ 2,
      (∀ i, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 (E i).1) z = 0) →
        ∀ c : singularChain Z.carrier 2, singularChainBoundary Z.carrier 2 c = 0 →
          Finsupp.linearCombination ℤ φ.1 c = 0) :
    ∃ M : Matrix (Fin r) (Fin r) ℤ, M * Mᵀ = A := by
  classical
  set T := Submodule.torsion ℤ (singularCohomologyB ℤ Z.carrier ℤ 2)
  obtain ⟨Q, hQ, -⟩ := ClosedOrientedManifold.existsUnique_intersectionForm Z
  have := ClosedOrientedManifold.finite_cohomology_mod_torsion Z
  have := ClosedOrientedManifold.free_cohomology_mod_torsion Z
  -- the values of the form
  have hPD : ∀ (φ : singularCocyclesB ℤ Z.carrier ℤ 2) ψ,
      Q (T.mkQ (Submodule.Quotient.mk φ)) (T.mkQ ψ) =
        singularCohomologyB.kronecker ℤ Z.carrier ℤ 2 (Submodule.Quotient.mk φ)
          (Z.poincareDualMap (q := 2) (p := 2) ψ) := fun φ ψ =>
    LinearMap.congr_fun₂ (ClosedOrientedManifold.IsCupPairing.eq (k := 2) hQ
      (ClosedOrientedManifold.isCupPairing_kronecker_poincareDualMap Z)) _ ψ
  have hval : ∀ φ ψ : singularCocyclesB ℤ Z.carrier ℤ 2,
      Q (T.mkQ (Submodule.Quotient.mk φ)) (T.mkQ (Submodule.Quotient.mk ψ)) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 ψ.1) z :=
    fun φ ψ => (hPD φ _).trans
      ((ClosedOrientedManifold.isPoincareDual_poincareDualMap
        (Submodule.Quotient.mk ψ)).kronecker_eq_linearCombination φ hz)
  let x : Fin r → singularCohomologyB ℤ Z.carrier ℤ 2 ⧸ T :=
    fun i => T.mkQ (Submodule.Quotient.mk (E i))
  have hx : ∀ i j, Q (x i) (x j) = -A i j := fun i j => (hval _ _).trans (hE i j)
  -- only zero is orthogonal to the classes
  have hzero : ∀ y, (∀ i, Q y (x i) = 0) → y = 0 := by
    intro y hy
    obtain ⟨a, rfl⟩ := T.mkQ_surjective y
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    refine (ClosedOrientedManifold.intersectionForm_bijective hQ).1 (LinearMap.ext fun w => ?_)
    obtain ⟨ψ, rfl⟩ := T.mkQ_surjective w
    rw [hPD, map_zero, LinearMap.zero_apply]
    obtain ⟨c, hc, hcy⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ Z.carrier) 2
      (Z.poincareDualMap (q := 2) (p := 2) ψ)
    have hc0 : singularChainBoundary Z.carrier 2
        (singularChainLinearEquivFinsupp ℤ Z.carrier 2 c) = 0 := by
      have h1 := LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := Z.carrier) 1) c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      exact h1.trans (by rw [(isCycle_succ_iff ℤ (n := 1) c).1 hc, map_zero])
    rw [← hcy, ← (singularChainLinearEquivFinsupp ℤ Z.carrier 2).symm_apply_apply c]
    refine (kronecker_mk_cycleClass_symm φ _ hc0).trans (hspan φ (fun i => ?_) _ hc0)
    rw [← hval]
    exact hy i
  -- coordinates up to the determinant
  have hdet : A.det ≠ 0 := fun h => by
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    simpa [hAv] using hA v hv
  let e : (Fin r → ℤ) →ₗ[ℤ] singularCohomologyB ℤ Z.carrier ℤ 2 ⧸ T :=
    Fintype.linearCombination ℤ x
  have hQe : ∀ v j, Q (e v) (x j) = -(A *ᵥ v) j := fun v j => by
    simp only [e, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, hx, smul_eq_mul, mulVec, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hAs.apply j i]; ring
  let m : (singularCohomologyB ℤ Z.carrier ℤ 2 ⧸ T) →ₗ[ℤ] (Fin r → ℤ) :=
    (-A.adjugate).mulVecLin ∘ₗ LinearMap.pi fun j => LinearMap.flip Q (x j)
  have hm : ∀ y, A.det • y = e (m y) := fun y => by
    refine sub_eq_zero.1 (hzero _ fun j => ?_)
    have hmy : A *ᵥ m y = -A.det • fun j => Q y (x j) := by
      show A *ᵥ ((-A.adjugate) *ᵥ fun j => Q y (x j)) = _
      rw [mulVec_mulVec, Matrix.mul_neg, mul_adjugate, neg_mulVec, smul_mulVec,
        one_mulVec, neg_smul]
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hQe, hmy]
    simp
  have hminj : Function.Injective m := (injective_iff_map_eq_zero _).2 fun y hy => by
    have h := hm y
    rw [hy, map_zero] at h
    exact (smul_eq_zero.1 h).resolve_left hdet
  have hform : ∀ v, Q (e v) (e v) = -(v ⬝ᵥ A *ᵥ v) := fun v => by
    conv_lhs => arg 2; rw [show e v = ∑ i, v i • x i from Fintype.linearCombination_apply ..]
    simp only [map_sum, map_smul, hQe, smul_eq_mul, dotProduct, ← Finset.sum_neg_distrib,
      mul_neg]
  have heinj : Function.Injective e := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h0
    have h := hform v
    rw [hv, map_zero] at h
    linarith [hA v h0]
  have hneg : ∀ y, y ≠ 0 → Q y y < 0 := fun y hy => by
    have hmy : m y ≠ 0 := fun h => hy (hminj (h.trans (map_zero _).symm))
    have h := hform (m y)
    rw [← hm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
    nlinarith [hA _ hmy, mul_self_pos.2 hdet]
  -- the coordinates in the diagonal basis
  obtain ⟨n, b, hb⟩ := hDiag Q hQ hneg
  obtain rfl : n = r := by
    have h1 := LinearMap.finrank_le_finrank_of_injective heinj
    have h2 := LinearMap.finrank_le_finrank_of_injective hminj
    rw [finrank_eq_card_basis b, finrank_fin_fun, Fintype.card_fin] at h1 h2
    omega
  refine ⟨Matrix.of fun i k => b.repr (x i) k, Matrix.ext fun i j => ?_⟩
  have h := hx i j
  conv_lhs at h => rw [← b.sum_repr (x i), ← b.sum_repr (x j)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simp only [Matrix.mul_apply, transpose_apply, Matrix.of_apply]
  refine neg_injective (h ▸ ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end Knot.SliceRibbon.Lisca.Definite

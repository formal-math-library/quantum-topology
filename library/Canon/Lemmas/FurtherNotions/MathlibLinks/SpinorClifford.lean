/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.SpinorUniqueness
import Canon.Lemmas.VonNeumann.FiniteDimFactor
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Modules of spinors and Mathlib's Clifford algebra

The Clifford multiplication of a module of spinors is an action of the Clifford algebra of its
quadratic form, and it identifies the complexified Clifford algebra with all matrices.  So the
spinors are irreducible.

## Main results

* `FurtherNotions.SpinorClifford.finrank_cliffordAlgebra`: the dimension of a Clifford algebra.
* `FurtherNotions.SpinorClifford.adjoin_range_clifford`: Clifford multiplication generates all matrices.
* `FurtherNotions.SpinorClifford.exists_algEquiv`: the matrices are the complexified Clifford algebra.
-/

noncomputable section

open Matrix KTheory KTheory.Spinors TensorProduct

namespace FurtherNotions.SpinorClifford

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

variable (K V) in
/-- The exterior algebra of a space of dimension `n` has dimension `2 ^ n`. -/
theorem finrank_exteriorAlgebra :
    Module.finrank K (ExteriorAlgebra K V) = 2 ^ Module.finrank K V := by
  let b := Module.finBasis K V
  let B := (DirectSum.Decomposition.isInternal fun i : ℕ => ⋀[K]^i V).collectedBasis
    fun i => b.exteriorPower i
  let e : (Σ i : ℕ, Set.powersetCard (Fin (Module.finrank K V)) i) ≃
      Finset (Fin (Module.finrank K V)) :=
    { toFun := fun x => x.2.1
      invFun := fun s => ⟨s.card, s, rfl⟩
      left_inv := by
        rintro ⟨_, s, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  rw [Module.finrank_eq_card_basis (B.reindex e), Fintype.card_finset, Fintype.card_fin]

/-- The Clifford algebra of a form on a space of dimension `n` has dimension `2 ^ n`. -/
theorem finrank_cliffordAlgebra [Invertible (2 : K)] (Q : QuadraticForm K V) :
    Module.finrank K (CliffordAlgebra Q) = 2 ^ Module.finrank K V :=
  (CliffordAlgebra.equivExterior Q).finrank_eq.trans (finrank_exteriorAlgebra K V)

end Dimension

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- The form of a module of spinors is quadratic. -/
theorem exists_quadraticForm (S : SpinorModule G V q) :
    ∃ Q : QuadraticForm ℝ V, ∀ v, Q v = q v := by
  obtain ⟨e, he⟩ := exists_spinor_coordinates S
  refine ⟨(QuadraticMap.weightedSumSquares ℝ fun _ => (1 : ℝ)).comp e.toLinearMap, fun v => ?_⟩
  rw [← he, QuadraticMap.comp_apply, QuadraticMap.weightedSumSquares_apply]
  exact Finset.sum_congr rfl fun _ _ => one_smul ℝ _

/-- Only scalars commute with the Clifford multiplication of a module of spinors. -/
theorem exists_eq_smul_one (S : SpinorModule G V q)
    {X : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ} (hX : ∀ v, Commute X (S.clifford v)) :
    ∃ r : ℂ, X = r • 1 := by
  obtain ⟨e, he⟩ := exists_spinor_coordinates S
  obtain ⟨W, -, hW, hW', hc, -⟩ := exists_unitary_spinorModule_gamma S rfl e he
  obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := Wᴴ * X * W) fun u => by
    have h := hc (e.symm u)
    rw [e.apply_symm_apply] at h
    have h' : Wᴴ * S.clifford (e.symm u) = complexGamma S.m u * Wᴴ := by
      rw [← mul_one (Wᴴ * _), ← hW', ← mul_assoc, mul_assoc Wᴴ, h, ← mul_assoc, hW, one_mul]
    rw [Commute, SemiconjBy, mul_assoc, ← h, ← mul_assoc, mul_assoc Wᴴ, hX, ← mul_assoc, h',
      mul_assoc, mul_assoc, mul_assoc]
  refine ⟨r, ?_⟩
  have h : W * (Wᴴ * X * W) * Wᴴ = W * (r • 1) * Wᴴ := congrArg (fun Y => W * Y * Wᴴ) hr
  rwa [mul_assoc Wᴴ, ← mul_assoc W, hW', one_mul, mul_assoc, hW', mul_one, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hW'] at h

/-- **Spinors are irreducible.**  Clifford multiplication generates all matrices. -/
theorem adjoin_range_clifford (S : SpinorModule G V q) :
    Algebra.adjoin ℂ (Set.range S.clifford) = ⊤ := by
  let T := toEuclideanCLM (n := Fin (2 ^ S.m)) (𝕜 := ℂ)
  let A := StarAlgebra.adjoin ℂ (Set.range S.clifford)
  refine eq_top_iff.2 fun X _ => ?_
  have h : T X ∈ A.map T.toStarAlgHom :=
    VonNeumannAlgebra.mem_of_mem_centralizer_centralizer _ fun Y hY => by
      obtain ⟨r, hr⟩ := exists_eq_smul_one S (X := T.symm Y) fun v => by
        refine EquivLike.injective T ?_
        rw [map_mul, map_mul, T.apply_symm_apply]
        exact (hY _ ⟨_, StarAlgebra.subset_adjoin ℂ _ ⟨v, rfl⟩, rfl⟩).symm
      rw [← T.apply_symm_apply Y, hr, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one,
        one_mul]
  obtain ⟨X', hX', he⟩ := h
  obtain rfl := EquivLike.injective T he
  have hstar : star (Set.range S.clifford) = Set.range S.clifford := by
    ext Y
    refine ⟨fun ⟨v, hv⟩ => ⟨v, ?_⟩, fun ⟨v, hv⟩ => ⟨v, ?_⟩⟩
    · rw [← star_star Y, ← hv]
      exact (S.clifford_conjTranspose v).symm
    · rw [← hv]
      exact (S.clifford_conjTranspose v).symm
  have h' : X' ∈ A.toSubalgebra := hX'
  rwa [StarAlgebra.adjoin_toSubalgebra, hstar, Set.union_self] at h'

/-- **Spinors and the Clifford algebra.**  Clifford multiplication extends to an isomorphism of the
complexified Clifford algebra of the form with the matrices. -/
theorem exists_algEquiv (S : SpinorModule G V q) {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = q v) :
    ∃ e : ℂ ⊗[ℝ] CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ,
      ∀ v, e (1 ⊗ₜ CliffordAlgebra.ι Q v) = S.clifford v := by
  have := S.finiteDimensional
  let c : CliffordAlgebra Q →ₐ[ℝ] Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
    CliffordAlgebra.lift Q ⟨S.clifford, fun v => by
      rw [S.clifford_mul_self, hQ, IsScalarTower.algebraMap_apply ℝ ℂ,
        Algebra.algebraMap_eq_smul_one]
      rfl⟩
  let φ : ℂ ⊗[ℝ] CliffordAlgebra Q →ₐ[ℂ] Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ _) c fun r x => Algebra.commutes r (c x)
  have hφ : ∀ v, φ (1 ⊗ₜ CliffordAlgebra.ι Q v) = S.clifford v := fun v => by
    refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact CliffordAlgebra.lift_ι_apply _ _ _
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_clifford S]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, rfl⟩
    exact ⟨_, hφ v⟩
  have hdim : Module.finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra Q) =
      Module.finrank ℂ (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) := by
    rw [Module.finrank_baseChange, finrank_cliffordAlgebra, S.finrank_eq, Module.finrank_matrix]
    simp [pow_mul', sq]
  have : FiniteDimensional ℝ (CliffordAlgebra Q) := .of_finrank_pos (by
    rw [finrank_cliffordAlgebra]
    exact Nat.two_pow_pos _)
  exact ⟨AlgEquiv.ofBijective φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2
    hsurj, hsurj⟩, hφ⟩

end FurtherNotions.SpinorClifford

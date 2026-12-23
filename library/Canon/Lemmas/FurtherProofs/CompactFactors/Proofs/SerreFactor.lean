/-
Serre's algebra of an indecomposable datum as the Lie algebra of a compact group.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.SerreSimple
import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.Lie.Split.SmallModel
import Canon.Lemmas.FurtherProofs.PushPull.Factor
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Adapted
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.Algebra.Lie.Basis.Base

/-!
# The simple factor with a given Cartan matrix

The Lie algebra of a simply connected compact group may be given as Serre's algebra of an
indecomposable Cartan datum of finite type.  A maximal torus of the group then has simple roots with
this Cartan matrix, because Cartan subalgebras are conjugate.

## Main results

* `FurtherProofs.CompactFactors.exists_basis_toLieAlgebra`: the generators of Serre's algebra.
* `FurtherProofs.CompactFactors.exists_isFactorDecomposition`: the simple roots of the torus.
-/

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Canon.SerreAlgebra
open KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.CompactFactors

/-- **The generators of Serre's algebra** of a datum of finite type. -/
theorem exists_basis_toLieAlgebra {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) :
    ∃ (H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (B : LieAlgebra.Basis I H),
      ∀ i j, B.A i j = C.cartan j i := by
  have hs := isSerreFamily_gen (k := ℂ) (A := C.cartan)
  have hD := C.isFiniteType_toOther hC
  have hh : ∀ i, genH ℂ C.cartan i ≠ 0 := genH_ne_zero C.toOther ℂ
  have h2 : ∀ i, C.cartan i i = 2 := C.toOther.a_self
  refine ⟨LieSubalgebra.lieSpan ℂ _ (Set.range (genH ℂ C.cartan)),
    { A := C.cartan.transpose
      h := genH ℂ C.cartan
      e := genE ℂ C.cartan
      f := genF ℂ C.cartan
      cartan_eq_lieSpan := rfl
      span_ef := eq_top_iff.2 fun y _ => eq_top_of_genE_genF_mem C.cartan _
        (fun i => LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩))
        (fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)) y
      linInd := linearIndependent_genH (D := C.toOther) (k := ℂ) hD
      nondegen := Matrix.nondegenerate_iff_det_ne_zero.2 <| by
        rw [Matrix.det_transpose]
        exact hC.det_cartan_pos.ne'
      sl2 := fun i =>
        { h_ne_zero := hh i
          lie_e_f := hs.lie_E_F_self i
          lie_h_e_nsmul := by rw [hs.lie_H_E, h2, ofNat_zsmul]
          lie_h_f_nsmul := by rw [hs.lie_H_F, h2, ofNat_zsmul] }
      lie_h_h := hs.lie_H_H
      lie_h_e := fun i j => hs.lie_H_E j i
      lie_h_f := fun i j => (hs.lie_H_F j i).trans (neg_smul _ _).symm
      lie_e_f_ne := hs.lie_E_F_ne }, fun _ _ => rfl⟩

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [IsSimple ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The simple roots of a maximal torus**: if the Lie algebra of a simply connected compact group
is Serre's algebra of an indecomposable datum of finite type, then a maximal torus has simple roots
with the Cartan matrix of this datum. -/
theorem exists_isFactorDecomposition
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    {N : ℕ} {C : CartanDatum (Fin N)} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (ψ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ L) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base)
      (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e ∧ ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot a : H) ∈
          Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) := by
  classical
  obtain ⟨H₀, B₀, hB₀⟩ := exists_basis_toLieAlgebra hC
  obtain ⟨H₁, B₁, hB₁, -⟩ := B₀.exists_basis_of_lieEquiv ψ.symm
  have := B₁.isCartanSubalgebra
  obtain ⟨H, hH, hT, b₁, -, -, -, -, hint⟩ :=
    VerlindeRow.exists_isFactorDecomposition_unit G L φ hG
  obtain ⟨σ, hσ⟩ := exists_lieEquiv_map_cartan_eq H H₁
  let B := VerlindeVolume.basisMap B₁ σ hσ
  have hB : ∀ i j, B.A i j = C.cartan j i := fun i j => (congrFun₂ hB₁ i j).trans (hB₀ i j)
  let e := (Equiv.uniqueSigma fun _ : Unit => Fin N).trans B.baseSupportEquiv
  have hclosure : ∀ x ∈ AddSubmonoid.closure ((rootSystem H).coroot '' (b₁.support : Set H.root)),
      (2 * Real.pi * Complex.I : ℂ) • φ (x : H) ∈
        Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact hint a ha
    | zero => intro t; simp
    | add x y _ _ hx hy =>
      intro t
      have hxy : Commute (φ x) (φ y) := sub_eq_zero.1 <| by
        rw [← hG.map_lie, ← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero,
          map_zero]
      rw [AddMemClass.coe_add, map_add, smul_add, smul_add, Matrix.exp_add_of_commute _ _
        (((hxy.smul_left _).smul_right _).smul_left _ |>.smul_right _)]
      exact mul_mem (hx t) (hy t)
  refine ⟨H, hH, hT, B.base, e, ⟨fun _ => hC, fun _ => hI, fun _ i i' => ?_,
    fun j j' _ _ hne => (hne rfl).elim⟩, fun a _ => ?_⟩
  · have h := B.base.algebraMap_cartanMatrixIn_apply ℤ (B.baseSupportEquiv i')
      (B.baseSupportEquiv i)
    have h' := congrFun₂ B.cartanMatrix_base_eq (B.baseSupportEquiv i') (B.baseSupportEquiv i)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, hB] at h'
    rw [← h']
    exact h.symm
  · rcases b₁.coroot_mem_or_neg_mem a with h | h
    · exact hclosure _ h
    · intro t
      have := hclosure _ h (-t)
      simpa using this

end FurtherProofs.CompactFactors

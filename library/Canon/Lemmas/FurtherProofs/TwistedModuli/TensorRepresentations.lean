/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Equaliser
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorFactor
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Conjugation
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SpecialLinear

/-!
# Representations with a tensor factor

A special unitary representation that is conjugate to the tensor product of a family of matrices of
determinant one and another representation is the tensor product of two representations.

## Main results

* `UnitaryBundles.exists_mul_eq_mul`: conjugate families of special unitary matrices.
* `TwistedModuli.exists_mk_combine_eq`: **the tensor factor is a representation**.
-/

open Matrix HopfAlgebra FlatConnection FurtherTheory.Faithful
open scoped Kronecker

namespace UnitaryBundles

attribute [local instance] compactSpace_su isTopologicalGroup_su

/-- Special unitary matrices that are conjugate are conjugate by a unitary matrix. -/
theorem exists_mul_eq_mul {N : ℕ} {κ : Type*} {x y : κ → specialUnitaryGroup (Fin N) ℂ}
    {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.det = 1) (h : ∀ i, K * (x i).1 = (y i).1 * K) :
    ∃ V, ∀ i, V * x i = y i * V := by
  obtain _ | N := N
  · exact ⟨1, fun i => Subsingleton.elim _ _⟩
  let Φ := ((Units.coeHom (WithConv (SpecialLinearFunctions ℂ (N + 1) →ₐ[ℂ] ℂ))).comp
    (MulEquiv.ofBijective _ SatakeTheory.DerivedFoundations.bijective_matrixOfPoint).symm.toMonoidHom)
  refine isComplexification_unitaryPoint.exists_mul_eq_mul (fun u v huv => ?_) (g := Φ ⟨K, hK⟩)
    fun i => ?_
  · ext a b
    rw [← unitaryPoint_entry, huv, unitaryPoint_entry]
  · exact (map_mul Φ _ _).symm.trans ((congrArg Φ (Subtype.ext (h i))).trans (map_mul Φ _ _))

end UnitaryBundles

namespace TwistedModuli

/-- Renumbering the rows and columns of a unitary matrix gives a unitary matrix. -/
theorem submatrix_mem_unitaryGroup {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [DecidableEq κ'] {V : Matrix κ κ ℂ} (hV : V ∈ unitaryGroup κ ℂ) (e : κ' ≃ κ) :
    V.submatrix e e ∈ unitaryGroup κ' ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.1 hV, submatrix_one_equiv]

variable {g n r L : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {ζ' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {w : Subgroup.center (specialUnitaryGroup (Fin L) ℂ)} {e : Fin n × Fin r ≃ Fin L}

/-- A representation with a tensor factor is a tensor product of representations. -/
theorem exists_mk_combine_eq [NeZero r] (hz : kroneckerHom e (ζ, ζ') = w)
    {σ : centralHolonomyVariety g _ ζ'} {τ : centralHolonomyVariety g _ w}
    {k : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ} (hk : k.det = 1)
    {R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hR : ∀ x, (R x).det = 1)
    (h : ∀ x, (τ.1 (some x)).1.submatrix e e * k = k * R x ⊗ₖ (σ.1 (some x)).1) :
    ∃ (c : Matrix (Fin n) (Fin n) ℂ) (ρ : centralHolonomyVariety g _ ζ), c.det = 1 ∧
      (∀ x, (ρ.1 (some x)).1 = c * R x * c⁻¹) ∧
        (Quotient.mk'' τ : MulAction.orbitRel.Quotient (ConjAct (specialUnitaryGroup (Fin L) ℂ))
          (centralHolonomyVariety g _ w)) = Quotient.mk'' (combine hz σ ρ) := by
  obtain ⟨c, hc, hcR⟩ := exists_conj_mem_unitaryGroup (hk ▸ isUnit_one)
    (fun x => submatrix_mem_unitaryGroup (τ.1 (some x)).2.1 e) h
  have hcu : IsUnit c.det := hc ▸ isUnit_one
  let ω (o : Option (Fin g × Fin 2)) : specialUnitaryGroup (Fin n) ℂ := o.elim ζ fun x =>
    ⟨c * R x * c⁻¹, mem_specialUnitaryGroup_iff.2 ⟨hcR x, by
      rw [det_mul, det_mul, det_nonsing_inv, hc, one_mul, Ring.inverse_one, mul_one, hR]⟩⟩
  obtain ⟨K, hK, key⟩ : ∃ K : Matrix (Fin n × Fin r) (Fin n × Fin r) ℂ, K.det = 1 ∧
      ∀ x, K * (ω (some x)).1 ⊗ₖ (σ.1 (some x)).1 = (τ.1 (some x)).1.submatrix e e * K := by
    refine ⟨k * c⁻¹ ⊗ₖ 1, ?_, fun x => ?_⟩
    · rw [det_mul, hk, one_mul, det_kronecker, det_nonsing_inv, hc, Ring.inverse_one, one_pow,
        det_one, one_pow, one_mul]
    · rw [← mul_assoc, h, mul_assoc, mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul,
        mul_one, show (ω (some x)).1 = c * (R x * c⁻¹) from mul_assoc _ _ _,
        nonsing_inv_mul_cancel_left _ _ hcu]
  obtain ⟨V, hV⟩ := UnitaryBundles.exists_mul_eq_mul (K := reindex e e K)
    (x := fun x => kroneckerHom e (ω (some x), σ.1 (some x))) (y := fun x => τ.1 (some x))
    ((det_reindex_self _ _).trans hK) fun x => by
      have h1 := congrArg (fun M => M.submatrix e.symm e.symm) (key x)
      rw [← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm,
        submatrix_submatrix, e.self_comp_symm, submatrix_id_id] at h1
      exact h1
  obtain ⟨τ', hτ, hτ'⟩ := exists_mk_eq τ (M := fun x => (kroneckerHom e (ω x, σ.1 x)).1) V.2.1
    fun x => by
      obtain _ | x := x
      · have h1 : τ.1 none = kroneckerHom e (ω none, σ.1 none) := by
          rw [τ.2.2, σ.2.2]
          exact hz.symm
        rw [← h1, τ.2.2]
        exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 w.2 V)).symm
      · exact (congrArg Subtype.val (hV x)).symm
  obtain ⟨ρ, hρ, rfl⟩ := exists_combine_eq hz (σ := σ) (τ := τ') (ρ := ω)
    fun x => Subtype.ext (hτ' x)
  exact ⟨c, ρ, hc, fun x => congrArg Subtype.val (congrFun hρ (some x)), hτ⟩

end TwistedModuli

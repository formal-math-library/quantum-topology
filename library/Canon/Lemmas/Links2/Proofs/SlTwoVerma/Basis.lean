/-
The generic Verma module and the Verma module of quantum sl(2).
-/
import Canon.Lemmas.BraidRep.GenericVerma.Action
import Canon.Published2.SlTwoVerma.Basis
import Canon.Published2.SlTwoVerma.RaiseCoeff

/-!
# The standard basis of a Verma module

The generic Verma module of the proofs has a basis `v_j` on which `E` acts with coefficient one.
When no coefficient of `F` vanishes, the proofs use the basis of the vectors `F^j v_0` as well.
This is the standard basis of the official Verma module, and `E` acts on it by the official scalars.
When a coefficient of `F` vanishes, the two modules are not isomorphic.

## Main results

* `Published2.Links.SlTwoVerma.exists_equiv_basis`: the two modules with their bases.
* `Published2.Links.SlTwoVerma.exists_equiv_iff`: exactly when the two modules are isomorphic.
* `Published2.Links.SlTwoVerma.raiseCoeff_eq`: the scalars of `E`.
-/

open QuantumGroup

namespace Published2.Links.SlTwoVerma

variable {k : Type*} [Field k] {q s : kˣ}

/-- For all `q`, `s` and `j` the scalar of the proofs by which `E` maps `F^j v_0` to `F^(j-1) v_0`
is the official one. -/
theorem raiseCoeff_eq (q s : kˣ) (j : ℕ) :
    GenericVerma.raiseCoeff q s j = SlTwoVerma.raiseCoeff q s j := by
  rcases j with _ | j
  · rw [GenericVerma.raiseCoeff_zero, SlTwoVerma.raiseCoeff]
    simp [QuantumGroup.qInt]
  · rw [GenericVerma.raiseCoeff_succ, GenericVerma.lowerCoeff, SlTwoVerma.raiseCoeff]
    congr 5 <;> push_cast <;> ring_nf

/-- **The standard basis.**  When no coefficient of `F` vanishes, the official Verma module is
isomorphic to the generic Verma module of the proofs, and the isomorphism takes the standard basis
to the basis of the proofs. -/
theorem exists_equiv_basis (hs : ∀ j, GenericVerma.lowerCoeff q s j ≠ 0) :
    ∃ e : SlTwoVerma.VermaModule q s ≃ₗ[k] (ℕ →₀ k),
      (∀ u m, e (u • m) = GenericVerma.rep q s u (e m)) ∧
        ∀ j, e (SlTwoVerma.basis q s j) = GenericVerma.vermaBasis hs j := by
  let _ : Module (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
    Module.compHom _ (GenericVerma.rep q s).toRingHom
  have hU (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (x : ℕ →₀ k) :
    u • x = GenericVerma.rep q s u x := rfl
  have : IsScalarTower k (Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) (ℕ →₀ k) :=
    ⟨fun c u x => by rw [hU, hU, map_smul]; rfl⟩
  obtain ⟨f, hf⟩ := SlTwoVerma.exists_hom q s (v := GenericVerma.vermaBasis hs 0)
    (by rw [hU, GenericVerma.vermaBasis_zero, GenericVerma.rep_E_single_zero])
    (by rw [hU, GenericVerma.rep_K_vermaBasis, mul_zero, pow_zero, mul_one])
  have h (j : ℕ) : f (SlTwoVerma.basis q s j) = GenericVerma.vermaBasis hs j := by
    rw [SlTwoVerma.basis, Module.Basis.mk_apply, map_smul, hf, hU, map_pow,
      GenericVerma.rep_F_pow_vermaBasis, zero_add]
  have he : ((SlTwoVerma.basis q s).equiv (GenericVerma.vermaBasis hs) (Equiv.refl ℕ)).toLinearMap =
      f.restrictScalars k := (SlTwoVerma.basis q s).ext fun j => by simp [h]
  refine ⟨(SlTwoVerma.basis q s).equiv (GenericVerma.vermaBasis hs) (Equiv.refl ℕ), fun u m => ?_,
    fun j => by simp⟩
  have he' (m) := LinearMap.congr_fun he m
  exact (he' _).trans ((map_smul f u m).trans (congrArg _ (he' m).symm))

/-- The operator `F` is injective on the official Verma module. -/
theorem eq_zero_of_F_smul_eq_zero {x : SlTwoVerma.VermaModule q s}
    (h : Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • x = 0) : x = 0 := by
  let b := SlTwoVerma.basis q s
  let G := b.constr k fun j => if j = 0 then 0 else b (j - 1)
  have hF : G ∘ₗ Algebra.lsmul k k (SlTwoVerma.VermaModule q s)
      (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0) = LinearMap.id := b.ext fun j => by
    have hj : Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0 • b j = b (j + 1) := by
      simp [b, SlTwoVerma.basis, smul_smul, pow_succ']
    simp [G, hj, b.constr_basis]
  exact (LinearMap.congr_fun hF x).symm.trans ((congrArg G h).trans (map_zero G))

/-- **When the two modules agree.**  The official Verma module is isomorphic to the generic Verma
module of the proofs if and only if no coefficient of `F` vanishes. -/
theorem exists_equiv_iff :
    (∃ e : SlTwoVerma.VermaModule q s ≃ₗ[k] (ℕ →₀ k),
      ∀ u m, e (u • m) = GenericVerma.rep q s u (e m)) ↔
        ∀ j, GenericVerma.lowerCoeff q s j ≠ 0 := by
  refine ⟨fun ⟨e, he⟩ j hj => ?_, fun hs => (exists_equiv_basis hs).imp fun _ h => h.1⟩
  have h := he (Uq.F k q _ 0) (e.symm (Finsupp.single j 1))
  rw [e.apply_symm_apply, GenericVerma.rep_F_single, hj, zero_smul,
    map_eq_zero_iff e e.injective] at h
  simpa using eq_zero_of_F_smul_eq_zero h

end Published2.Links.SlTwoVerma

/-
The invariants of a representation of the restricted quantum group: the vectors on which it acts
through the counit, and the highest weight vectors of weight zero.
-/
import Canon.Agreement.Hopf.FirstFormula
import Canon.Lemmas.Tilting.General.Invariants
import Canon.Lemmas.QuantumGroup.RestrictedVermaRankOne

/-!
# The invariants of a representation of the restricted quantum group

Let `U` be the restricted quantum group of a Cartan datum at a unit `ζ` of a field of
characteristic zero, with the root lattice for its torus.  `RefAgreement.Hopf.invariants` are the
vectors of a representation of a bialgebra on which it acts through its counit;
`QuantumGroup.RestrictedUq.invariants` are the vectors of weight `0` of a representation of `U`
that the divided powers `E_i^(r)`, `r ≠ 0`, kill.

* `restrictedUqInvariants_eq`: for a finite-dimensional representation and a Cartan datum of
  finite type the two submodules are equal.
* `invariants_eq_inf`: for every representation, the former are those of the latter that the
  divided powers `F_i^(r)`, `r ≠ 0`, kill as well.
* `vector_mem_and_notMem`: for an infinite-dimensional representation the two can differ: the
  highest weight vector of the Verma module of highest weight `0` of quantum `sl₂` lies in the
  second and not in the first.
-/

namespace Published.Links.RestrictedInvariants

open QuantumGroup

section Field

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- For every representation of the restricted quantum group, the vectors on which it acts through
the counit (`RefAgreement.Hopf.invariants`) are the vectors of weight `0` killed by all `E_i^(r)`,
`r ≠ 0` (`QuantumGroup.RestrictedUq.invariants`), that all `F_i^(r)`, `r ≠ 0`, kill as well. -/
theorem invariants_eq_inf :
    RefAgreement.Hopf.invariants ρ = QuantumGroup.RestrictedUq.invariants ρ ⊓
      ⨅ (i : I) (r : ℕ) (_ : r ≠ 0),
        LinearMap.ker (ρ (RestrictedUq.F (RootDatum.rootLattice C) k ζ i r)) := by
  refine le_antisymm (fun v hv => ?_) fun v hv a => ?_
  · refine Submodule.mem_inf.2 ⟨RestrictedUq.mem_invariants_of_forall_apply_eq hv, ?_⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro i r hr
    rw [hv, RestrictedUq.counit_F, if_neg hr, zero_smul]
  · obtain ⟨h1, hF⟩ := Submodule.mem_inf.1 hv
    obtain ⟨h0, hE⟩ := Submodule.mem_inf.1 h1
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hE hF
    have ha : a ∈ Algebra.adjoin k _ :=
      (RestrictedUq.adjoin_generators (RootDatum.rootLattice C) k ζ).symm ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩
      · dsimp only
        rw [RestrictedUq.counit_E]
        split_ifs with hr
        · rw [hr, RestrictedUq.E_zero, map_one, Module.End.one_apply, one_smul]
        · rw [hE i r hr, zero_smul]
      · dsimp only
        rw [RestrictedUq.counit_F]
        split_ifs with hr
        · rw [hr, RestrictedUq.F_zero, map_one, Module.End.one_apply, one_smul]
        · rw [hF i r hr, zero_smul]
      · rw [RestrictedUq.K_apply_of_mem_weightSpace h0, RestrictedUq.counit_K,
          CartanDatum.weight_zero, AddMonoidHom.zero_apply, zpow_zero, Units.val_one]
    | algebraMap c =>
      rw [AlgHom.commutes, Bialgebra.counit_algebraMap, Module.algebraMap_end_apply]
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
    | mul a b _ _ ha hb =>
      rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, Bialgebra.counit_mul,
        mul_comm]

/-- The invariants of a finite-dimensional representation of the restricted quantum group of a
Cartan datum of finite type, two definitions: the vectors of weight `0` killed by all divided
powers `E_i^(r)`, `r ≠ 0` (`QuantumGroup.RestrictedUq.invariants`), are the vectors on which the
algebra acts through its counit (`RefAgreement.Hopf.invariants`). -/
theorem restrictedUqInvariants_eq [Fintype I] [Module.Finite k V] (hC : C.IsFiniteType) :
    QuantumGroup.RestrictedUq.invariants ρ = RefAgreement.Hopf.invariants ρ :=
  le_antisymm (fun _ hv => RestrictedUq.apply_eq_counit_smul_of_mem_invariants hC hv)
    fun _ hv => RestrictedUq.mem_invariants_of_forall_apply_eq hv

end Field

section Verma

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- The Verma module of highest weight `0` of quantum `sl₂` at the generic parameter, as a
representation. -/
noncomputable def vermaRep :
    RestrictedUq (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ)
        (RestrictedUq.VermaModule C (RatFunc ℚ) (genericParameter ℚ) 0) :=
  Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _

/-- The two notions of invariants can differ on infinite-dimensional representations: for quantum
`sl₂` at the generic parameter, the highest weight vector of the Verma module of highest weight
`0` is in `QuantumGroup.RestrictedUq.invariants` and not in `RefAgreement.Hopf.invariants`, because
`F` does not kill it. -/
theorem vector_mem_and_notMem :
    RestrictedUq.VermaModule.vector C (RatFunc ℚ) (genericParameter ℚ) 0 ∈
        QuantumGroup.RestrictedUq.invariants (vermaRep C) ∧
      RestrictedUq.VermaModule.vector C (RatFunc ℚ) (genericParameter ℚ) 0 ∉
        RefAgreement.Hopf.invariants (vermaRep C) := by
  constructor
  · refine Submodule.mem_inf.2 ⟨RestrictedUq.VermaModule.vector_mem_weightSpace C _ _ 0, ?_⟩
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun i r hr => RestrictedUq.VermaModule.E_smul_vector C _ _ 0 i hr
  · intro h
    refine RestrictedUq.VermaModule.F_smul_vector_ne_zero C 0 1 ?_
    have h1 := h (RestrictedUq.F (RootDatum.rootLattice C) (RatFunc ℚ) (genericParameter ℚ)
      default 1)
    rwa [RestrictedUq.counit_F, if_neg one_ne_zero, zero_smul] at h1

end Verma

end Published.Links.RestrictedInvariants

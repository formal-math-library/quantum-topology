/-
Functionals on a tensor product of two Weyl modules at the parameter one.
-/
import Canon.Lemmas.FurtherTheory.TiltingField.CoinvariantDual
import Canon.Lemmas.FurtherTheory.TiltingField.TensorGeneration
import Canon.Lemmas.FurtherTheory.TiltingRibbon.TypeOneTensor
import Canon.Lemmas.FurtherTheory.TiltingRibbon.WeylUniversal
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Functionals on a tensor product of two Weyl modules

At the parameter `1` the elements `K_i` act as the identity on modules of type 1.  So a linear map
`h : V → W*` that commutes with the divided powers `F_i^(r)` gives a functional `v ⊗ w ↦ h v w` that
vanishes on their images, `r ≠ 0`.  By the universal property of the Weyl module `W(x)` there is
such a map `W(x) → W(y)*` with any value at the highest weight vector that the `F_i^(r)`, `r > x i`,
kill.

## Main results

* `FurtherTheory.TiltingField.contractLeft_comp_tensorAction_F`: the functional of `h`.
* `FurtherTheory.TiltingField.card_le_finrank_coinvariantDual`: a lower bound for the number of
  functionals on `W(x) ⊗ W(y)` that vanish on the images of the `F_i^(r)`, `r ≠ 0`.
-/

namespace FurtherTheory.TiltingField

open QuantumGroup Tilting TensorProduct

variable {I : Type*} {C : CartanDatum I}

section Trivial

variable {B : Type*} [CommRing B] {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W]
  [Module B W] {ρ : RestrictedUq (RootDatum.rootLattice C) B 1 →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B 1 →ₐ[B] Module.End B W}

/-- At the parameter `1` the element `K_i` acts as the identity on a representation of type 1. -/
theorem apply_K_root_eq_one (hρ : RestrictedUq.IsTypeOne ρ) (i : I) :
    ρ (RestrictedUq.K (RootDatum.rootLattice C) B 1 ((RootDatum.rootLattice C).root i)) = 1 := by
  refine LinearMap.ext fun v => ?_
  have h : ⨆ μ, RestrictedUq.weightSpace ρ μ ≤ LinearMap.ker
      (ρ (RestrictedUq.K (RootDatum.rootLattice C) B 1 ((RootDatum.rootLattice C).root i)) - 1) :=
    iSup_le fun μ v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, (hv i).1, one_pow, one_zpow, Units.val_one,
        one_smul, Module.End.one_apply, sub_self]
  have h1 := h (hρ ▸ Submodule.mem_top : v ∈ _)
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h1

/-- At the parameter `1` the element `K_i⁻¹` acts as the identity on a representation of type 1. -/
theorem apply_K_neg_root_eq_one (hρ : RestrictedUq.IsTypeOne ρ) (i : I) :
    ρ (RestrictedUq.K (RootDatum.rootLattice C) B 1 (-(RootDatum.rootLattice C).root i)) = 1 := by
  have h := congrArg ρ (RestrictedUq.K_neg_mul_K (RootDatum.rootLattice C) B 1
    ((RootDatum.rootLattice C).root i))
  rwa [map_mul, apply_K_root_eq_one hρ, mul_one, map_one] at h

variable [Fintype I] (hC : C.IsFiniteType)

/-- Let `h : V → W*` be a linear map between representations of type 1 at the parameter `1` that
commutes with the `F_i^(r)`.  Then the functional `v ⊗ w ↦ h v w` vanishes on the images of the
`F_i^(r)`, `r ≠ 0`. -/
theorem contractLeft_comp_tensorAction_F (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) {h : V →ₗ[B] Module.Dual B W}
    (hh : letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B 1 hC
      ∀ i (r : ℕ) v, h (ρ (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r) v) =
        Hopf.dualRep σ (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r) (h v))
    (i : I) {r : ℕ} (hr : r ≠ 0) (t : V ⊗[B] W) :
    contractLeft B W (h.rTensor W
      (tensorAction ρ σ hC (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r) t)) = 0 := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B 1 hC
  have hK : Hopf.dualRep σ (RestrictedUq.K (RootDatum.rootLattice C) B 1
      (-(RootDatum.rootLattice C).root i)) = 1 := by
    refine LinearMap.ext fun φ => LinearMap.ext fun w => ?_
    rw [Hopf.dualRep_apply_apply, RestrictedUq.antipode_K_ofIsFiniteType, neg_neg]
    exact congrArg φ (LinearMap.congr_fun (apply_K_root_eq_one hσ i) w)
  have hcomul := RestrictedUq.comul_F_ofIsFiniteType (RootDatum.rootLattice C) hC B 1 i r
  simp only [TensorProduct.smul_tmul'] at hcomul
  have h1 : h.rTensor W (tensorAction ρ σ hC
        (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r) t) =
      tensorAction (Hopf.dualRep σ) σ hC (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r)
        (h.rTensor W t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add t t' ht ht' => simp only [map_add, ht, ht']
    | tmul v w =>
      rw [tensorAction_eq_sum ρ σ hC _ _ _ hcomul,
        tensorAction_eq_sum (Hopf.dualRep σ) σ hC _ _ _ hcomul, LinearMap.sum_apply, map_sum,
        LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.map_tmul]
      congr 1
      simp only [map_smul, map_mul, map_pow, hK, apply_K_neg_root_eq_one hρ, one_pow, mul_one,
        LinearMap.smul_apply, hh]
  have h2 := (Hopf.isRepHom_contractLeft σ).apply
    (RestrictedUq.F (RootDatum.rootLattice C) B 1 i r) (h.rTensor W t)
  rw [h1]
  refine h2.trans ?_
  rw [Hopf.trivialRep_apply, RestrictedUq.counit_F_ofIsFiniteType, if_neg hr, zero_mul]

end Trivial

section Count

variable [Fintype I] (hC : C.IsFiniteType) {k : Type*} [Field k]

/-- **Functionals on a tensor product of Weyl modules.**  Let `b` be a basis of weight vectors of
`W(y)` and let the images of the `F_i^(r)`, `r > x i`, lie in the span of the `b j` with `j` outside
a set `S`.  Then `W(x) ⊗ W(y)` has at least as many independent functionals of weight `z` that
vanish on the images of the `F_i^(r)`, `r ≠ 0`, as there are `j` in `S` such that `b j` has weight
`z - x`. -/
theorem card_le_finrank_coinvariantDual [DecidableEq I] {x y : I → ℤ} (hx : C.IsDominant x)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k (WeylModule C k 1 y)) {wt : ι → I → ℤ}
    (hb : ∀ j, b j ∈ RestrictedUq.weightSpace (WeylModule.action C k 1 y) (wt j)) {S : Set ι}
    (hS : ∀ i (r : ℕ) w, x i < r → WeylModule.action C k 1 y
      (RestrictedUq.F (RootDatum.rootLattice C) k 1 i r) w ∈ Submodule.span k (b '' Sᶜ))
    (z : I → ℤ) :
    Nat.card {j // j ∈ S ∧ x + wt j = z} ≤ Module.finrank k (coinvariantDual
      (tensorAction (WeylModule.action C k 1 x) (WeylModule.action C k 1 y) hC) z) := by
  classical
  have hfx : Module.Finite k (WeylModule C k 1 x) := finite_weylModule C hC 1 hx
  have hfy : Module.Finite k (WeylModule C k 1 y) := Module.Finite.of_basis b
  set ρ := WeylModule.action C k 1 x
  set σ := WeylModule.action C k 1 y
  set τ := tensorAction ρ σ hC
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k 1 hC
  have hσ : RestrictedUq.IsTypeOne σ := WeylModule.isTypeOne C k 1 y
  have hρ : RestrictedUq.IsTypeOne ρ := WeylModule.isTypeOne C k 1 x
  have hM : RestrictedUq.IsTypeOne τ := TiltingRibbon.isTypeOne_tensorRep hC hρ hσ
  -- the map `W(x) → W(y)*` that sends the highest weight vector to a coordinate
  have hex (j : {j // j ∈ S ∧ x + wt j = z}) :
      ∃ h : WeylModule C k 1 x →ₗ[k] Module.Dual k (WeylModule C k 1 y),
        h (WeylModule.highestWeightVector C k 1 x) = b.coord j ∧ ∀ i (r : ℕ) v,
          h (ρ (RestrictedUq.F (RootDatum.rootLattice C) k 1 i r) v) =
            Hopf.dualRep σ (RestrictedUq.F (RootDatum.rootLattice C) k 1 i r) (h v) := by
    refine TiltingRibbon.exists_linearMap_weylModule_of_F_apply_eq_zero C hC 1 hx (Hopf.dualRep σ)
      fun i r hr => LinearMap.ext fun w => ?_
    have h0 : Submodule.span k (b '' Sᶜ) ≤ LinearMap.ker (b.coord j) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne]
      rintro h
      exact hl (h ▸ j.2.1)
    rw [Hopf.dualRep_apply_apply, RestrictedUq.antipode_F_ofIsFiniteType, map_smul, map_mul,
      map_pow, apply_K_root_eq_one hσ, one_pow, one_pow, one_mul, LinearMap.smul_apply, map_smul]
    have h1 := h0 (hS i r w hr)
    rw [LinearMap.mem_ker] at h1
    rw [h1, smul_zero]
    rfl
  choose h hh hF using hex
  -- the functionals on the tensor product
  let ψ (j : {j // j ∈ S ∧ x + wt j = z}) :
      Module.Dual k (WeylModule C k 1 x ⊗[k] WeylModule C k 1 y) :=
    contractLeft k (WeylModule C k 1 y) ∘ₗ (h j).rTensor (WeylModule C k 1 y) ∘ₗ
      RestrictedUq.weightProj τ z
  have hψ (j : {j // j ∈ S ∧ x + wt j = z}) : ψ j ∈ coinvariantDual τ z := by
    refine ⟨fun i r t hr => ?_, fun μ hμ t ht => ?_⟩
    · have h1 : ⨆ ν, RestrictedUq.weightSpace τ ν ≤ LinearMap.ker
          (ψ j ∘ₗ τ (RestrictedUq.F (RootDatum.rootLattice C) k 1 i r)) := by
        refine iSup_le fun ν t ht => ?_
        change contractLeft k (WeylModule C k 1 y) ((h j).rTensor (WeylModule C k 1 y)
          (RestrictedUq.weightProj τ z _)) = 0
        rw [hM.weightProj_apply_eq_ite (RestrictedUq.F_apply_mem_weightSpace_sub ht i r)]
        split_ifs
        · exact contractLeft_comp_tensorAction_F hC hρ hσ (hF j) i hr t
        · rw [map_zero, map_zero]
      exact h1 (hM ▸ Submodule.mem_top)
    · change contractLeft k (WeylModule C k 1 y) ((h j).rTensor (WeylModule C k 1 y)
          (RestrictedUq.weightProj τ z t)) = 0
      rw [hM.weightProj_apply_eq_ite ht, if_neg hμ, map_zero, map_zero]
  have hval (j l : {j // j ∈ S ∧ x + wt j = z}) :
      ψ j (WeylModule.highestWeightVector C k 1 x ⊗ₜ[k] b l) = if j = l then 1 else 0 := by
    have hl : WeylModule.highestWeightVector C k 1 x ⊗ₜ[k] b l ∈
        RestrictedUq.weightSpace τ (x + wt l) := TiltingRibbon.tmul_mem_weightSpace hC
      (WeylModule.highestWeightVector_mem_weightSpace C k 1 x) (hb l)
    rw [l.2.2] at hl
    change contractLeft k (WeylModule C k 1 y) ((h j).rTensor (WeylModule C k 1 y)
      (RestrictedUq.weightProj τ z _)) = _
    rw [hM.weightProj_apply_of_mem hl, LinearMap.rTensor_tmul, hh, contractLeft_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr ⟨fun h => Subtype.ext h.symm, fun h => congrArg Subtype.val h.symm⟩ rfl rfl
  have hli : LinearIndependent k fun j : {j // j ∈ S ∧ x + wt j = z} =>
      (⟨ψ j, hψ j⟩ : coinvariantDual τ z) := by
    refine LinearIndependent.of_comp (coinvariantDual τ z).subtype
      (Fintype.linearIndependent_iff.2 fun c hc l => ?_)
    have h1 := LinearMap.congr_fun hc (WeylModule.highestWeightVector C k 1 x ⊗ₜ[k] b l)
    simpa [hval] using h1
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

end Count

end FurtherTheory.TiltingField

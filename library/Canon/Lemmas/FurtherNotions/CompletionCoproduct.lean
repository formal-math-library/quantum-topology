/-
The coproduct of the projection to the trivial component of the completion of quantum `sl₂`.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoTensor
import Canon.Lemmas.QuantumGroup.HighestWeight.SemisimpleQuotient
import Canon.Lemmas.QuantumGroup.QuantumWeyl.SemisimpleDescent
import Canon.QuantumGroup.QuantumWeylGroup

/-!
# A value of the coproduct of the completion of a quantum group

* `FurtherNotions.exists_linearMap_simpleVac_eq`: a vector of a semisimple module that has a weight
  and is killed by every `E_i` is the image of the generator of the simple module of this weight.
* `FurtherNotions.isCoproduct_apply_of_projection`: in rank one, an element of the completion that is
  the identity on `V_0` and zero on `V_2` has as coproduct on `V_1 ⊗ V_1` the projection to the
  invariant line, with its matrix.
-/

open scoped TensorProduct

namespace FurtherNotions

open QuantumGroup QuantumGroup.Uq
open FurtherTheory.QuantumWeyl (tensorRep_lsmul_E_tmul tensorRep_lsmul_F_tmul)

section

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ} {wt : Λ →+ ℤ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- A vector of weight `wt` of a semisimple module that is killed by every `E_i` is the image of
the generator of the simple module of highest weight `wt`. -/
theorem exists_linearMap_simpleVac_eq [IsSemisimpleModule (Uq k q R) V]
    (hsep : ∀ w : List I, w ≠ [] → ∃ μ, (Uq.serreDatum k q R).wt w μ ≠ 1) {v : V}
    (hv : v ∈ weightSpace q R V wt) (hE : ∀ i, Uq.E k q R i • v = 0) :
    ∃ φ : SimpleModule q R wt →ₗ[Uq k q R] V, φ (simpleVac q R wt) = v := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact ⟨0, rfl⟩
  have h : IsHighestWeightVector q R V wt v := ⟨h0, hv, hE⟩
  have hne : LinearMap.ker (vermaDesc h) ≠ ⊤ := fun h' => h0 <| by
    rw [← vermaDesc_vermaVac h]
    exact LinearMap.mem_ker.1 (h' ▸ Submodule.mem_top)
  have : IsSemisimpleModule (Uq k q R) (VermaModuleB q R wt ⧸ LinearMap.ker (vermaDesc h)) :=
    .congr (vermaDesc h).quotKerEquivRange
  refine ⟨(VermaModuleB.maximalSubmodule q R wt).liftQ (vermaDesc h) ?_, vermaDesc_vermaVac h⟩
  rw [VermaModuleB.maximalSubmodule_eq_sSup hsep, sSup_eq_of_isSemisimpleModule_quotient hsep _ hne]

end

variable {I : Type*} [Unique I] {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}

/-- In rank one let `W` be `1` on `V_0` and `0` on `V_2`.  Its coproduct is the projection of
`V_1 ⊗ V_1` to the invariant line: with `v` the highest weight vector of `V_1`, `f = F v` and
`r = q_i`, the operator `(r + r⁻¹) Δ(W)` kills `v ⊗ v` and `f ⊗ f` and has the matrix of
Temperley and Lieb on `v ⊗ f` and `f ⊗ v`. -/
theorem isCoproduct_apply_of_projection (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) {W : Completion K (s ^ 4) C}
    {Y : ∀ x y : {x : I → ℤ // C.IsDominant x},
      Module.End K (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight y))}
    (hY : IsCoproduct W Y) (h0 : W ⟨fun _ => 0, fun _ => le_rfl⟩ = 1)
    (hW : W ⟨fun _ => 2, fun _ => zero_le_two⟩ = 0) :
    let x : {x : I → ℤ // C.IsDominant x} := ⟨fun _ => 1, fun _ => zero_le_one⟩
    let v := simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight x)
    let f := F K (s ^ 4) (RootDatum.rootLattice C) default • v
    let r : Kˣ := (s ^ 4) ^ C.d default
    Y x x (v ⊗ₜ[K] v) = 0 ∧ Y x x (f ⊗ₜ[K] f) = 0 ∧
      ((r : K) + (r⁻¹ : Kˣ)) • Y x x (v ⊗ₜ[K] f) = (r : K) • (v ⊗ₜ[K] f) - f ⊗ₜ[K] v ∧
      ((r : K) + (r⁻¹ : Kˣ)) • Y x x (f ⊗ₜ[K] v) = ((r⁻¹ : Kˣ) : K) • (f ⊗ₜ[K] v) - v ⊗ₜ[K] f := by
  intro x v f r
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := K) hs (LatticeDatum.separates_rootLattice C hC)
  have := finiteDimensional_simpleModule (k := K) (q := s ^ 4) hC hs x.2
  let ρ : Uq K (s ^ 4) (RootDatum.rootLattice C) →ₐ[K] Module.End K
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) :=
    Hopf.tensorRep (Algebra.lsmul K K _) (Algebra.lsmul K K _)
  have : FiniteDimensional K (RepModule ρ) :=
    inferInstanceAs (FiniteDimensional K
      (SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[K]
        SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)))
  have : IsSemisimpleModule (Uq K (s ^ 4) (RootDatum.rootLattice C)) (RepModule ρ) :=
    Uq.isSemisimpleModule_of_two_ne_zero h2 hC hs (addSubgroup_closure_range_single_one I)
  -- a vector of weight `n` killed by `E` generates the image of a homomorphism from `V_n`
  have lift : ∀ (n : ℕ) (t : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x) ⊗[K]
      SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)),
      RepModule.of ρ t ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) (RepModule ρ)
        (C.weight fun _ => (n : ℤ)) → ρ (E K (s ^ 4) (RootDatum.rootLattice C) default) t = 0 →
      ∀ u : Uq K (s ^ 4) (RootDatum.rootLattice C), ∀ a : K,
        W ⟨fun _ => (n : ℤ), fun _ => Int.natCast_nonneg n⟩ = a • 1 →
          Y x x (ρ u t) = a • ρ u t := by
    intro n t ht hE u a ha
    obtain ⟨φ, hφ⟩ := exists_linearMap_simpleVac_eq hsep ht fun i => by
      rw [Unique.eq_default i]
      exact hE
    have e := LinearMap.congr_fun ((hY x x).1 ⟨fun _ => (n : ℤ), fun _ => Int.natCast_nonneg n⟩
      ((RepModule.of ρ).symm.toLinearMap ∘ₗ φ.restrictScalars K) fun b => LinearMap.ext fun w =>
        (RepModule.of ρ).injective (map_smul φ b w)) (u • simpleVac _ _ _)
    have e1 : (RepModule.of ρ).symm (φ (u • simpleVac _ _ _)) = ρ u t := by
      rw [map_smul, hφ]
      rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.restrictScalars_apply, ha,
      LinearMap.smul_apply, Module.End.one_apply] at e
    rw [e1] at e
    rw [e, LinearMap.map_smul_of_tower, map_smul, e1]
  -- the actions of the generators on the basis of `V_1`
  have hd : C.weight x.1 ((RootDatum.rootLattice C).root default) = (C.d default : ℤ) * (1 : ℕ) :=
    weight_rootLattice_root _ _
  have hEv : E K (s ^ 4) (RootDatum.rootLattice C) default • v = 0 := E_smul_simpleVac _ _ _ _
  have hv := K_smul_simpleVac (s ^ 4) (RootDatum.rootLattice C) (C.weight x.1)
  have hf := F_smul_mem_weightSpace hv default
  have hKv : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) • v =
      (r : K) • v := by
    rw [hv, hd, Nat.cast_one, mul_one, zpow_natCast]
  have hEf : E K (s ^ 4) (RootDatum.rootLattice C) default • f = v :=
    E_smul_F_smul_of_weight_one hs default hEv hKv
  have hFf : F K (s ^ 4) (RootDatum.rootLattice C) default • f = 0 := by
    have h := F_pow_smul_simpleVac (q := s ^ 4) hd
    rwa [one_add_one_eq_two, pow_two, mul_smul] at h
  have hpair : (RootDatum.rootLattice C).pairing default
      ((RootDatum.rootLattice C).root default) = 2 * (C.d default : ℤ) := by
    rw [(RootDatum.rootLattice C).pairing_root, C.cartan_diag]
    ring
  have hK : ∀ (w : SimpleModule (s ^ 4) (RootDatum.rootLattice C) (C.weight x)) (a : Kˣ),
      Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) • w =
        (a : K) • w → Uq.K K (s ^ 4) (RootDatum.rootLattice C)
          (-(RootDatum.rootLattice C).root default) • w = ((a⁻¹ : Kˣ) : K) • w := by
    intro w a h
    have h' := congrArg (Uq.K K (s ^ 4) (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root default) • ·) h
    simp only [← mul_smul, K_mul_K, neg_add_cancel, K_zero, one_smul] at h'
    rw [smul_comm] at h'
    conv_rhs => rw [h', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hKf : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root default) • f =
      ((r⁻¹ : Kˣ) : K) • f := by
    rw [hf, AddMonoidHom.sub_apply, hd, hpair, show (C.d default : ℤ) * (1 : ℕ) - 2 * C.d default =
      -(C.d default : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hext : ∀ a b : (I →₀ ℤ) →+ ℤ, a ((RootDatum.rootLattice C).root default) =
      b ((RootDatum.rootLattice C).root default) → a = b := fun a b h =>
    Finsupp.addHom_ext' fun i => AddMonoidHom.ext_int (by rw [Unique.eq_default i]; exact h)
  have h1 : ∀ u, Y x x (ρ u (v ⊗ₜ[K] v)) = 0 := fun u => by
    refine (lift 2 (v ⊗ₜ[K] v) ?_ ?_ u 0 (hW.trans (zero_smul K _).symm)).trans (zero_smul K _)
    · rw [hext (C.weight fun _ => ((2 : ℕ) : ℤ)) (C.weight x.1 + C.weight x.1) (by
        rw [AddMonoidHom.add_apply, hd, weight_rootLattice_root]
        push_cast
        ring)]
      exact tmul_mem_weightSpace_tensorRep hv hv
    · rw [tensorRep_lsmul_E_tmul, hEv, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have h3 : Y x x (v ⊗ₜ[K] f - ((r⁻¹ : Kˣ) : K) • f ⊗ₜ[K] v) =
      v ⊗ₜ[K] f - ((r⁻¹ : Kˣ) : K) • f ⊗ₜ[K] v := by
    have h := lift 0 (v ⊗ₜ[K] f - ((r⁻¹ : Kˣ) : K) • f ⊗ₜ[K] v) ?_ ?_ 1 1
      (h0.trans (one_smul K _).symm)
    · rwa [map_one, one_smul] at h
    · have hw : C.weight (fun _ => ((0 : ℕ) : ℤ)) = C.weight x.1 +
          (C.weight x.1 - (RootDatum.rootLattice C).pairing default) := hext _ _ <| by
        rw [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hd, hpair, weight_rootLattice_root]
        push_cast
        ring
      rw [map_sub, map_smul, hw]
      refine Submodule.sub_mem _ (tmul_mem_weightSpace_tensorRep hv hf) (Submodule.smul_mem _ _ ?_)
      rw [add_comm]
      exact tmul_mem_weightSpace_tensorRep hf hv
    · rw [map_sub, map_smul, tensorRep_lsmul_E_tmul, tensorRep_lsmul_E_tmul, hEv, hEf, hKv,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero,
        TensorProduct.tmul_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul, sub_self]
  have hF1 : ρ (F K (s ^ 4) (RootDatum.rootLattice C) default) (v ⊗ₜ[K] v) =
      f ⊗ₜ[K] v + ((r⁻¹ : Kˣ) : K) • v ⊗ₜ[K] f := by
    rw [tensorRep_lsmul_F_tmul, hK v r hKv, TensorProduct.smul_tmul']
  have hF2 : ρ (F K (s ^ 4) (RootDatum.rootLattice C) default ^ 2) (v ⊗ₜ[K] v) =
      ((r : K) + (r⁻¹ : Kˣ)) • f ⊗ₜ[K] f := by
    rw [pow_two, map_mul, Module.End.mul_apply, hF1, map_add, map_smul, tensorRep_lsmul_F_tmul,
      tensorRep_lsmul_F_tmul, hK f _ hKf, hFf, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      inv_inv, zero_add, add_zero, add_smul, ← TensorProduct.smul_tmul']
  have h4 := h1 (F K (s ^ 4) (RootDatum.rootLattice C) default)
  have h5 := h1 (F K (s ^ 4) (RootDatum.rootLattice C) default ^ 2)
  have h6 := h1 1
  rw [hF1, map_add, map_smul] at h4
  rw [hF2, map_smul] at h5
  rw [map_one, Module.End.one_apply] at h6
  rw [map_sub, map_smul] at h3
  have hr : (r : K) * ((r⁻¹ : Kˣ) : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h7 := eq_neg_of_add_eq_zero_left h4
  have h8 : ((r : K) + (r⁻¹ : Kˣ)) • Y x x (v ⊗ₜ[K] f) = (r : K) • (v ⊗ₜ[K] f) - f ⊗ₜ[K] v := by
    rw [h7] at h3
    linear_combination (norm := module) (r : K) • h3 -
      hr • (((r⁻¹ : Kˣ) : K) • Y x x (v ⊗ₜ[K] f) + f ⊗ₜ[K] v)
  refine ⟨h6, (smul_eq_zero.1 h5).resolve_left fun h => ?_, h8, ?_⟩
  · have h9 : (r : K) ^ 4 = 1 := by linear_combination ((r : K) ^ 2 - 1) * ((r : K) * h - hr)
    refine hs (C.d default * 4) (by have := C.d_pos default; omega) (Units.ext ?_)
    rwa [pow_mul, Units.val_pow_eq_pow_val, Units.val_one]
  · rw [h7]
    linear_combination (norm := module) (-((r⁻¹ : Kˣ) : K)) • h8 - hr • (v ⊗ₜ[K] f)

end FurtherNotions

/-
The braiding of quantum `sl₂` carried to an index of a quantum group.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoTensor
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable

/-!
# The flip after `R_i` intertwines the coproduct

Let `M`, `N` be finite-dimensional modules over `U_q(𝔤)` at `q = s ^ 4`, the sums of their weight
spaces, with `s` not a root of unity, and `R_i` the operator of the R-matrix of the index `i` on
`M ⊗ N`.  The map `M ⊗ N → N ⊗ M`, flip after `R_i`, commutes with the actions of `E_i`, of `F_i`
and of every `K_μ` through the coproduct; in rank one it is a homomorphism of modules.

* `FurtherTheory.QuantumWeyl.slTwoRMatrix_comm_apply_E`, `slTwoRMatrix_comm_apply_F`,
  `slTwoRMatrix_comm_apply_K`: the three rules.
* `FurtherTheory.QuantumWeyl.slTwoRMatrix_isRepHom_comm`: the homomorphism in rank one.
-/

open scoped TensorProduct

namespace FurtherTheory.QuantumWeyl

open QuantumGroup QuantumGroup.Uq

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
variable {N : Type*} [AddCommGroup N] [Module K N]
  [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]

/-- `K_i` on a vector of weight `wt`, in powers of `(s ^ d_i) ^ 4`. -/
theorem toEnd_K_root_of_mem_weightSpace [FiniteDimensional K M]
    (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1) (i : I) {wt : (I →₀ ℤ) →+ ℤ} {v : M}
    (hv : v ∈ weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt) :
    toEnd (s ^ 4) (RootDatum.rootLattice C) M
        (Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) v =
      ((((s ^ C.d i) ^ 4) ^ (wt ((RootDatum.rootLattice C).root i) / (C.d i : ℤ)) : Kˣ) : K) • v :=
          by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rw [toEnd_apply, hv, pow_symmetrizer_pow_four, ← zpow_natCast (s ^ 4) (C.d i), ← zpow_mul,
    Int.mul_ediv_cancel' (dvd_weight_root_of_finiteDimensional hs hv hv0 i)]

variable [FiniteDimensional K M] [FiniteDimensional K N]
  (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
  (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
  (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) {i : I}
  {Rm : Module.End K (M ⊗[K] N)} (hR : IsSlTwoRMatrix (C := C) s M N i Rm)

include hs hM hN hR

/-- The flip after `R_i` commutes with `F_i`. -/
theorem slTwoRMatrix_comm_apply_F (z : M ⊗[K] N) :
    TensorProduct.comm K M N (Rm ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (F K (s ^ 4) (RootDatum.rootLattice C) i) z)) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (F K (s ^ 4) (RootDatum.rootLattice C) i)
            (TensorProduct.comm K M N (Rm z)) := by
  have h₁ := isSl2_pow_four (C := C) hs hM i
  have h₂ := isSl2_pow_four (C := C) hs hN i
  have hT := isTensorRMatrix_tensorRep hs hM hN hR
  suffices h : (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm ∘ₗ
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (F K (s ^ 4) (RootDatum.rootLattice C) i) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (F K (s ^ 4) (RootDatum.rootLattice C) i) ∘ₗ
        (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm from LinearMap.congr_fun h z
  refine h₁.tmul_ext h₂ fun x y m n hx hy => ?_
  obtain ⟨L, hL⟩ := h₁.nilpotent_raise x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hT.rmatrix_lower h₁ h₂ hx hy hL, hT.rmatrix_tmul x y m n (L + 1) hx hy
    (Crystal.pow_apply_eq_zero_of_le hL (Nat.le_succ L)), map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, map_add, TensorProduct.comm_tmul,
    tensorRep_lsmul_F_tmul_of_weight i (Crystal.weight_pow_lower h₂.weight_lower hy k),
    pow_succ', Module.End.mul_apply, smul_add]
  rw [add_comm]

/-- The flip after `R_i` commutes with `E_i`. -/
theorem slTwoRMatrix_comm_apply_E (z : M ⊗[K] N) :
    TensorProduct.comm K M N (Rm ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (E K (s ^ 4) (RootDatum.rootLattice C) i) z)) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (E K (s ^ 4) (RootDatum.rootLattice C) i)
            (TensorProduct.comm K M N (Rm z)) := by
  have h₁ := isSl2_pow_four (C := C) hs hM i
  have h₂ := isSl2_pow_four (C := C) hs hN i
  have hT := isTensorRMatrix_tensorRep hs hM hN hR
  suffices h : (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm ∘ₗ
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (E K (s ^ 4) (RootDatum.rootLattice C) i) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (E K (s ^ 4) (RootDatum.rootLattice C) i) ∘ₗ
        (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm from LinearMap.congr_fun h z
  refine h₁.tmul_ext h₂ fun x y m n hx hy => ?_
  obtain ⟨L, hL⟩ := h₁.nilpotent_raise x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hT.rmatrix_raise h₁ h₂ hx hy hL, hT.rmatrix_tmul x y m n L hx hy hL, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, map_add, TensorProduct.comm_tmul,
    tensorRep_lsmul_E_tmul_of_weight i _ (h₁.weight_raise_pow hx k),
    pow_succ', Module.End.mul_apply]

/-- The flip after `R_i` commutes with every `K_μ`. -/
theorem slTwoRMatrix_comm_apply_K (μ : I →₀ ℤ) (z : M ⊗[K] N) :
    TensorProduct.comm K M N (Rm ((Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (Uq.K K (s ^ 4) (RootDatum.rootLattice C) μ)
            z)) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (Uq.K K (s ^ 4) (RootDatum.rootLattice C) μ)
            (TensorProduct.comm K M N (Rm z)) := by
  suffices h : (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm ∘ₗ
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (Uq.K K (s ^ 4) (RootDatum.rootLattice C) μ) =
      (Hopf.tensorRep (A := Uq K (s ^ 4) (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M)) (Uq.K K (s ^ 4) (RootDatum.rootLattice C) μ) ∘ₗ
        (TensorProduct.comm K M N).toLinearMap ∘ₗ Rm from LinearMap.congr_fun h z
  refine TensorProduct.ext (linearMap_ext_coord (iSup_coord_eq_top hs hM) fun x u hu =>
    linearMap_ext_coord (iSup_coord_eq_top hs hN) fun y u' hu' => ?_)
  obtain ⟨L, hL⟩ := (isSl2_pow_four (C := C) hs hM i).nilpotent_raise u
  simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [tensorRep_K_tmul, hu μ, hu' μ,
    TensorProduct.smul_tmul_smul, map_smul, map_smul,
    slTwoRMatrix_apply_tmul hs hM hN hR u u' _ _ L (toEnd_K_root_of_mem_weightSpace hs i hu)
      (toEnd_K_root_of_mem_weightSpace hs i hu') hL, map_sum, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, TensorProduct.comm_tmul, tensorRep_K_tmul, toEnd_pow_apply,
      toEnd_pow_apply, E_pow_smul_mem_weightSpace hu i k μ,
    F_pow_smul_mem_weightSpace hu' i k μ, TensorProduct.smul_tmul_smul, smul_comm]
  congr 1
  simp only [← Units.val_mul, ← zpow_add]
  congr 2
  simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply]
  congr 1
  abel

/-- In rank one the flip after the operator of the R-matrix is a homomorphism of modules from
`M ⊗ N` to `N ⊗ M`, both with the action through the coproduct. -/
theorem slTwoRMatrix_isRepHom_comm [Subsingleton I] :
    Hopf.IsRepHom (A := Uq K (s ^ 4) (RootDatum.rootLattice C)) (Hopf.tensorRep (A := Uq K (s ^ 4)
        (RootDatum.rootLattice C))
        (Algebra.lsmul K K M) (Algebra.lsmul K K N)) (Hopf.tensorRep (A := Uq K (s ^ 4)
            (RootDatum.rootLattice C))
        (Algebra.lsmul K K N) (Algebra.lsmul K K M))
      ((TensorProduct.comm K M N).toLinearMap ∘ₗ Rm) := by
  refine Hopf.isRepHom_of_adjoin_eq_top adjoin_generators ?_
  rintro a ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨μ, rfl⟩) <;> refine LinearMap.ext fun z => ?_
  · exact Subsingleton.elim i j ▸ slTwoRMatrix_comm_apply_E hs hM hN hR z
  · exact Subsingleton.elim i j ▸ slTwoRMatrix_comm_apply_F hs hM hN hR z
  · exact slTwoRMatrix_comm_apply_K hs hM hN hR μ z

end FurtherTheory.QuantumWeyl

/-
The R-matrix of quantum `sl₂` through its properties.
-/
import Canon.Lemmas.FurtherTheory.QuantumWeyl.SlTwoBraiding

/-!
# The R-matrix of quantum `sl₂` through its properties

* `QuantumGroup.Uq.isSlTwoRMatrix_iff_coproduct`: the operator of the R-matrix is the only one that
  carries the coproduct to the opposite one and has the standard value on the vectors killed by `E`.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

open FurtherTheory.QuantumWeyl

variable {I : Type*} {C : CartanDatum I} {K : Type*} [Field K] {s : Kˣ}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) M] [FiniteDimensional K M]
  {N : Type*} [AddCommGroup N] [Module K N] [Module (Uq K (s ^ 4) (RootDatum.rootLattice C)) N]
  [IsScalarTower K (Uq K (s ^ 4) (RootDatum.rootLattice C)) N] [FiniteDimensional K N]

/-- **The R-matrix of quantum `sl₂`.**  Let `M` and `N` be finite-dimensional sums of weight spaces
and `s` no root of unity.  The operator of `R_i` on `M ⊗ N` is the only one with
`R Δ(a) = Δᵒᵖ(a) R` for `a = E_i, F_i, K_i` that multiplies `u ⊗ u'` by `q_i ^ (m n / 2)` if `u` and
`u'` have the weights `m` and `n` for the index `i` and `E_i u = 0`. -/
theorem isSlTwoRMatrix_iff_coproduct (hs : ∀ n : ℕ, n ≠ 0 → (s ^ 4) ^ n ≠ 1)
    (hM : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) M wt = ⊤)
    (hN : ⨆ wt, weightSpace (s ^ 4) (RootDatum.rootLattice C) N wt = ⊤) (i : I)
    (R : Module.End K (M ⊗[K] N)) :
    @IsSlTwoRMatrix I C K _ s M _ _ _ _ N _ _ _ _ i R ↔
      (∀ a ∈ ({E K (s ^ 4) (RootDatum.rootLattice C) i, F K (s ^ 4) (RootDatum.rootLattice C) i,
          Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)} :
            Set (Uq K (s ^ 4) (RootDatum.rootLattice C))), ∀ z : M ⊗[K] N,
        TensorProduct.comm K M N
            (R (Hopf.tensorRep (Algebra.lsmul K K M) (Algebra.lsmul K K N) a z)) =
          Hopf.tensorRep (Algebra.lsmul K K N) (Algebra.lsmul K K M) a
            (TensorProduct.comm K M N (R z))) ∧
      ∀ (m n : ℤ) (u : M) (u' : N), E K (s ^ 4) (RootDatum.rootLattice C) i • u = 0 →
        Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u =
          ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) • u →
        Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u' =
          ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) • u' →
        R (u ⊗ₜ u') = (((s ^ C.d i) ^ (2 * m * n) : Kˣ) : K) • u ⊗ₜ u' := by
  have key {R : Module.End K (M ⊗[K] N)} (h : IsSlTwoRMatrix (C := C) s M N i R) (m n : ℤ) (u : M)
      (u' : N) (hE : E K (s ^ 4) (RootDatum.rootLattice C) i • u = 0)
      (hu : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u =
          ((((s ^ C.d i) ^ 4) ^ m : Kˣ) : K) • u)
      (hu' : Uq.K K (s ^ 4) (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) • u' =
          ((((s ^ C.d i) ^ 4) ^ n : Kˣ) : K) • u') :
      R (u ⊗ₜ u') = (((s ^ C.d i) ^ (2 * m * n) : Kˣ) : K) • u ⊗ₜ u' := by
    rw [slTwoRMatrix_apply_tmul hs hM hN h u u' m n 1 hu hu' (by rw [pow_one]; exact hE),
      Finset.sum_range_one]
    simp [Crystal.thetaCoeff]
  refine ⟨fun h => ⟨?_, key h⟩, fun ⟨hR, hR'⟩ => ?_⟩
  · rintro a (rfl | rfl | rfl) z
    exacts [slTwoRMatrix_comm_apply_E hs hM hN h z, slTwoRMatrix_comm_apply_F hs hM hN h z,
      slTwoRMatrix_comm_apply_K hs hM hN h _ z]
  obtain ⟨R₀, h₀, -⟩ := existsUnique_slTwoRMatrix (C := C) hs hM hN i
  suffices h : ∀ x y, R (x ⊗ₜ y) = R₀ (x ⊗ₜ y) from (TensorProduct.ext' h : R = R₀) ▸ h₀
  refine string_induction_of_iSup_weightSpace hs hM i
    (exists_E_pow_smul_eq_zero_of_finiteDimensional hs i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional hs i) (fun y => by simp)
    (fun x x' hx hx' y => by simp only [TensorProduct.add_tmul, map_add, hx, hx'])
    fun m j η hj hE hK => ?_
  clear hj
  rw [← pow_symmetrizer_pow_four] at hK
  suffices h : ∀ y, R ((toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K _ _ i) ^ j) η ⊗ₜ y) =
      R₀ ((toEnd (s ^ 4) (RootDatum.rootLattice C) M (F K _ _ i) ^ j) η ⊗ₜ y) by
    intro y
    rw [dividedPowerB, smul_assoc, ← toEnd_pow_apply, ← TensorProduct.smul_tmul', map_smul,
      map_smul, h]
  induction j with
  | zero =>
    refine fun y => LinearMap.congr_fun (f := R ∘ₗ TensorProduct.mk K M N η)
      (g := R₀ ∘ₗ TensorProduct.mk K M N η)
      (linearMap_ext_coord (iSup_coord_eq_top hs hN) fun x u hu => ?_) y
    have hu := toEnd_K_root_of_mem_weightSpace hs i hu
    exact (hR' _ _ _ _ hE hK hu).trans (key h₀ _ _ _ _ hE hK hu).symm
  | succ j ih =>
    intro y
    have h := tensorRep_lsmul_F_tmul_of_weight i
      (Crystal.weight_pow_lower (isSl2_pow_four (C := C) hs hM i).weight_lower hK j) y
    refine (TensorProduct.comm K M N).injective ?_
    rw [pow_succ', Module.End.mul_apply, ← sub_eq_iff_eq_add.2 h, map_sub, map_sub, map_sub,
      map_sub, hR _ (.inr (.inl rfl)), slTwoRMatrix_comm_apply_F hs hM hN h₀, ih]
    simp only [map_smul, ih]

end QuantumGroup.Uq

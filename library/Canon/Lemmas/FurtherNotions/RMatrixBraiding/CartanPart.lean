import Canon.QuantumGroup.RMatrixBraiding
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.LegRMatrix
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The Cartan part of the universal R-matrix on a tensor product of two modules

Let `C` be a Cartan datum, `s` a unit of a field and `q = s ^ D`, with `D` the determinant of the
Cartan matrix. On the tensor product of two modules of `U_q(𝔤)` that are direct sums of their
weight spaces, the Cartan part `R₀ = ∑ q ^ (x, y) 1_x ⊗ 1_y` of the universal R-matrix multiplies
`v ⊗ w` by `q ^ (x, y)`, for `v` of weight `x` and `w` of weight `y`.

## Main definitions

* `FurtherNotions.RMatrixBraiding.vectors C s V x`: the vectors of weight `x` of a module `V`.
* `FurtherNotions.RMatrixBraiding.cartanPart hV hW`: the operator `R₀` on `V ⊗ W`.

## Main results

* `FurtherNotions.RMatrixBraiding.isInternal_vectors`: a module that is the sum of its weight spaces is
  their direct sum.
* `FurtherNotions.RMatrixBraiding.isLegDiagonal_cartanPart`: the relations of `R₀` with the generators
  of the quantum group, acting on either factor.
* `FurtherNotions.RMatrixBraiding.comm_comp_tensorRep`: an operator that carries the coproduct to the
  opposite one, followed by the exchange of the factors, commutes with the quantum group.
-/

open scoped TensorProduct

open QuantumGroup

namespace FurtherNotions.RMatrixBraiding

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {k : Type*} [Field k]
  {s : kˣ}

variable (C s) in
/-- The vectors of weight `x` of a module of the quantum group at `q = s ^ D`, where `x` is the
vector of the coordinates of the weight in the fundamental weights. -/
noncomputable abbrev vectors (V : Type*) [AddCommGroup V] [Module k V]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V] (x : ι → ℤ) :
    Submodule k V :=
  weightSpace (s ^ C.index) (RootDatum.rootLattice C) V (C.weight x)

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

variable (C s) in
/-- The action of the quantum group at `q = s ^ D` on a module. -/
noncomputable abbrev action (V : Type*) [AddCommGroup V] [Module k V]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V] :
    Uq k (s ^ C.index) (RootDatum.rootLattice C) →ₐ[k] Module.End k V :=
  IsRMatrixBraiding.action k (s ^ C.index) (RootDatum.rootLattice C) V

/-- An element `a` acts by `v ↦ a • v`. -/
theorem action_apply (a : Uq k (s ^ C.index) (RootDatum.rootLattice C)) (v : V) :
    action C s V a v = a • v :=
  rfl

/-- An operator `A` on `V ⊗ W` that carries the coproduct of an element `u` of the quantum group to
the opposite coproduct, followed by the exchange of the two factors, commutes with the action of `u`
on tensor products. -/
theorem comm_comp_tensorRep {A : Module.End k (V ⊗[k] W)}
    {u : Uq k (s ^ C.index) (RootDatum.rootLattice C)}
    (h : A * Algebra.TensorProduct.lift (Uq.legL (action C s V) W) (Uq.legR V (action C s W))
        (Uq.commute_legL_legR _ _) (Uq.comul k _ _ u) =
      Algebra.TensorProduct.lift (Uq.legL (action C s V) W) (Uq.legR V (action C s W))
        (Uq.commute_legL_legR _ _) (TensorProduct.comm k _ _ (Uq.comul k _ _ u)) * A) :
    ((TensorProduct.comm k V W).toLinearMap ∘ₗ A) ∘ₗ
        Hopf.tensorRep (action C s V) (action C s W) u =
      Hopf.tensorRep (action C s W) (action C s V) u ∘ₗ
        (TensorProduct.comm k V W).toLinearMap ∘ₗ A := by
  have h1 : ∀ x : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C),
      Algebra.TensorProduct.lift (Uq.legL (action C s V) W) (Uq.legR V (action C s W))
        (Uq.commute_legL_legR _ _) x = Hopf.extTensorRep (action C s V) (action C s W) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, Hopf.extTensorRep_tmul]
      exact TensorProduct.ext' fun v w => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h2 : ∀ x : Uq k (s ^ C.index) (RootDatum.rootLattice C) ⊗[k]
      Uq k (s ^ C.index) (RootDatum.rootLattice C),
      (TensorProduct.comm k V W).toLinearMap ∘ₗ
          Hopf.extTensorRep (action C s V) (action C s W) (TensorProduct.comm k _ _ x) =
        Hopf.extTensorRep (action C s W) (action C s V) x ∘ₗ
          (TensorProduct.comm k V W).toLinearMap := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.comm_tmul, Hopf.extTensorRep_tmul, Hopf.extTensorRep_tmul]
      exact TensorProduct.ext' fun v w => rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  rw [h1, h1] at h
  rw [Hopf.tensorRep_eq_extTensorRep, Hopf.tensorRep_eq_extTensorRep, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc A, Uq.comul_apply, ← h2, LinearMap.comp_assoc]
  exact congrArg _ h

section weights

/-- If `s` is not a root of unity, neither is `q = s ^ D`. -/
theorem index_pow_ne_one (hD : C.index ≠ 0) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (n : ℕ)
    (hn : n ≠ 0) : (s ^ C.index) ^ n ≠ 1 := by
  intro h
  rw [← zpow_natCast, ← zpow_mul] at h
  refine hs _ (Int.natAbs_ne_zero.2 (mul_ne_zero hD (Int.natCast_ne_zero.2 hn))) ?_
  rcases Int.natAbs_eq (C.index * n) with e | e
  · rw [← zpow_natCast, ← e, h]
  · rwa [e, zpow_neg, inv_eq_one, zpow_natCast] at h

/-- A module that is the sum of its weight spaces is their direct sum, if `s` is not a root of
unity. -/
theorem isInternal_vectors (hD : C.index ≠ 0) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hV : ⨆ x, vectors C s V x = ⊤) : DirectSum.IsInternal (vectors C s V) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightSpace (index_pow_ne_one hD hs)).comp (CartanDatum.weight_injective C)) hV

/-- A module is the sum of its weight spaces, for the weights given by integral coordinates, exactly
when it is of type 1. -/
theorem iSup_vectors_eq_top_iff :
    ⨆ x, vectors C s V x = ⊤ ↔ IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V := by
  rw [isTypeOne_iff_iSup]
  refine Eq.congr (le_antisymm (iSup_le fun x => ?_) (iSup₂_le fun wt hwt => ?_)) rfl
  · exact le_iSup₂_of_le (C.weight x)
      (fun i => ⟨x i, LatticeDatum.weight_rootLattice_root C x i⟩) le_rfl
  · obtain ⟨x, rfl⟩ := C.exists_weight_eq fun i => by simpa using hwt i
    exact le_iSup (vectors C s V) x

/-- `E_i ^ n` raises the weight by `n α_i`. -/
theorem E_pow_smul_mem_vectors {x : ι → ℤ} {v : V} (hv : v ∈ vectors C s V x) (i : ι) (n : ℕ) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v ∈
      vectors C s V (x + (n : ℤ) • C.simpleRoot i) := by
  rw [vectors, CartanDatum.weight_add, CartanDatum.weight_zsmul, ← LatticeDatum.rootLattice_pairing,
    natCast_zsmul]
  exact Uq.E_pow_smul_mem_weightSpace hv i n

/-- `F_i ^ n` lowers the weight by `n α_i`. -/
theorem F_pow_smul_mem_vectors {x : ι → ℤ} {v : V} (hv : v ∈ vectors C s V x) (i : ι) (n : ℕ) :
    Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i ^ n • v ∈
      vectors C s V (x - (n : ℤ) • C.simpleRoot i) := by
  rw [vectors, CartanDatum.weight_sub, CartanDatum.weight_zsmul, ← LatticeDatum.rootLattice_pairing,
    natCast_zsmul]
  exact Uq.F_pow_smul_mem_weightSpace hv i n

/-- `E_i` raises the weight by the simple root `α_i`. -/
theorem E_smul_mem_vectors {x : ι → ℤ} {v : V} (hv : v ∈ vectors C s V x) (i : ι) :
    Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v ∈ vectors C s V (x + C.simpleRoot i) := by
  simpa using E_pow_smul_mem_vectors hv i 1

/-- `F_i` lowers the weight by the simple root `α_i`. -/
theorem F_smul_mem_vectors {x : ι → ℤ} {v : V} (hv : v ∈ vectors C s V x) (i : ι) :
    Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i • v ∈ vectors C s V (x - C.simpleRoot i) := by
  simpa using F_pow_smul_mem_vectors hv i 1

end weights

/-- The Cartan part `R₀` of the universal R-matrix on the tensor product of two modules that are
direct sums of their weight spaces: it multiplies `v ⊗ w` by `q ^ (x, y) = s ^ (D (x, y))`, for
`v` of weight `x` and `w` of weight `y`. -/
noncomputable def cartanPart (hV : DirectSum.IsInternal (vectors C s V))
    (hW : DirectSum.IsInternal (vectors C s W)) : Module.End k (V ⊗[k] W) :=
  hV.tensorDiag hW fun x y => ((s ^ C.scaledWeightForm x y : kˣ) : k)

section cartanPart

variable (hV : DirectSum.IsInternal (vectors C s V)) (hW : DirectSum.IsInternal (vectors C s W))

/-- The values of `R₀` on the tensors of weight vectors. -/
theorem cartanPart_tmul {x y : ι → ℤ} {v : V} (hv : v ∈ vectors C s V x) {w : W}
    (hw : w ∈ vectors C s W y) :
    cartanPart hV hW (v ⊗ₜ[k] w) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • v ⊗ₜ[k] w :=
  hV.tensorDiag_tmul hW _ hv hw

/-- `R₀ (E_i ⊗ 1) = (E_i ⊗ K_i) R₀` and the like: the relations of the Cartan part with the
generators of the quantum group, acting on either factor. -/
theorem isLegDiagonal_cartanPart :
    Uq.IsLegDiagonal (Uq.legL (action C s V) W) (Uq.legR V (action C s W))
      (cartanPart hV hW) where
  isUnit := hV.isUnit_tensorDiag hW _
  mul_fst_E i := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legL_apply_tmul, Uq.legR_apply_tmul, map_smul,
      cartanPart_tmul hV hW hv hw, action_apply,
      cartanPart_tmul hV hW (E_smul_mem_vectors hv i) hw, hw _, TensorProduct.tmul_smul, smul_smul]
    rw [C.scaledWeightForm_add_left, C.scaledWeightForm_simpleRoot_left,
      LatticeDatum.weight_rootLattice_root, zpow_add, zpow_mul, Units.val_mul]
  mul_snd_E i := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legL_apply_tmul, Uq.legR_apply_tmul, map_smul,
      cartanPart_tmul hV hW hv hw, action_apply,
      cartanPart_tmul hV hW hv (E_smul_mem_vectors hw i), hv _, ← TensorProduct.smul_tmul',
      smul_smul]
    rw [C.scaledWeightForm_add_right, C.scaledWeightForm_simpleRoot_right,
      LatticeDatum.weight_rootLattice_root, zpow_add, zpow_mul, Units.val_mul]
  mul_fst_F i := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legL_apply_tmul, Uq.legR_apply_tmul, map_smul,
      cartanPart_tmul hV hW hv hw, action_apply,
      cartanPart_tmul hV hW (F_smul_mem_vectors hv i) hw, hw _, TensorProduct.tmul_smul, smul_smul]
    rw [sub_eq_add_neg, C.scaledWeightForm_add_left, C.scaledWeightForm_neg_left,
      C.scaledWeightForm_simpleRoot_left, map_neg, LatticeDatum.weight_rootLattice_root, zpow_add,
      ← mul_neg, zpow_mul, Units.val_mul]
  mul_snd_F i := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legL_apply_tmul, Uq.legR_apply_tmul, map_smul,
      cartanPart_tmul hV hW hv hw, action_apply,
      cartanPart_tmul hV hW hv (F_smul_mem_vectors hw i), hv _, ← TensorProduct.smul_tmul',
      smul_smul]
    rw [sub_eq_add_neg, C.scaledWeightForm_add_right, C.scaledWeightForm_comm x (-_),
      C.scaledWeightForm_neg_left, C.scaledWeightForm_simpleRoot_left, map_neg,
      LatticeDatum.weight_rootLattice_root, zpow_add, ← mul_neg, zpow_mul, Units.val_mul]
  commute_fst_K μ := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legL_apply_tmul, map_smul, action_apply, hv _,
      ← TensorProduct.smul_tmul', cartanPart_tmul hV hW hv hw]
    exact smul_comm _ _ _
  commute_snd_K μ := hV.tensor_ext hW fun x y v hv w hw => by
    simp only [Module.End.mul_apply, Uq.legR_apply_tmul, map_smul, action_apply, hw _,
      TensorProduct.tmul_smul, cartanPart_tmul hV hW hv hw]
    exact smul_comm _ _ _

end cartanPart

end FurtherNotions.RMatrixBraiding

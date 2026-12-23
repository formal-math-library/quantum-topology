/-
The braiding of the representations of the h-adic quantum group is the flip after the universal
R-matrix.
-/
import Canon.Lemmas.FurtherNotions.RMatrixBraided.QuantumAction
import Canon.Lemmas.QuantumGroup.QuantumWeyl.DrinfeldForm
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula
import Canon.FurtherNotions.RMatrixBraided

/-!
# The braiding is the flip after the universal R-matrix

The braided structure `FurtherNotions.rMatrixBraided` on the representations of the h-adic quantum group
`U_ħ(𝔤)` is described by its values on highest weight vectors. It is the map
`v ⊗ w ↦ flip (R (v ⊗ w))` for the universal R-matrix `R` of `U_ħ(𝔤)`.

Drinfeld's universal R-matrix is `R = D Θ` with a Cartan part `D` and a root part `Θ`, a series in
products of the `E_i` tensor products of the `F_i`. As `R Δ(x) = Δᵒᵖ(x) R`, the flip after `R`
commutes with the quantum group, and as the products of the `E_i` kill a highest weight vector, it
has the right values there.

If `𝔤` is reductive, the Cartan part is `exp (ħ t)` with the Casimir tensor `t` of the form on the
whole Cartan subalgebra `𝔥`, and `Θ` is that of the derived algebra.

## Main results

* `FurtherNotions.braiding_eq_comm_rMatrix`: for semisimple `𝔤` the braiding is the flip after `R`.
* `FurtherNotions.braiding_eq_comm_exp_casimir`: for reductive `𝔤` it is the flip after `exp (ħ t) Θ`.
* `FurtherNotions.isDrinfeldRMatrix_multiplicativeRMatrix`: the product of the `q`-exponentials of the
  root vectors is such an `R`.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace FurtherNotions

attribute [local instance] AdicTwist.isAdicComplete_of_free

/-- If `d θ x = y d θ` and `d⁻¹ y = z d⁻¹` then `θ x = z θ`. -/
theorem mul_eq_mul_of_conj {A : Type*} [Ring A] (d : Aˣ) {θ x y z : A}
    (h : ↑d * θ * x = y * (↑d * θ)) (h' : ↑d⁻¹ * y = z * ↑d⁻¹) : θ * x = z * θ := by
  rw [← d.inv_mul_cancel_left (θ * x), ← mul_assoc (d : A), h, ← mul_assoc, h', mul_assoc,
    d.inv_mul_cancel_left]

/-- A linear map to a separated module that kills a set kills the closure of its span. -/
theorem eq_zero_of_mem_closure_span {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] [IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) W] (f : V →ₗ[ℂ⟦X⟧] W) {s : Set V}
    (hs : ∀ x ∈ s, f x = 0) {x : V} (hx : x ∈ Hadic.closure ℂ (Submodule.span ℂ⟦X⟧ s)) :
    f x = 0 := by
  refine (Hadic.isHausdorff_span_iff (X : ℂ⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨z, hz, y, hy⟩ := hx n
  have h0 : f z = 0 := (Submodule.span_le (p := LinearMap.ker f)).2 hs hz
  exact ⟨f y, by rw [← map_smul, ← hy, map_sub, h0, sub_zero]⟩

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section CartanPart

variable (M N : HadicWeightRep Λ B α)

/-- If `t = ∑ x j ⊗ y j` is the Casimir tensor of the form on `𝔥`, the flip after `exp (ħ t)` sends
`v ⊗ w` of weights `l` and `m` to `q ^ (l, m) w ⊗ v`. -/
theorem comm_exp_casimir {J : Type*} [Fintype J] (x y : J → 𝔥)
    (h : ∀ l m : Module.Dual ℂ 𝔥, B l m = ∑ j, l (x j) * m (y j)) (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    TensorProduct.comm ℂ⟦X⟧ M.M N.M (Hadic.exp ℂ
      ((X : ℂ⟦X⟧) • ∑ j, TensorProduct.map (M.H (x j)) (N.H (y j))) z) = cartanSwap M N z := by
  let f := Hadic.exp ℂ ((X : ℂ⟦X⟧) • ∑ j, TensorProduct.map (M.H (x j)) (N.H (y j)))
  suffices e : (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ f = cartanSwap M N from
    LinearMap.congr_fun e z
  refine ext_tmul_weight M N fun l m v w hv hw => ?_
  have hp : pairing B l m = ∑ j, l (x j) * m (y j) := by
    have hs : B m l = B l m := (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
    rw [pairing, hs, add_self_div_two, h]
  have h1 : (∑ j, TensorProduct.map (M.H (x j)) (N.H (y j))) (v ⊗ₜ[ℂ⟦X⟧] w) =
      (C (pairing B l m) : ℂ⟦X⟧) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [LinearMap.sum_apply, hp, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.map_tmul, mem_weightSpace.1 hv, mem_weightSpace.1 hw, smul_tmul_smul, map_mul]
  have h2 : f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [← exp_subst_C_mul_X]
    refine Hadic.exp_apply_eq_smul (AlgHom.id ℂ⟦X⟧ (Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)))
      ⟨_, rfl⟩ (by simp) ?_
    rw [AlgHom.id_apply, LinearMap.smul_apply, h1, smul_smul, mul_comm]
  rw [LinearMap.comp_apply, h2, map_smul, cartanSwap_tmul hv hw]
  rfl

end CartanPart

variable {D : CartanDatum ι} {τ : ℂ} (hB : ∀ i j, B (α i) (α j) = τ * D.pairing i j)
  {M N : HadicWeightRep Λ B α}

/-- `F_i` acts on a tensor product through the coproduct. -/
theorem tensorAction_comul_F (i : ι) :
    tensorAction hB M N (UhB.drinfeldJimboComul ℂ D (C τ) (UhB.F ℂ D (C τ) i)) =
      tensorF M N i := by
  rw [UhB.drinfeldJimboComul, UhB.lift_F]
  refine (map_add (tensorAction hB M N) _ _).trans ?_
  rw [tensorAction_tmul, tensorAction_tmul, quantumAction_F, quantumAction_F, map_one,
    quantumAction_K_inv]
  rfl

/-- The action of `F_i ⊗̂ 1 + K_i ⊗̂ F_i`. -/
theorem tensorAction_F_inv (i : ι) :
    tensorAction hB M N (Hadic.tmul ℂ (UhB.F ℂ D (C τ) i) 1 +
      Hadic.tmul ℂ (UhB.K ℂ D (C τ) i : UhB ℂ D (C τ)) (UhB.F ℂ D (C τ) i)) =
        tensorFInv M N i := by
  refine (map_add (tensorAction hB M N) _ _).trans ?_
  rw [tensorAction_tmul, tensorAction_tmul, quantumAction_F, quantumAction_F, map_one,
    quantumAction_K]
  rfl

variable [Fintype ι]

section RootPart

variable {hC : D.IsFiniteType} {Θ : Hadic.completedTensor ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ))}
  (hΘ : UhB.IsDrinfeldRMatrix ℂ D (C τ) hC (↑(UhB.diagonalPart ℂ D (C τ) hC) * Θ))

include hΘ

/-- The root part `Θ` of the R-matrix `D Θ` carries the coproduct of `F_i` to the one at `q⁻¹`. -/
theorem rootPart_mul_comul_F (i : ι) :
    Θ * UhB.drinfeldJimboComul ℂ D (C τ) (UhB.F ℂ D (C τ) i) =
      (Hadic.tmul ℂ (UhB.F ℂ D (C τ) i) 1 +
        Hadic.tmul ℂ (UhB.K ℂ D (C τ) i : UhB ℂ D (C τ)) (UhB.F ℂ D (C τ) i)) * Θ := by
  have e : Hadic.completedTensorComm ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ))
      (UhB.drinfeldJimboComul ℂ D (C τ) (UhB.F ℂ D (C τ) i)) =
        UhB.comul ℂ D (C τ) (UhB.F ℂ D (C τ) i) := by
    rw [UhB.drinfeldJimboComul_eq]
    exact Hadic.completedTensorComm_completedTensorComm ℂ _
  refine mul_eq_mul_of_conj (UhB.diagonalPart ℂ D (C τ) hC)
    (hΘ.isUniversalRMatrix.mul_comul (UhB.F ℂ D (C τ) i)) ?_
  rw [e]
  exact UhB.cartan_mul_comul_F ℂ (C τ) hC.isUnit_det_pairing i

/-- The root part fixes the tensors whose first factor is killed by the `E i`. -/
theorem rootPart_apply {v : M.M} (hv : ∀ i, M.E i v = 0) (w : N.M) :
    tensorAction hB M N Θ (v ⊗ₜ w) = v ⊗ₜ w := by
  obtain ⟨Θ', hΘ', h⟩ := hΘ.exists_eq_diagonalPart_mul
  obtain rfl : Θ = Θ' := (UhB.diagonalPart ℂ D (C τ) hC).isUnit.mul_left_cancel h
  have h0 := eq_zero_of_mem_closure_span
    (LinearMap.applyₗ (v ⊗ₜ[ℂ⟦X⟧] w) ∘ₗ (tensorAction hB M N).toLinearMap) (fun x hx => ?_) hΘ'
  · rw [map_sub, sub_eq_zero] at h0
    refine Eq.trans h0 ?_
    change tensorAction hB M N 1 (v ⊗ₜ w) = _
    rw [map_one, Module.End.one_apply]
  · obtain ⟨l, l', hl, -, rfl⟩ := hx
    obtain ⟨l, i, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hl
    change tensorAction hB M N _ (v ⊗ₜ w) = 0
    rw [tensorAction_tmul, TensorProduct.map_tmul, List.concat_eq_append, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, map_mul, Module.End.mul_apply,
      quantumAction_E, hv, map_zero, zero_tmul]

/-- The root part carries the action of `F i` to the one at `q⁻¹`. -/
theorem rootPart_mul_tensorF (i : ι) : tensorAction hB M N Θ * tensorF M N i =
    tensorFInv M N i * tensorAction hB M N Θ := by
  rw [← tensorAction_comul_F hB, ← tensorAction_F_inv hB]
  exact (map_mul (tensorAction hB M N) _ _).symm.trans
    ((congrArg (tensorAction hB M N) (rootPart_mul_comul_F hΘ i)).trans
      (map_mul (tensorAction hB M N) _ _))

/-- The braiding is the root part followed by `v ⊗ w ↦ q ^ (l, m) w ⊗ v`. -/
theorem braiding_eq_cartanSwap (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    ((rMatrixBraided Λ B α).braiding M N).hom.hom z =
      cartanSwap M N (tensorAction hB M N Θ z) := by
  let f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M :=
    ((rMatrixBraided Λ B α).braiding M N).hom.hom
  suffices h : f = cartanSwap M N ∘ₗ tensorAction hB M N Θ from LinearMap.congr_fun h z
  refine ext_of_singular Set.univ (T := tensorF N M)
    (fun j _ => ((rMatrixBraided Λ B α).braiding M N).hom.comm_F j) (fun j _ => ?_)
    fun l m v w hv hs hw => ?_
  · exact (congrArg (cartanSwap M N ∘ₗ ·) (rootPart_mul_tensorF hB hΘ j)).trans
      (congrArg (· ∘ₗ tensorAction hB M N Θ) (cartanSwap_comp_tensorFInv M N j))
  · rw [LinearMap.comp_apply, rootPart_apply hB hΘ (fun i => hs i trivial), cartanSwap_tmul hv hw]
    exact (isRMatrixBraiding_braiding Λ B α M N).1 l m v w hv (fun i => hs i trivial) hw

end RootPart

section Semisimple

variable (M N) (hC : D.IsFiniteType)

/-- The Cartan part `D` of the universal R-matrix acts as the exponential of a tensor of coroots. -/
theorem tensorAction_diagonalPart : tensorAction hB M N ↑(UhB.diagonalPart ℂ D (C τ) hC) =
    Hadic.exp ℂ ((X : ℂ⟦X⟧) • ∑ p : ι × ι, TensorProduct.map
      (M.H ((τ * (D.d p.1 * UhB.rMatrix.invPairing D p.1 p.2 * D.d p.2 : ℚ)) •
        simpleCoroot B α p.1)) (N.H (simpleCoroot B α p.2))) := by
  have e : (↑(UhB.diagonalPart ℂ D (C τ) hC) :
      Hadic.completedTensor ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ))) =
        Hadic.exp ℂ ((X : ℂ⟦X⟧) • (C τ : ℂ⟦X⟧) • UhB.rMatrix.cartanExponent ℂ D (C τ)) :=
    congrArg (Hadic.exp ℂ) (mul_smul _ _ _)
  rw [e, Hadic.map_exp_smul]
  congr 2
  have h (i j : ι) : tensorAction hB M N ((C (algebraMap ℚ ℂ
      (D.d i * UhB.rMatrix.invPairing D i j * D.d j)) : ℂ⟦X⟧) •
        Hadic.tmul ℂ (UhB.H ℂ D (C τ) i) (UhB.H ℂ D (C τ) j)) =
      (C ((D.d i * UhB.rMatrix.invPairing D i j * D.d j : ℚ) : ℂ) : ℂ⟦X⟧) • TensorProduct.map
        (M.H (simpleCoroot B α i)) (N.H (simpleCoroot B α j)) := by
    refine (map_smul (tensorAction hB M N) _ _).trans ?_
    rw [tensorAction_tmul, quantumAction_H, quantumAction_H]
    rfl
  refine (map_smul (tensorAction hB M N) _ _).trans ?_
  rw [UhB.rMatrix.cartanExponent, Fintype.sum_prod_type, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h, map_smulₛₗ, TensorProduct.map_smul_left, smul_smul, ← map_mul]

include hC hB in
omit [Fact (∀ i, α i ∈ Λ)] in
/-- If the simple roots span the dual of `𝔥`, this tensor of coroots is the Casimir tensor. -/
theorem form_eq_sum_coroot (hα : Submodule.span ℂ (Set.range α) = ⊤) (l m : Module.Dual ℂ 𝔥) :
    B l m = ∑ p : ι × ι,
      l ((τ * (D.d p.1 * UhB.rMatrix.invPairing D p.1 p.2 * D.d p.2 : ℚ)) •
        simpleCoroot B α p.1) * m (simpleCoroot B α p.2) := by
  let g : Module.Dual ℂ 𝔥 →ₗ[ℂ] ℂ := ∑ p : ι × ι, m (simpleCoroot B α p.2) • Module.Dual.eval ℂ 𝔥
    ((τ * (D.d p.1 * UhB.rMatrix.invPairing D p.1 p.2 * D.d p.2 : ℚ)) • simpleCoroot B α p.1)
  have h : B.flip m = g := LinearMap.ext_on_range hα fun a => by
    have h1 (j : ι) : ∑ i, ((D.d i * UhB.rMatrix.invPairing D i j * D.d j : ℚ) : ℂ) *
        D.cartan i a = if j = a then (D.d a : ℂ) else 0 := by
      have h2 := congrArg (fun c : ℚ => ((c * D.d j : ℚ) : ℂ))
        (UhB.rMatrix.sum_invPairing_mul_cartan hC.isUnit_det_pairing j a)
      simp only [Finset.sum_mul, Rat.cast_sum] at h2
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (h2.trans ?_)
      · push_cast
        ring
      · split_ifs with hj
        · simp [hj]
        · simp
    have h2 : g (α a) = ∑ j, m (simpleCoroot B α j) * (τ * ∑ i, ((D.d i *
        UhB.rMatrix.invPairing D i j * D.d j : ℚ) : ℂ) * D.cartan i a) := by
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, Module.Dual.eval_apply, map_smul,
        smul_eq_mul, root_simpleCoroot hB, Fintype.sum_prod_type_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
    rw [h2]
    refine (root_apply a m).trans ?_
    rw [half_root_self hB]
    ring
  refine (LinearMap.congr_fun h l).trans ?_
  simp [g, mul_comm]

end Semisimple

/-- **The braiding is the flip after the universal R-matrix**: on the representations of `U_ħ(𝔤)`,
for `𝔤` semisimple, it is `v ⊗ w ↦ flip (R (v ⊗ w))` with Drinfeld's universal R-matrix `R` in
`U_ħ(𝔤) ⊗̂ U_ħ(𝔤)`. -/
theorem braiding_eq_comm_rMatrix {D : CartanDatum ι} {hC : D.IsFiniteType} {τ : ℂ}
    (hB : ∀ i j, B (α i) (α j) = τ * D.pairing i j) (hα : Submodule.span ℂ (Set.range α) = ⊤)
    {R : Hadic.completedTensor ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ))}
    (hR : UhB.IsDrinfeldRMatrix ℂ D (C τ) hC R) (M N : HadicWeightRep Λ B α) (v : M.M) (w : N.M) :
    ((rMatrixBraided Λ B α).braiding M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
      TensorProduct.comm ℂ⟦X⟧ M.M N.M (tensorAction hB M N R (v ⊗ₜ w)) := by
  obtain ⟨Θ, -, rfl⟩ := hR.exists_eq_diagonalPart_mul
  rw [braiding_eq_cartanSwap hB hR, ← comm_exp_casimir M N _ _ (form_eq_sum_coroot hB hC hα),
    ← tensorAction_diagonalPart hB M N hC]
  refine congrArg (TensorProduct.comm ℂ⟦X⟧ M.M N.M) ?_
  exact (LinearMap.congr_fun (map_mul (tensorAction hB M N) _ _) (v ⊗ₜ w)).symm

/-- **The braiding for a reductive `𝔤`** is the flip after the universal R-matrix `exp (ħ t) Θ`:
here `t = ∑ x j ⊗ y j` is the Casimir tensor of the form on the Cartan subalgebra `𝔥`, and `D Θ` is
Drinfeld's universal R-matrix of the derived algebra, with the Cartan part `D`. -/
theorem braiding_eq_comm_exp_casimir {D : CartanDatum ι} {hC : D.IsFiniteType} {τ : ℂ}
    (hB : ∀ i j, B (α i) (α j) = τ * D.pairing i j) {J : Type*} [Fintype J] (x y : J → 𝔥)
    (ht : ∀ l m, B l m = ∑ j, l (x j) * m (y j))
    {Θ : Hadic.completedTensor ℂ (UhB ℂ D (C τ)) (UhB ℂ D (C τ))}
    (hΘ : UhB.IsDrinfeldRMatrix ℂ D (C τ) hC (UhB.diagonalPart ℂ D (C τ) hC * Θ))
    (M N : HadicWeightRep Λ B α) (v : M.M) (w : N.M) :
    ((rMatrixBraided Λ B α).braiding M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) =
      TensorProduct.comm ℂ⟦X⟧ M.M N.M (Hadic.exp ℂ
        ((X : ℂ⟦X⟧) • ∑ j, TensorProduct.map (M.H (x j)) (N.H (y j)))
          (tensorAction hB M N Θ (v ⊗ₜ w))) :=
  (braiding_eq_cartanSwap hB hΘ _).trans (comm_exp_casimir M N x y ht _).symm

/-- The ordered product of the `q`-exponentials of the root vectors is Drinfeld's universal
R-matrix. -/
theorem isDrinfeldRMatrix_multiplicativeRMatrix {D : CartanDatum ι} (hC : D.IsFiniteType) {τ : ℂ}
    (hτ : τ ≠ 0) {w : List ι} (hw : D.IsLongestWord w) :
    UhB.IsDrinfeldRMatrix ℂ D (C τ) hC (UhB.multiplicativeRMatrix ℂ D (C τ) hC w) where
  isUniversalRMatrix := by
    have h := UhB.isUniversalRMatrix_completedTensorComm_rMatrixOp ℂ D hC hτ.isUnit hw
    rwa [← UhB.drinfeldJimboComul_eq, UhB.completedTensorComm_rMatrixOp] at h
  exists_eq_diagonalPart_mul := UhB.hasDrinfeldForm_multiplicativeRMatrix ℂ D (C τ) hC
    (by rwa [constantCoeff_C]) hw.1

end FurtherNotions

end

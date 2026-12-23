/-
The representation of the dual algebra of a coalgebra on a right comodule.
-/
import Canon.Hopf.Dual

/-!
# Comodules as representations of the dual algebra

Let `C` be a coalgebra over a commutative semiring `R` and `π : V → V ⊗ C` a right coaction on an
`R`-module `V`: coassociative, `(π ⊗ id) ∘ π = (id ⊗ Δ) ∘ π`, and counital, `(id ⊗ ε) ∘ π = id`.
A linear form `φ` on `C` acts on `V` as `(id ⊗ φ) ∘ π`, and this makes `V` a representation of the
dual algebra `Hopf.Dual R C`, the linear forms with the convolution product.

* `Hopf.Dual.comoduleAct π φ`: the endomorphism `(id ⊗ φ) ∘ π` of `V`.
* `Hopf.Dual.comoduleRep π hπ hε`: the representation `φ ↦ (id ⊗ φ) ∘ π` of `Hopf.Dual R C`.
-/

open scoped TensorProduct

namespace Hopf.Dual

variable {R C V : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid V] [Module R V]

/-- The action of a linear form `φ` on a coalgebra `C` through a coaction `π : V → V ⊗ C`: the
endomorphism `(id ⊗ φ) ∘ π` of `V`, as a linear map in `φ`. -/
def comoduleAct (π : V →ₗ[R] V ⊗[R] C) : Dual R C →ₗ[R] Module.End R V where
  toFun φ := (TensorProduct.rid R V).toLinearMap ∘ₗ LinearMap.lTensor V (linearEquiv R C φ) ∘ₗ π
  map_add' φ ψ := by
    rw [map_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c φ := by
    rw [map_smul, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl

/-- A linear form `φ` acts on `v` as `(id ⊗ φ) (π v)`. -/
theorem comoduleAct_apply (π : V →ₗ[R] V ⊗[R] C) (φ : Dual R C) (v : V) :
    comoduleAct π φ v =
      TensorProduct.rid R V (LinearMap.lTensor V (linearEquiv R C φ) (π v)) :=
  rfl

/-- The convolution product of two forms, evaluated on the second leg of `(π ⊗ id) t` after
reassociating, is the action of the first form on the action of the second. -/
theorem rid_lTensor_mul_assoc_rTensor (π : V →ₗ[R] V ⊗[R] C) (φ ψ : Dual R C) (t : V ⊗[R] C) :
    TensorProduct.rid R V (LinearMap.lTensor V
      (LinearMap.mul' R R ∘ₗ TensorProduct.map (linearEquiv R C φ) (linearEquiv R C ψ))
      (TensorProduct.assoc R V C C (LinearMap.rTensor C π t))) =
    comoduleAct π φ (TensorProduct.rid R V (LinearMap.lTensor V (linearEquiv R C ψ) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v c =>
    rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul,
      comoduleAct_apply]
    induction π v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, smul_add, ha, hb]
    | tmul w d =>
      simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul]
      rw [mul_comm, mul_smul]

variable [Coalgebra R C]

/-- The representation of the dual algebra `Hopf.Dual R C` of a coalgebra `C` on a right
comodule `V`, with coassociative and counital coaction `π`: a linear form `φ` acts as
`(id ⊗ φ) ∘ π`. -/
noncomputable def comoduleRep (π : V →ₗ[R] V ⊗[R] C)
    (hπ : (TensorProduct.assoc R V C C).toLinearMap ∘ₗ LinearMap.rTensor C π ∘ₗ π =
      LinearMap.lTensor V (Coalgebra.comul (R := R) (A := C)) ∘ₗ π)
    (hε : (TensorProduct.rid R V).toLinearMap ∘ₗ
      LinearMap.lTensor V (Coalgebra.counit (R := R) (A := C)) ∘ₗ π = LinearMap.id) :
    Dual R C →ₐ[R] Module.End R V :=
  AlgHom.ofLinearMap (comoduleAct π)
    (by
      ext v
      have h1 : linearEquiv R C (1 : Dual R C) = Coalgebra.counit (R := R) (A := C) :=
        LinearMap.ext fun c => by
          change (1 : WithConv (C →ₗ[R] R)).ofConv c = _
          simp
      rw [comoduleAct_apply, h1]
      exact LinearMap.congr_fun hε v)
    (fun φ ψ => by
      ext v
      rw [Module.End.mul_apply, comoduleAct_apply, comoduleAct_apply (φ := ψ),
        ← rid_lTensor_mul_assoc_rTensor]
      have h := LinearMap.congr_fun hπ v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      rw [h, ← LinearMap.comp_apply (LinearMap.lTensor V _) (LinearMap.lTensor V _),
        ← LinearMap.lTensor_comp]
      rfl)

/-- In the representation of the dual algebra on a comodule, `φ` acts on `v` as
`(id ⊗ φ) (π v)`. -/
theorem comoduleRep_apply (π : V →ₗ[R] V ⊗[R] C)
    (hπ : (TensorProduct.assoc R V C C).toLinearMap ∘ₗ LinearMap.rTensor C π ∘ₗ π =
      LinearMap.lTensor V (Coalgebra.comul (R := R) (A := C)) ∘ₗ π)
    (hε : (TensorProduct.rid R V).toLinearMap ∘ₗ
      LinearMap.lTensor V (Coalgebra.counit (R := R) (A := C)) ∘ₗ π = LinearMap.id)
    (φ : Dual R C) (v : V) :
    comoduleRep π hπ hε φ v =
      TensorProduct.rid R V (LinearMap.lTensor V (linearEquiv R C φ) (π v)) :=
  rfl

end Hopf.Dual

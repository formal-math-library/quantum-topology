/-
The maps `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` attached to an action of the linear forms on `H`.
-/
import Canon.Lemmas.Hopf.DoubleCenter.Action
import Canon.Lemmas.Hopf.Representation

/-!
# The half-braiding of a representation of the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field `k`, let `V` be a vector space with an
algebra map `φ` from the linear forms on `H` into its endomorphisms, and let `σ` be a
representation of `H` on `X`. For a basis `eᵢ` of `H` with coordinate forms `eⁱ`, the map
`halfMap φ σ : X ⊗ V → V ⊗ X` is `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`.

## Main results

* `Hopf.DrinfeldDouble.halfMap_natural`, `Hopf.DrinfeldDouble.halfMap_tensorRep_tmul`:
  naturality and the hexagon.
* `Hopf.DrinfeldDouble.halfEquiv`: the map is invertible, with inverse
  `v ⊗ x ↦ ∑ S eᵢ x ⊗ eⁱ v`.
* `Hopf.DrinfeldDouble.isRepHom_halfMap`, `Hopf.DrinfeldDouble.crossed_of_isRepHom`: the map is a
  homomorphism of representations for every `σ` if and only if the pair is crossed; it is enough
  to test the regular representation.
-/

open TensorProduct Coalgebra HopfAlgebra

noncomputable section

namespace Hopf

namespace DrinfeldDouble

section Basis

variable (k H : Type*) [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- The vectors of a fixed basis of `H`. -/
def basisVec (i : Fin (Module.finrank k H)) : H :=
  Module.finBasis k H i

/-- The coordinate forms of the fixed basis of `H`. -/
def basisForm (i : Fin (Module.finrank k H)) : Dual k H :=
  (Dual.linearEquiv k H).symm ((Module.finBasis k H).coord i)

variable {k H}

/-- `∑ eⁱ x • eᵢ = x`. -/
theorem sum_basisForm_smul_basisVec (x : H) :
    ∑ i, basisForm k H i x • basisVec k H i = x :=
  (Module.finBasis k H).sum_repr x

/-- `∑ f eᵢ • eⁱ = f`. -/
theorem sum_apply_smul_basisForm (f : Dual k H) :
    ∑ i, f (basisVec k H i) • basisForm k H i = f := by
  apply (Dual.linearEquiv k H).injective
  refine LinearMap.ext fun x => ?_
  conv_rhs => rw [← sum_basisForm_smul_basisVec (k := k) x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Sliding a linear map through the canonical element: if `g i = eⁱ ∘ θ`, then
`∑ eⁱ ⊗ θ eᵢ = ∑ g i ⊗ eᵢ`, after any pair of linear maps. -/
theorem sum_tmul_basisVec_slide {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (ψ : Dual k H →ₗ[k] M) (χ : H →ₗ[k] N) (θ : H → H)
    (g : Fin (Module.finrank k H) → Dual k H) (hg : ∀ i x, g i x = basisForm k H i (θ x)) :
    ∑ i, ψ (basisForm k H i) ⊗ₜ[k] χ (θ (basisVec k H i)) =
      ∑ i, ψ (g i) ⊗ₜ[k] χ (basisVec k H i) := by
  have h1 : ∀ i, ψ (basisForm k H i) ⊗ₜ[k] χ (θ (basisVec k H i)) =
      ∑ j, g j (basisVec k H i) • (ψ (basisForm k H i) ⊗ₜ[k] χ (basisVec k H j)) := fun i => by
    conv_lhs => rw [← sum_basisForm_smul_basisVec (k := k) (θ (basisVec k H i))]
    simp only [map_sum, map_smul, tmul_sum, tmul_smul, hg]
  have h2 : ∀ j, ψ (g j) ⊗ₜ[k] χ (basisVec k H j) =
      ∑ i, g j (basisVec k H i) • (ψ (basisForm k H i) ⊗ₜ[k] χ (basisVec k H j)) := fun j => by
    conv_lhs => rw [← sum_apply_smul_basisForm (k := k) (g j)]
    simp only [map_sum, map_smul, sum_tmul, smul_tmul']
  simp only [h1, h2]
  exact Finset.sum_comm

/-- `∑ Φ eⁱ ⊗ Δ eᵢ = ∑ Φ (eⁱ * eʲ) ⊗ (eᵢ ⊗ eⱼ)`, after any pair of linear maps. -/
theorem sum_sum_tmul_mul [Coalgebra k H] {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (ψ : Dual k H →ₗ[k] M) (Φ : H ⊗[k] H →ₗ[k] N) :
    ∑ i, ∑ j, ψ (basisForm k H i * basisForm k H j) ⊗ₜ[k]
        Φ (basisVec k H i ⊗ₜ[k] basisVec k H j) =
      ∑ l, ψ (basisForm k H l) ⊗ₜ[k] Φ (Coalgebra.comul (basisVec k H l)) := by
  have hz : ∀ z : H ⊗[k] H, ∑ i, ∑ j,
      Dual.dualDistrib k H (basisForm k H i ⊗ₜ[k] basisForm k H j) z •
        (basisVec k H i ⊗ₜ[k] basisVec k H j) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, add_smul, Finset.sum_add_distrib, hs, ht]
    | tmul u v =>
      conv_rhs => rw [← sum_basisForm_smul_basisVec (k := k) u,
        ← sum_basisForm_smul_basisVec (k := k) v]
      simp only [Dual.dualDistrib_tmul, sum_tmul, tmul_sum, smul_tmul_smul]
      exact Finset.sum_comm
  have h1 : ∀ l, ψ (basisForm k H l) ⊗ₜ[k] Φ (Coalgebra.comul (basisVec k H l)) =
      ∑ i, ∑ j, (basisForm k H i * basisForm k H j) (basisVec k H l) •
        (ψ (basisForm k H l) ⊗ₜ[k] Φ (basisVec k H i ⊗ₜ[k] basisVec k H j)) := fun l => by
    conv_lhs => rw [← hz (Coalgebra.comul (basisVec k H l))]
    simp only [map_sum, map_smul, tmul_sum, tmul_smul, ← Dual.mul_apply_eq_dualDistrib]
  have h2 : ∀ i j, ψ (basisForm k H i * basisForm k H j) ⊗ₜ[k]
        Φ (basisVec k H i ⊗ₜ[k] basisVec k H j) =
      ∑ l, (basisForm k H i * basisForm k H j) (basisVec k H l) •
        (ψ (basisForm k H l) ⊗ₜ[k] Φ (basisVec k H i ⊗ₜ[k] basisVec k H j)) := fun i j => by
    conv_lhs => rw [← sum_apply_smul_basisForm (k := k) (basisForm k H i * basisForm k H j)]
    simp only [map_sum, map_smul, sum_tmul, smul_tmul']
  simp only [h1, h2]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end Basis

variable {k H V X Y : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The map `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x`. -/
def halfMap (φ : Dual k H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k X) :
    X ⊗[k] V →ₗ[k] V ⊗[k] X :=
  (∑ i, TensorProduct.map (φ (basisForm k H i)) (σ (basisVec k H i))) ∘ₗ
    (TensorProduct.comm k X V).toLinearMap

/-- The map `v ⊗ x ↦ ∑ S eᵢ x ⊗ eⁱ v`. -/
def halfMapInv (φ : Dual k H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k X) :
    V ⊗[k] X →ₗ[k] X ⊗[k] V :=
  (∑ i, TensorProduct.map (σ (HopfAlgebra.antipode k (basisVec k H i))) (φ (basisForm k H i))) ∘ₗ
    (TensorProduct.comm k V X).toLinearMap

variable (φ : Dual k H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k X)

/-- The formula for the half-braiding. -/
theorem halfMap_tmul (x : X) (v : V) :
    halfMap φ σ (x ⊗ₜ[k] v) =
      ∑ i, φ (basisForm k H i) v ⊗ₜ[k] σ (basisVec k H i) x := by
  simp [halfMap]

/-- The formula for the inverse half-braiding. -/
theorem halfMapInv_tmul (v : V) (x : X) :
    halfMapInv φ σ (v ⊗ₜ[k] x) =
      ∑ i, σ (HopfAlgebra.antipode k (basisVec k H i)) x ⊗ₜ[k] φ (basisForm k H i) v := by
  simp [halfMapInv]

/-- The half-braiding is natural in the representation of `H`. -/
theorem halfMap_natural {σ' : H →ₐ[k] Module.End k Y} {g : X →ₗ[k] Y} (hg : IsRepHom σ σ' g) :
    halfMap φ σ' ∘ₗ g.rTensor V = g.lTensor V ∘ₗ halfMap φ σ := by
  refine TensorProduct.ext' fun x v => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, halfMap_tmul, map_sum,
    LinearMap.lTensor_tmul, hg.apply]

/-- The half-braiding is natural in the space with the action of the linear forms. -/
theorem halfMap_natural_left {W : Type*} [AddCommGroup W] [Module k W]
    {φ' : Dual k H →ₐ[k] Module.End k W} {g : V →ₗ[k] W} (hg : IsRepHom φ φ' g) :
    halfMap φ' σ ∘ₗ g.lTensor X = g.rTensor X ∘ₗ halfMap φ σ := by
  refine TensorProduct.ext' fun x v => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, halfMap_tmul, map_sum,
    LinearMap.rTensor_tmul, hg.apply]

/-- The half-braiding at a tensor product is the composite of the half-braidings at the
factors. -/
theorem halfMap_tensorRep_tmul (τ : H →ₐ[k] Module.End k Y) (x : X) (y : Y) (v : V) :
    halfMap φ (tensorRep σ τ) ((x ⊗ₜ[k] y) ⊗ₜ[k] v) =
      TensorProduct.assoc k V X Y ((halfMap φ σ).rTensor Y
        ((TensorProduct.assoc k X V Y).symm (x ⊗ₜ[k] halfMap φ τ (y ⊗ₜ[k] v)))) := by
  have hM := sum_sum_tmul_mul (k := k) (H := H) (LinearMap.applyₗ v ∘ₗ φ.toLinearMap)
    (TensorProduct.map ((σ.toLinearMap).flip x) ((τ.toLinearMap).flip y))
  have hrhs : TensorProduct.assoc k V X Y ((halfMap φ σ).rTensor Y
        ((TensorProduct.assoc k X V Y).symm (x ⊗ₜ[k] halfMap φ τ (y ⊗ₜ[k] v)))) =
      ∑ i, ∑ j, φ (basisForm k H i * basisForm k H j) v ⊗ₜ[k]
        (σ (basisVec k H i) x ⊗ₜ[k] τ (basisVec k H j) y) := by
    simp only [halfMap_tmul, tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
      LinearMap.rTensor_tmul, sum_tmul, TensorProduct.assoc_tmul, map_mul, Module.End.mul_apply]
    exact Finset.sum_comm
  rw [hrhs, halfMap_tmul]
  refine Eq.trans ?_ hM.symm
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [tensorRep_eq_sum, ← (ℛ k (basisVec k H l)).eq]
  simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, LinearMap.flip_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply]

/-- The inverse half-braiding is a left inverse. -/
theorem halfMapInv_comp_halfMap : halfMapInv φ σ ∘ₗ halfMap φ σ = LinearMap.id := by
  refine TensorProduct.ext' fun x v => ?_
  have hM := sum_sum_tmul_mul (k := k) (H := H) (LinearMap.applyₗ v ∘ₗ φ.toLinearMap)
    ((σ.toLinearMap).flip x ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H)
  have hM' := congr(TensorProduct.comm k V X $hM)
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mul'_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    LinearMap.applyₗ_apply_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply, map_mul,
    Module.End.mul_apply] at hM'
  simp only [LinearMap.comp_apply, LinearMap.id_apply, halfMap_tmul, halfMapInv_tmul, map_sum]
  rw [Finset.sum_comm, hM']
  have h1 : x ⊗ₜ[k] φ (∑ l, Coalgebra.counit (R := k) (basisVec k H l) • basisForm k H l) v =
      x ⊗ₜ[k] v := by
    have : ∑ l, Coalgebra.counit (R := k) (basisVec k H l) • basisForm k H l = 1 :=
      (Finset.sum_congr rfl fun i _ => by rw [Dual.one_apply]).trans
        (sum_apply_smul_basisForm (k := k) (1 : Dual k H))
    rw [this, map_one]; rfl
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, tmul_sum] at h1
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h1
  rw [AlgHom.commutes, Module.algebraMap_end_apply, smul_tmul]

/-- The inverse half-braiding is a right inverse. -/
theorem halfMap_comp_halfMapInv : halfMap φ σ ∘ₗ halfMapInv φ σ = LinearMap.id := by
  refine TensorProduct.ext' fun v x => ?_
  have hM := sum_sum_tmul_mul (k := k) (H := H) (LinearMap.applyₗ v ∘ₗ φ.toLinearMap)
    ((σ.toLinearMap).flip x ∘ₗ LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H)
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply,
    HopfAlgebra.mul_antipode_lTensor_comul_apply, map_mul, Module.End.mul_apply] at hM
  simp only [LinearMap.comp_apply, LinearMap.id_apply, halfMap_tmul, halfMapInv_tmul, map_sum]
  rw [Finset.sum_comm, hM]
  have h1 : φ (∑ l, Coalgebra.counit (R := k) (basisVec k H l) • basisForm k H l) v ⊗ₜ[k] x =
      v ⊗ₜ[k] x := by
    have : ∑ l, Coalgebra.counit (R := k) (basisVec k H l) • basisForm k H l = 1 :=
      (Finset.sum_congr rfl fun i _ => by rw [Dual.one_apply]).trans
        (sum_apply_smul_basisForm (k := k) (1 : Dual k H))
    rw [this, map_one]; rfl
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_tmul] at h1
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h1
  rw [AlgHom.commutes, Module.algebraMap_end_apply, ← smul_tmul]

/-- The half-braiding as a linear equivalence. -/
def halfEquiv : X ⊗[k] V ≃ₗ[k] V ⊗[k] X :=
  LinearEquiv.ofLinearMap (halfMap φ σ) (halfMapInv φ σ) (halfMap_comp_halfMapInv φ σ)
    (halfMapInv_comp_halfMap φ σ)

variable {φ} {ρ : H →ₐ[k] Module.End k V}

/-- For a crossed pair the half-braiding is a homomorphism of representations. -/
theorem isRepHom_halfMap (hρφ : Crossed ρ φ) :
    IsRepHom (tensorRep σ ρ) (tensorRep ρ σ) (halfMap φ σ) := by
  intro h
  refine TensorProduct.ext' fun x v => ?_
  set R := ℛ k h
  have hl : ∀ j, ∑ i, φ (basisForm k H i) (ρ (R.right j) v) ⊗ₜ[k]
        σ (basisVec k H i * R.left j) x =
      ∑ i, φ (Hopf.translate k 1 (R.left j) (basisForm k H i)) (ρ (R.right j) v) ⊗ₜ[k]
        σ (basisVec k H i) x := fun j =>
    sum_tmul_basisVec_slide (LinearMap.applyₗ (ρ (R.right j) v) ∘ₗ φ.toLinearMap)
      (σ.toLinearMap.flip x) (· * R.left j) _ (fun i y => by simp)
  have hr : ∀ j, ∑ i, ρ (R.left j) (φ (basisForm k H i) v) ⊗ₜ[k]
        σ (R.right j * basisVec k H i) x =
      ∑ i, ρ (R.left j) (φ (Hopf.translate k (R.right j) 1 (basisForm k H i)) v) ⊗ₜ[k]
        σ (basisVec k H i) x := fun j =>
    sum_tmul_basisVec_slide (ρ (R.left j) ∘ₗ LinearMap.applyₗ v ∘ₗ φ.toLinearMap)
      (σ.toLinearMap.flip x) (R.right j * ·) _ (fun i y => by simp)
  calc halfMap φ σ (tensorRep σ ρ h (x ⊗ₜ[k] v))
      = ∑ j ∈ R.index, ∑ i, φ (basisForm k H i) (ρ (R.right j) v) ⊗ₜ[k]
          σ (basisVec k H i * R.left j) x := by
        rw [tensorRep_eq_sum]
        simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, halfMap_tmul, map_mul,
          Module.End.mul_apply, R]
    _ = ∑ i, (∑ j ∈ R.index, φ (Hopf.translate k 1 (R.left j) (basisForm k H i)) *
          ρ (R.right j)) v ⊗ₜ[k] σ (basisVec k H i) x := by
        simp only [hl, LinearMap.sum_apply, sum_tmul, Module.End.mul_apply]
        exact Finset.sum_comm
    _ = ∑ i, (∑ j ∈ R.index, ρ (R.left j) *
          φ (Hopf.translate k (R.right j) 1 (basisForm k H i))) v ⊗ₜ[k]
            σ (basisVec k H i) x :=
        Finset.sum_congr rfl fun i _ => by rw [← hρφ h (basisForm k H i)]
    _ = ∑ j ∈ R.index, ∑ i, ρ (R.left j) (φ (basisForm k H i) v) ⊗ₜ[k]
          σ (R.right j * basisVec k H i) x := by
        simp only [hr, LinearMap.sum_apply, sum_tmul, Module.End.mul_apply]
        exact Finset.sum_comm
    _ = tensorRep ρ σ h (halfMap φ σ (x ⊗ₜ[k] v)) := by
        rw [tensorRep_eq_sum]
        simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, halfMap_tmul, map_mul,
          Module.End.mul_apply, R]
        exact Finset.sum_comm

/-- Contracting the second leg of the half-braiding at the regular representation with a linear
form gives the action of the form. -/
theorem lid_halfMap_eq (e : H ≃ₗ[k] X) (he : IsRepHom (Algebra.lmul k H) σ e.toLinearMap)
    (f : Dual k H) (v : V) :
    TensorProduct.rid k V ((Dual.linearEquiv k H f ∘ₗ e.symm.toLinearMap).lTensor V
      (halfMap φ σ (e 1 ⊗ₜ[k] v))) = φ f v := by
  have he' : ∀ a : H, σ a (e 1) = e a := fun a => by
    simpa using (he.apply a (1 : H)).symm
  conv_rhs => rw [← sum_apply_smul_basisForm (k := k) f]
  simp only [halfMap_tmul, map_sum, LinearMap.lTensor_tmul, LinearMap.comp_apply, he',
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- A pair whose half-braiding at the regular representation is a homomorphism of representations
is crossed. -/
theorem crossed_of_isRepHom (e : H ≃ₗ[k] X) (he : IsRepHom (Algebra.lmul k H) σ e.toLinearMap)
    (hm : IsRepHom (tensorRep σ ρ) (tensorRep ρ σ) (halfMap φ σ)) : Crossed ρ φ := by
  intro h f
  set R := ℛ k h
  refine LinearMap.ext fun v => ?_
  have he' : ∀ a b : H, σ a (e b) = e (a * b) := fun a b => by
    simpa using (he.apply a b).symm
  have key := congr(TensorProduct.rid k V ((Dual.linearEquiv k H f ∘ₗ e.symm.toLinearMap).lTensor V
    $(hm.apply h (e 1 ⊗ₜ[k] v))))
  simp only [tensorRep_eq_sum, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul,
    halfMap_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply, he', LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, mul_one, TensorProduct.rid_tmul] at key
  have hl : ∀ j, ∑ i, f (basisVec k H i * R.left j) • φ (basisForm k H i) (ρ (R.right j) v) =
      φ (Hopf.translate k 1 (R.left j) f) (ρ (R.right j) v) := fun j => by
    conv_rhs => rw [← sum_apply_smul_basisForm (k := k) (Hopf.translate k 1 (R.left j) f)]
    simp
  have hr : ∀ j, ∑ i, f (R.right j * basisVec k H i) • ρ (R.left j) (φ (basisForm k H i) v) =
      ρ (R.left j) (φ (Hopf.translate k (R.right j) 1 f) v) := fun j => by
    conv_rhs => rw [← sum_apply_smul_basisForm (k := k) (Hopf.translate k (R.right j) 1 f)]
    simp
  simp only [LinearMap.sum_apply, Module.End.mul_apply, ← hl, ← hr]
  exact Finset.sum_comm.trans key.symm

end DrinfeldDouble

end Hopf

/-
The braiding of representations of a quasitriangular Hopf algebra and the action of a ribbon
element, for linear maps between the underlying modules.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Ribbon

/-!
# The braiding of representations and the twist, on underlying modules

Let `A` be a Hopf algebra over `k` and let `R` be a two-tensor of `A`.  For representations of
`A` on `V` and on `W` the map `Hopf.braidMap R ρ σ : V ⊗ W → W ⊗ V` is the action of `R`
followed by the flip.  When `R` is a universal R-matrix it is a homomorphism of
representations, it is natural, it is invertible and it satisfies the two hexagon identities;
the composite of two of them is the action of the monodromy `R₂₁ R`.

A central element acts by homomorphisms of representations.  For a ribbon element `v` the
element `v⁻¹` satisfies `Δ(v⁻¹) = (v⁻¹ ⊗ v⁻¹) R₂₁ R` and `S(v⁻¹) = v⁻¹`, so that its action is
compatible with the braiding, with tensor products and with duals.

## Main definitions

* `Hopf.braidMap R ρ σ`: the braiding `v ⊗ w ↦ flip (R (v ⊗ w))`.

## Main results

* `Hopf.isRepHom_braidMap`, `Hopf.braidMap_natural`, `Hopf.braidMap_comp_extTensorRep_inverse`,
  `Hopf.extTensorRep_inverse_comp_braidMap`.
* `Hopf.braidMap_tensorRep_left`, `Hopf.braidMap_tensorRep_right`: the hexagon identities.
* `Hopf.braidMap_comp_braidMap`: the monodromy.
* `Hopf.IsRibbonElement.comul_inverse_eq_tmul_mul`, `Hopf.IsRibbonElement.tensorRep_inverse`,
  `Hopf.IsRibbonElement.dualRep_inverse`.
-/

open TensorProduct

namespace Hopf

section Algebra

variable {k A V W V' W' : Type*} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- The tensor product of two homomorphisms of representations commutes with the action of
every two-tensor. -/
theorem IsRepHom.map_comp_extTensorRep {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} {ρ' : A →ₐ[k] Module.End k V'}
    {σ' : A →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {h : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) (t : A ⊗[k] A) :
    TensorProduct.map f h ∘ₗ extTensorRep ρ σ t =
      extTensorRep ρ' σ' t ∘ₗ TensorProduct.map f h := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extTensorRep_tmul, extTensorRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      hf a, hh b]
  | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]

/-- The braiding `c : V ⊗ W → W ⊗ V` attached to a two-tensor `R = ∑ α ⊗ β` of an algebra `A`
and to representations of `A` on `V` and on `W`: the action of `R` followed by the flip,
`v ⊗ w ↦ ∑ β w ⊗ α v`. -/
noncomputable def braidMap (R : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R

/-- The braiding is additive in the two-tensor. -/
theorem braidMap_add (X Y : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    braidMap (X + Y) ρ σ = braidMap X ρ σ + braidMap Y ρ σ := by
  simp [braidMap, LinearMap.comp_add]

/-- The braiding of the zero tensor is zero. -/
theorem braidMap_zero (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidMap (0 : A ⊗[k] A) ρ σ = 0 := by
  simp [braidMap]

/-- The flip of `V ⊗ W` intertwines the action of the flip of a two-tensor on `V ⊗ W` with
the action of the two-tensor on `W ⊗ V`. -/
theorem comm_comp_extTensorRep_flip (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) (X : A ⊗[k] A) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ (TensorProduct.comm k A A X) =
      extTensorRep σ ρ X ∘ₗ (TensorProduct.comm k V W).toLinearMap := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | tmul a b =>
    ext v w
    rfl

/-- The braiding is natural: it commutes with tensor products of homomorphisms of
representations. -/
theorem braidMap_natural (R : A ⊗[k] A) {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} {ρ' : A →ₐ[k] Module.End k V'}
    {σ' : A →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {h : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) :
    braidMap R ρ' σ' ∘ₗ TensorProduct.map f h = TensorProduct.map h f ∘ₗ braidMap R ρ σ := by
  have h1 : TensorProduct.map h f ∘ₗ (TensorProduct.comm k V W).toLinearMap =
      (TensorProduct.comm k V' W').toLinearMap ∘ₗ TensorProduct.map f h := by
    ext v w
    rfl
  rw [braidMap, braidMap, LinearMap.comp_assoc, ← hf.map_comp_extTensorRep hh R,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h1]

/-- The composite of two braidings is the action of a product of two-tensors: for `R` and
`R'` the map `c_{W,V} ∘ c_{V,W}` built from `R` and `R'` is the action of `R₂₁ R'` on
`V ⊗ W`.  For `R' = R` this is the monodromy. -/
theorem braidMap_comp_braidMap (R R' : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    braidMap R σ ρ ∘ₗ braidMap R' ρ σ = extTensorRep ρ σ (TensorProduct.comm k A A R * R') := by
  have h := comm_comp_extTensorRep_flip ρ σ R
  have h1 : (TensorProduct.comm k W V).toLinearMap ∘ₗ (TensorProduct.comm k V W).toLinearMap =
      LinearMap.id := by
    ext v w
    rfl
  calc braidMap R σ ρ ∘ₗ braidMap R' ρ σ
      = (TensorProduct.comm k W V).toLinearMap ∘ₗ
          (extTensorRep σ ρ R ∘ₗ (TensorProduct.comm k V W).toLinearMap) ∘ₗ
            extTensorRep ρ σ R' := by
        simp only [braidMap, LinearMap.comp_assoc]
    _ = ((TensorProduct.comm k W V).toLinearMap ∘ₗ (TensorProduct.comm k V W).toLinearMap) ∘ₗ
          (extTensorRep ρ σ (TensorProduct.comm k A A R) * extTensorRep ρ σ R') := by
        rw [← h, Module.End.mul_eq_comp]
        simp only [LinearMap.comp_assoc]
    _ = extTensorRep ρ σ (TensorProduct.comm k A A R * R') := by
        rw [h1, ← map_mul, LinearMap.id_comp]

/-- The action of the inverse of an invertible two-tensor undoes the braiding on the
right. -/
theorem extTensorRep_inverse_comp_braidMap {R : A ⊗[k] A} (hR : IsUnit R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) ∘ₗ
      braidMap R ρ σ = LinearMap.id := by
  have h1 : (TensorProduct.comm k V W).symm.toLinearMap ∘ₗ
      (TensorProduct.comm k V W).toLinearMap = LinearMap.id := by
    ext v w
    rfl
  calc (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) ∘ₗ
        braidMap R ρ σ
      = extTensorRep ρ σ (Ring.inverse R) ∘ₗ
          ((TensorProduct.comm k V W).symm.toLinearMap ∘ₗ
            (TensorProduct.comm k V W).toLinearMap) ∘ₗ extTensorRep ρ σ R := by
        simp only [braidMap, LinearMap.comp_assoc]
    _ = extTensorRep ρ σ (Ring.inverse R) * extTensorRep ρ σ R := by
        rw [h1, LinearMap.id_comp, Module.End.mul_eq_comp]
    _ = LinearMap.id := by
        rw [← map_mul, Ring.inverse_mul_cancel _ hR, map_one]
        rfl

/-- The action of the inverse of an invertible two-tensor undoes the braiding on the left. -/
theorem braidMap_comp_extTensorRep_inverse {R : A ⊗[k] A} (hR : IsUnit R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidMap R ρ σ ∘ₗ
      (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap) =
        LinearMap.id := by
  have h1 : (TensorProduct.comm k V W).toLinearMap ∘ₗ
      (TensorProduct.comm k V W).symm.toLinearMap = LinearMap.id := by
    ext v w
    rfl
  calc braidMap R ρ σ ∘ₗ
        (extTensorRep ρ σ (Ring.inverse R) ∘ₗ (TensorProduct.comm k V W).symm.toLinearMap)
      = (TensorProduct.comm k V W).toLinearMap ∘ₗ
          (extTensorRep ρ σ R * extTensorRep ρ σ (Ring.inverse R)) ∘ₗ
            (TensorProduct.comm k V W).symm.toLinearMap := by
        simp only [braidMap, LinearMap.comp_assoc, Module.End.mul_eq_comp]
    _ = LinearMap.id := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hR, map_one]
        exact h1

/-- A central element acts by a homomorphism of representations. -/
theorem isRepHom_of_central (ρ : A →ₐ[k] Module.End k V) {z : A}
    (hz : ∀ x : A, z * x = x * z) : IsRepHom ρ ρ (ρ z) := by
  intro a
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hz a]

end Algebra

section Quasitriangular

variable {k A U V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The braiding attached to a universal R-matrix is a homomorphism of representations from
`V ⊗ W` to `W ⊗ V`.  This is where `R Δ(x) = Δᵒᵖ(x) R` is used. -/
theorem isRepHom_braidMap {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    IsRepHom (tensorRep ρ σ) (tensorRep σ ρ) (braidMap R ρ σ) := by
  intro a
  change ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R) ∘ₗ
    extTensorRep ρ σ (Coalgebra.comul a) =
      extTensorRep σ ρ (Coalgebra.comul a) ∘ₗ
        ((TensorProduct.comm k V W).toLinearMap ∘ₗ extTensorRep ρ σ R)
  rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← map_mul, hR.mul_comul, map_mul,
    Module.End.mul_eq_comp, ← LinearMap.comp_assoc, comm_comp_extTensorRep_flip,
    LinearMap.comp_assoc]

/-- The composite `(c_{U,W} ⊗ id) ∘ (id ⊗ c_{V,W})` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₂₃` on `(U ⊗ V) ⊗ W` followed by the flip. -/
theorem braidMap_rTensor_comp_lTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braidMap X ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braidMap Y σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap =
      (TensorProduct.comm k (U ⊗[k] V) W).toLinearMap ∘ₗ
        extTensorRep (extTensorRep ρ σ) τ (leg13 k X * leg23 k Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [braidMap_zero]
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [leg13, leg23, braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The composite `(id ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id)` of braidings attached to two-tensors `X`
and `Y` is the action of `X₁₃ Y₁₂` on `U ⊗ (V ⊗ W)` followed by the flip. -/
theorem braidMap_lTensor_comp_rTensor (ρ : A →ₐ[k] Module.End k U)
    (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) (X Y : A ⊗[k] A) :
    (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braidMap X ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (braidMap Y ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap =
      (TensorProduct.comm k U (V ⊗[k] W)).toLinearMap ∘ₗ
        extTensorRep ρ (extTensorRep σ τ)
          (Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight X *
            Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp [braidMap_zero]
  | add x y hx hy =>
    simp only [braidMap_add, LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add,
      map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp [braidMap_zero]
    | add x y hx hy =>
      simp only [braidMap_add, LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add,
        map_add, mul_add, hx, hy]
    | tmul c d =>
      ext u v w
      simp [braidMap, Module.endTensorEndAlgHom_apply, extTensorRep]

/-- The first hexagon identity for the braiding of representations:
`c_{U ⊗ V, W} = (c_{U,W} ⊗ id_V) ∘ (id_U ⊗ c_{V,W})`, up to the associativity isomorphisms.
This is the meaning of `(Δ ⊗ id)(R) = R₁₃ R₂₃`. -/
theorem braidMap_tensorRep_left {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R (tensorRep ρ σ) τ =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ (braidMap R ρ τ).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ (braidMap R σ τ).lTensor U ∘ₗ
          (TensorProduct.assoc k U V W).toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep (tensorRep ρ σ) τ X =
      extTensorRep (extTensorRep ρ σ) τ
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  have h : leg13 k R * leg23 k R =
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) R :=
    hR.map_comulAlgHom_id.symm
  rw [braidMap_rTensor_comp_lTensor, h, ← key]
  rfl

/-- The second hexagon identity for the braiding of representations:
`c_{U, V ⊗ W} = (id_V ⊗ c_{U,W}) ∘ (c_{U,V} ⊗ id_W)`, up to the associativity isomorphisms.
This is the meaning of `(id ⊗ Δ)(R) = R₁₃ R₁₂`. -/
theorem braidMap_tensorRep_right {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k U) (σ : A →ₐ[k] Module.End k V) (τ : A →ₐ[k] Module.End k W) :
    braidMap R ρ (tensorRep σ τ) =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ (braidMap R ρ τ).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ (braidMap R ρ σ).rTensor W ∘ₗ
          (TensorProduct.assoc k U V W).symm.toLinearMap := by
  have key : ∀ X : A ⊗[k] A, extTensorRep ρ (tensorRep σ τ) X =
      extTensorRep ρ (extTensorRep σ τ)
        (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  rw [braidMap_lTensor_comp_rTensor, ← hR.map_id_comulAlgHom, ← key]
  rfl

/-- The inverse of a universal R-matrix is `(S ⊗ id)(R)`, also as a value of
`Ring.inverse`. -/
theorem IsUniversalRMatrix.inverse_eq_antipode_rTensor {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    Ring.inverse R = (HopfAlgebra.antipode k).rTensor A R := by
  calc Ring.inverse R = Ring.inverse R * (R * (HopfAlgebra.antipode k).rTensor A R) := by
        rw [hR.mul_antipode_rTensor, mul_one]
    _ = (HopfAlgebra.antipode k).rTensor A R := by
        rw [← mul_assoc, Ring.inverse_mul_cancel R hR.isUnit, one_mul]

end Quasitriangular

section Ribbon

variable {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {R : A ⊗[k] A} {v : A}

/-- The inverse of a ribbon element is central. -/
theorem IsRibbonElement.inverse_central (hv : IsRibbonElement k R v) (x : A) :
    Ring.inverse v * x = x * Ring.inverse v :=
  ringInverse_central hv.isUnit_ribbon hv.central x

/-- The coproduct of the inverse of a ribbon element: `Δ(v⁻¹) = (v⁻¹ ⊗ v⁻¹) R₂₁ R`. -/
theorem IsRibbonElement.comul_inverse_eq_tmul_mul (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) (Ring.inverse v) =
      (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * (TensorProduct.comm k A A R * R) := by
  have h1 : Coalgebra.comul (R := k) (Ring.inverse v) * Coalgebra.comul (R := k) v = 1 := by
    rw [← Bialgebra.comul_mul, Ring.inverse_mul_cancel v hv.isUnit_ribbon, Bialgebra.comul_one]
  have h2 : (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * (v ⊗ₜ[k] v) = (1 : A ⊗[k] A) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel v hv.isUnit_ribbon,
      Algebra.TensorProduct.one_def]
  calc Coalgebra.comul (R := k) (Ring.inverse v)
      = Coalgebra.comul (R := k) (Ring.inverse v) *
          ((v ⊗ₜ[k] v) * (Ring.inverse v ⊗ₜ[k] Ring.inverse v)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.mul_inverse_cancel v hv.isUnit_ribbon,
          ← Algebra.TensorProduct.one_def, mul_one]
    _ = Coalgebra.comul (R := k) (Ring.inverse v) *
          (Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R)) *
            (Ring.inverse v ⊗ₜ[k] Ring.inverse v) := by
        rw [hv.comul_mul, mul_assoc]
    _ = (TensorProduct.comm k A A R * R) * (Ring.inverse v ⊗ₜ[k] Ring.inverse v) := by
        rw [← mul_assoc (Coalgebra.comul (R := k) (Ring.inverse v)), h1, one_mul]
    _ = (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * (TensorProduct.comm k A A R * R) :=
        (tmul_self_central hv.inverse_central _).symm

/-- The balancing identity on representations: the inverse of a ribbon element acts on a
tensor product `V ⊗ W` as the double braiding `c_{W,V} ∘ c_{V,W}` followed by its actions on
the two factors. -/
theorem IsRibbonElement.tensorRep_inverse (hv : IsRibbonElement k R v)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    tensorRep ρ σ (Ring.inverse v) =
      TensorProduct.map (ρ (Ring.inverse v)) (σ (Ring.inverse v)) ∘ₗ
        braidMap R σ ρ ∘ₗ braidMap R ρ σ := by
  rw [braidMap_comp_braidMap, tensorRep_eq_extTensorRep, hv.comul_inverse_eq_tmul_mul, map_mul,
    extTensorRep_tmul]
  rfl

/-- The inverse of a ribbon element acts on the dual of a representation by the transpose of
its action on the representation. -/
theorem IsRibbonElement.dualRep_inverse (hv : IsRibbonElement k R v)
    (ρ : A →ₐ[k] Module.End k V) :
    dualRep ρ (Ring.inverse v) = Module.Dual.transpose (R := k) (ρ (Ring.inverse v)) := by
  refine LinearMap.ext fun φ => ?_
  rw [dualRep_apply, antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq]
  rfl

end Ribbon

section Monodromy

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- If the flip of the inverse of a universal R-matrix `R` is `R` itself, then the monodromy
`R₂₁ R` is `1`. -/
theorem IsUniversalRMatrix.comm_mul_eq_one_of_comm_inverse_eq (hR : IsUniversalRMatrix k R)
    (h : TensorProduct.comm k A A (Ring.inverse R) = R) :
    TensorProduct.comm k A A R * R = 1 := by
  have hcc : ∀ X : A ⊗[k] A,
      TensorProduct.comm k A A (TensorProduct.comm k A A X) = X := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h1 : Ring.inverse R = TensorProduct.comm k A A R := by
    rw [← hcc (Ring.inverse R), h]
  rw [← h1, Ring.inverse_mul_cancel R hR.isUnit]

/-- If a ribbon element `v` satisfied `Δ(v) = (v ⊗ v) R₂₁ R`, the identity that holds for its
inverse, then the monodromy `R₂₁ R` would be an involution. -/
theorem IsRibbonElement.monodromy_mul_self_of_comul_eq (hv : IsRibbonElement k R v)
    (h : Coalgebra.comul (R := k) v =
      (v ⊗ₜ[k] v) * (TensorProduct.comm k A A R * R)) :
    (TensorProduct.comm k A A R * R) * (TensorProduct.comm k A A R * R) = 1 := by
  have h1 := hv.comul_mul
  rw [h, mul_assoc] at h1
  have h2 : (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * (v ⊗ₜ[k] v) = (1 : A ⊗[k] A) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Ring.inverse_mul_cancel v hv.isUnit_ribbon,
      Algebra.TensorProduct.one_def]
  have h3 := congrArg (fun X => (Ring.inverse v ⊗ₜ[k] Ring.inverse v) * X) h1
  rw [← mul_assoc, h2, one_mul] at h3
  simpa only [mul_assoc] using h3

end Monodromy

section Regular

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- On the tensor square of the regular representation a two-tensor is determined by its
action: it sends `1 ⊗ 1` to itself, in coordinates. -/
theorem FDRep.extTensorRep_regular_apply (X : A ⊗[k] A) :
    extTensorRep (FDRep.regular k A).ρ (FDRep.regular k A).ρ X
        (FDRep.regularEquiv k A 1 ⊗ₜ[k] FDRep.regularEquiv k A 1) =
      TensorProduct.map (FDRep.regularEquiv k A).toLinearMap
        (FDRep.regularEquiv k A).toLinearMap X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extTensorRep_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      FDRep.regular_ρ_apply, FDRep.regular_ρ_apply, mul_one, mul_one]
    rfl
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

/-- The tensor square of the regular representation is faithful for two-tensors. -/
theorem FDRep.extTensorRep_regular_injective :
    Function.Injective (extTensorRep (FDRep.regular k A).ρ (FDRep.regular k A).ρ) := by
  intro X Y h
  have h1 := congrArg (fun f : Module.End k _ =>
    f (FDRep.regularEquiv k A 1 ⊗ₜ[k] FDRep.regularEquiv k A 1)) h
  simp only [FDRep.extTensorRep_regular_apply] at h1
  have hinj : Function.Injective (TensorProduct.map (FDRep.regularEquiv k A).toLinearMap
      (FDRep.regularEquiv k A).toLinearMap) :=
    (TensorProduct.congr (FDRep.regularEquiv k A) (FDRep.regularEquiv k A)).injective
  exact hinj h1

end Regular

section CyclicThreeExample

variable (k : Type*) [Field k] [Invertible (3 : k)] {ζ : k}

/-- The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a root `ζ` of
`X² + X + 1`, is a ribbon Hopf algebra whose ribbon element is its Drinfeld element. -/
theorem CyclicThree.isRibbonElement_drinfeldElement (hζ : ζ ^ 2 + ζ + 1 = 0) :
    IsRibbonElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))
      (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) :=
  (CyclicThree.isUniversalRMatrix_rMatrix hζ (CyclicThree.isGroupLikeElem_gen k)
    (CyclicThree.gen_pow_three k)).isRibbonElement_drinfeldElement (fun _ => mul_comm _ _)
    (CyclicThree.antipode_drinfeldElement_rMatrix ζ (CyclicThree.isGroupLikeElem_gen k)
      (CyclicThree.gen_pow_three k))

end CyclicThreeExample

end Hopf

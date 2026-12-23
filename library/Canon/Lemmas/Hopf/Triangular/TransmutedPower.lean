/-
The transmuted coalgebra of a triangular Hopf algebra: convolution and powers of the identity.
-/
import Canon.Lemmas.Hopf.Triangular.Transmutation
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# Powers in the transmutation of a triangular Hopf algebra

Let `R` be a triangular structure on a Hopf algebra `A` over a field. The braided comultiplication
makes `A` a coalgebra `Hopf.Triangular.Transmuted hR`, and the linear maps out of it form
convolution algebras.

* `Hopf.Triangular.commute_rTensor_braidLeft`: operators on `V ⊗ A` coming from an equivariant map
  to `End V` commute with those coming from an equivariant map to `A`.
* `Hopf.Triangular.dualBraidedComul_pow_apply`: the powers of the identity commute with the
  braided comultiplication.
-/

open Coalgebra TensorProduct HopfAlgebra WithConv
open LinearMap (mulLeft mulRight)

namespace Hopf.Triangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The underlying module of `A`, as a coalgebra for the braided comultiplication of a triangular
structure. -/
@[nolint unusedArguments]
def Transmuted (_hR : IsTriangular k R) := A

/-- `adjointPair R` on a pure tensor, for a sum of pure tensors `R`. -/
theorem adjointPair_rMatrix {s : Finset (A × A)} (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (y z : A) :
    adjointPair R (y ⊗ₜ[k] z) = ∑ i ∈ s, adjoint k i.1 y ⊗ₜ[k] adjoint k i.2 z := by
  conv_lhs => rw [hs]
  simp [map_sum]

variable (hR : IsTriangular k R)

/-- The addition of `A`. -/
noncomputable instance : AddCommGroup (Transmuted hR) := inferInstanceAs (AddCommGroup A)

/-- The scalar multiplication of `A`. -/
noncomputable instance : Module k (Transmuted hR) := inferInstanceAs (Module k A)

/-- The braided comultiplication, with the counit of `A`. -/
noncomputable instance : Coalgebra k (Transmuted hR) where
  comul := dualBraidedComul (A := A) R
  counit := counit (R := k) (A := A)
  coassoc := LinearMap.ext fun x => coassoc_dualBraidedComul hR.toIsUniversalRMatrix x
  rTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.lid k A).injective <|
    (counit_dualBraidedComul hR.toIsUniversalRMatrix x).1.trans
      ((one_smul k (show A from x)).symm.trans (TensorProduct.lid_tmul (M := A) x 1).symm)
  lTensor_counit_comp_comul := LinearMap.ext fun x => (TensorProduct.rid k A).injective <|
    (counit_dualBraidedComul hR.toIsUniversalRMatrix x).2.trans
      ((one_smul k (show A from x)).symm.trans (TensorProduct.rid_tmul (M := A) x 1).symm)

/-- `f ⊗ 1` on a pure tensor. -/
theorem rTensorAlgHom_tmul {V : Type*} [AddCommGroup V] [Module k V] (f : Module.End k V)
    (v : V) (a : A) : Module.End.rTensorAlgHom k V A f (v ⊗ₜ[k] a) = f v ⊗ₜ[k] a := rfl

variable {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

/-- An element of the convolution algebra of the transmuted coalgebra as a linear map on `A`. -/
noncomputable def ev : WithConv (Transmuted hR →ₗ[k] B) ≃ₗ[k] (A →ₗ[k] B) where
  toFun x := x.ofConv
  invFun f := toConv f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of the convolution algebra. -/
theorem ev_mul (x y : WithConv (Transmuted hR →ₗ[k] B)) (c : A) :
    ev hR (x * y) c =
      LinearMap.mul' k B (TensorProduct.map (ev hR x) (ev hR y) (dualBraidedComul R c)) := rfl

/-- The unit of the convolution algebra. -/
theorem ev_one (c : A) :
    ev hR (1 : WithConv (Transmuted hR →ₗ[k] B)) c = algebraMap k B (counit (R := k) c) := rfl

/-- An algebra map acts on the convolution algebras by composition. -/
noncomputable def convComp (f : B →ₐ[k] B') :
    WithConv (Transmuted hR →ₗ[k] B) →+* WithConv (Transmuted hR →ₗ[k] B') where
  toFun x := toConv (f.toLinearMap ∘ₗ x.ofConv)
  map_one' := WithConv.ext <| LinearMap.ext fun _ => f.commutes _
  map_mul' x y := WithConv.ext <| LinearMap.algHom_comp_convMul_distrib f x y
  map_zero' := WithConv.ext <| LinearMap.comp_zero _
  map_add' _ _ := WithConv.ext <| LinearMap.comp_add _ _ _

/-- The value of `convComp`. -/
@[simp] theorem ev_convComp (f : B →ₐ[k] B') (x : WithConv (Transmuted hR →ₗ[k] B)) :
    ev hR (convComp hR f x) = f.toLinearMap ∘ₗ ev hR x := rfl

/-- The identity of `A` in the convolution algebra. -/
noncomputable def toSelf : WithConv (Transmuted hR →ₗ[k] A) := (ev hR).symm LinearMap.id

/-- The value of `toSelf`. -/
@[simp] theorem ev_toSelf : ev hR (toSelf hR) = LinearMap.id := rfl

/-- `β` is equivariant for `ρ`: `ρ(h) β(c) = ∑ β(h₁ ▷ c) ρ(h₂)`. -/
def IsEquivariant (ρ : A →ₐ[k] B) (β : WithConv (Transmuted hR →ₗ[k] B)) : Prop :=
  ∀ h c : A, ρ h * ev hR β c = LinearMap.mul' k B
    (TensorProduct.map (ev hR β ∘ₗ (adjoint k).flip c) ρ.toLinearMap (comul h))

/-- `Q` commutes with the adjoint action. -/
def IsAdjointHom (Q : WithConv (Transmuted hR →ₗ[k] A)) : Prop :=
  ∀ h c : A, ev hR Q (adjoint k h c) = adjoint k h (ev hR Q c)

variable {hR}

/-- Equivariant maps are closed under products. -/
theorem IsEquivariant.mul {ρ : A →ₐ[k] B} {β γ : WithConv (Transmuted hR →ₗ[k] B)}
    (hβ : IsEquivariant hR ρ β) (hγ : IsEquivariant hR ρ γ) :
    IsEquivariant hR ρ (β * γ) := by
  intro h c
  have hc : ev hR (β * γ) ∘ₗ (adjoint k).flip c = LinearMap.mul' k B ∘ₗ
      TensorProduct.map (ev hR β) (ev hR γ) ∘ₗ
        (LinearMap.applyₗ (dualBraidedComul R c) ∘ₗ adjointPair) ∘ₗ comul := by
    ext x
    simp [ev_mul, dualBraidedComul_adjoint hR.toIsUniversalRMatrix]
  rw [hc, ev_mul]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, mul_add, hu, hv, LinearMap.add_comp, LinearMap.comp_add,
      TensorProduct.map_add_left, LinearMap.add_apply]
  | tmul y z =>
    set Φ : A ⊗[k] (A ⊗[k] A) →ₗ[k] B := LinearMap.mul' k B ∘ₗ
      TensorProduct.map (ev hR β ∘ₗ (adjoint k).flip y)
        (LinearMap.mul' k B ∘ₗ TensorProduct.map (ev hR γ ∘ₗ (adjoint k).flip z) ρ.toLinearMap)
    calc ρ h * LinearMap.mul' k B (TensorProduct.map (ev hR β) (ev hR γ) (y ⊗ₜ[k] z))
        = Φ ((comul (R := k)).lTensor A (comul h)) := by
          rw [TensorProduct.map_tmul, LinearMap.mul'_apply, ← mul_assoc, hβ h y]
          induction comul (R := k) h using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, add_mul, hu, hv]
          | tmul u v => simp [Φ, mul_assoc, hγ v z]
      _ = _ := by
          rw [← coassoc_apply]
          induction comul (R := k) h using TensorProduct.induction_on with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | tmul u v =>
            simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearMap.mul'_apply, AlgHom.toLinearMap_apply]
            induction comul (R := k) u using TensorProduct.induction_on with
            | zero => simp
            | add p q hp hq => simp only [map_add, add_tmul, add_mul, hp, hq]
            | tmul p q => simp [Φ, mul_assoc]

/-- Maps to `A` commuting with the adjoint action are closed under products. -/
theorem IsAdjointHom.mul {P Q : WithConv (Transmuted hR →ₗ[k] A)}
    (hP : IsAdjointHom hR P) (hQ : IsAdjointHom hR Q) : IsAdjointHom hR (P * Q) := by
  intro h c
  simp only [ev_mul, dualBraidedComul_adjoint hR.toIsUniversalRMatrix]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y z =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, adjoint_mul_right, ← (ℛ k h).eq]
    simp [map_sum, hP _ y, hQ _ z]

/-- The unit commutes with the adjoint action. -/
theorem isAdjointHom_one : IsAdjointHom hR 1 := by
  intro h c
  simp [ev_one, counit_adjoint_apply, Algebra.algebraMap_eq_smul_one, adjoint_one_right,
    smul_smul, mul_comm]

/-- The identity commutes with the adjoint action. -/
theorem isAdjointHom_toSelf : IsAdjointHom hR (toSelf hR) := fun h c => by simp

/-- Powers of a map commuting with the adjoint action do so. -/
theorem IsAdjointHom.pow {Q : WithConv (Transmuted hR →ₗ[k] A)} (hQ : IsAdjointHom hR Q) :
    ∀ m : ℕ, IsAdjointHom hR (Q ^ m)
  | 0 => by simpa using isAdjointHom_one
  | m + 1 => by simpa [pow_succ] using (hQ.pow m).mul hQ

/-- An invariant form gives an equivariant map into every algebra. -/
theorem isEquivariant_ofId (ρ : A →ₐ[k] B) {ψ : WithConv (Transmuted hR →ₗ[k] k)}
    (hψ : IsAdInvariant k (ev hR ψ)) : IsEquivariant hR ρ (convComp hR (Algebra.ofId k B) ψ) := by
  intro h c
  conv_lhs => rw [← sum_counit_smul (ℛ k h)]
  rw [← (ℛ k h).eq, map_sum, Finset.sum_mul]
  simp only [map_sum, map_smul, ev_convComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply, hψ _ c]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]

/-- An invariant form is central in every convolution algebra. -/
theorem commute_ofId {ψ : WithConv (Transmuted hR →ₗ[k] k)} (hψ : IsAdInvariant k (ev hR ψ))
    (x : WithConv (Transmuted hR →ₗ[k] B)) :
    Commute (convComp hR (Algebra.ofId k B) ψ) x := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  refine (ev hR).injective (LinearMap.ext fun c => ?_)
  rw [ev_mul, ev_mul]
  conv_lhs => rw [← comm_adjointPair_dualBraidedComul hR c]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y z =>
    rw [adjointPair_rMatrix hs]
    simp only [map_sum, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, ev_convComp, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, hψ _ z]
    calc _ = ∑ i ∈ s, ev hR ψ z • ev hR x (adjoint k (counit (R := k) i.2 • i.1) y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
      _ = _ := by
          rw [← Finset.smul_sum, ← map_sum, ← LinearMap.sum_apply, ← map_sum,
            sum_counit_snd_smul hR.toIsUniversalRMatrix hs, adjoint_one_left]
          simp [Algebra.algebraMap_eq_smul_one]

variable (hR) in
/-- The algebra map `z ↦ ∑ (a ▷ z) ⊗ b`. -/
noncomputable def braidHom : A →ₐ[k] A ⊗[k] A :=
  AlgHom.ofLinearMap (LinearMap.applyₗ R ∘ₗ LinearMap.rTensorHom A ∘ₗ (adjoint k).flip)
    (by
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
      conv_lhs => rw [hs]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        LinearMap.coe_rTensorHom, LinearMap.rTensor_tmul, LinearMap.flip_apply, adjoint_one_right,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [← tmul_sum, sum_counit_fst_smul hR.toIsUniversalRMatrix hs,
        Algebra.TensorProduct.one_def])
    fun x y => by
      obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
      let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A := (LinearMap.mul' k A ∘ₗ
        TensorProduct.map ((adjoint k).flip x) ((adjoint k).flip y)).rTensor A
      have h := congrArg F (sum_comul_fst_eq hR.toIsUniversalRMatrix hs)
      conv_lhs => rw [hs]
      conv_rhs => rw [hs]
      simp only [F, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.applyₗ_apply_apply,
        LinearMap.coe_rTensorHom, LinearMap.rTensor_tmul, LinearMap.flip_apply,
        LinearMap.mul'_apply, TensorProduct.map_tmul, Finset.sum_mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul] at h ⊢
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adjoint_mul_right, ← (ℛ k i.1).eq]
      simp [map_sum]

/-- `braidHom` on a sum of pure tensors. -/
theorem braidHom_apply {s : Finset (A × A)} (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (z : A) :
    braidHom hR z = ∑ i ∈ s, adjoint k i.1 z ⊗ₜ[k] i.2 := by
  change ((adjoint k).flip z).rTensor A R = _
  conv_lhs => rw [hs]
  simp [map_sum]

variable {V : Type*} [AddCommGroup V] [Module k V]

variable (hR) in
/-- `braidLeft` as an algebra map. -/
noncomputable def braidLeftHom (ρ : A →ₐ[k] Module.End k V) :
    A →ₐ[k] Module.End k (V ⊗[k] A) :=
  (mapRep ρ).comp (braidHom hR)

/-- The representation on `V ⊗ A`, diagonal, with left multiplication on `A`. -/
noncomputable def tensorRep (ρ : A →ₐ[k] Module.End k V) : A →ₐ[k] Module.End k (V ⊗[k] A) :=
  (mapRep ρ).comp
    ((Algebra.TensorProduct.comm k A A).toAlgHom.comp (Bialgebra.comulAlgHom k A))

/-- `Δᵒᵖ(h) Θ(z) = ∑ Θ(h₁ ▷ z) Δᵒᵖ(h₂)` for `Θ = braidHom hR`. -/
theorem comm_comul_mul_braidHom (h z : A) :
    TensorProduct.comm k A A (comul h) * braidHom hR z = LinearMap.mul' k (A ⊗[k] A)
      (TensorProduct.map ((braidHom hR).toLinearMap ∘ₗ (adjoint k).flip z)
        ((TensorProduct.comm k A A).toLinearMap ∘ₗ comul) (comul h)) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  let Φ : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
    (LinearMap.mul' k A ∘ₗ TensorProduct.map ((adjoint k).flip z) LinearMap.id).rTensor A ∘ₗ
      (TensorProduct.rightComm k A A A).toLinearMap
  let X : (A ⊗[k] A) ⊗[k] A :=
    (TensorProduct.assoc k A A A).symm ((comul (R := k)).lTensor A (comul h))
  have e : Φ ((mulRight k R ∘ₗ (TensorProduct.comm k A A).toLinearMap).rTensor A X) =
      Φ ((mulLeft k R).rTensor A X) := by
    simp only [X, coassoc_symm_apply, ← LinearMap.rTensor_comp_apply]
    congr 3
    ext v
    exact (hR.mul_comul v).symm
  calc _ = Φ ((mulRight k R ∘ₗ (TensorProduct.comm k A A).toLinearMap).rTensor A X) := by
        conv_rhs => rw [hs]
        simp only [X, braidHom_apply hs]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, add_mul, hu, hv]
        | tmul u v =>
          have e2 : ∀ a : A, v * adjoint k a z = LinearMap.mul' k A (TensorProduct.map
              ((adjoint k).flip (adjoint k a z)) LinearMap.id (comul v)) :=
            fun a => (mul_map_adjoint_comul v _).symm
          simp only [TensorProduct.comm_tmul, Finset.mul_sum,
            Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, e2]
          induction comul (R := k) v using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq =>
            simp only [map_add, add_tmul, tmul_add, Finset.sum_add_distrib, hp, hq]
          | tmul p q =>
            simp [Φ, map_sum, Finset.mul_sum, sum_tmul, ← adjoint_mul_left]
    _ = Φ ((mulLeft k R).rTensor A X) := e
    _ = _ := by
        conv_lhs => rw [hs]
        simp only [X]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
            LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
            braidHom_apply hs, LinearMap.flip_apply]
          induction comul (R := k) v using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]
          | tmul p q => simp [Φ, map_sum, Finset.sum_mul, sum_tmul, ← adjoint_mul_left]

/-- The operators `β ⊗ 1` are equivariant for the diagonal representation. -/
theorem IsEquivariant.rTensor {ρ : A →ₐ[k] Module.End k V}
    {β : WithConv (Transmuted hR →ₗ[k] Module.End k V)} (hβ : IsEquivariant hR ρ β) :
    IsEquivariant hR (tensorRep ρ)
      (convComp hR (Module.End.rTensorAlgHom k V A) β) := by
  intro h c
  let Ξ : Module.End k V ⊗[k] A →ₗ[k] Module.End k (V ⊗[k] A) :=
    TensorProduct.homTensorHomMap (RingHom.id k) V A V A ∘ₗ
      TensorProduct.map LinearMap.id (LinearMap.mul k A)
  let Ψ : (A ⊗[k] A) ⊗[k] A →ₗ[k] Module.End k (V ⊗[k] A) := Ξ ∘ₗ
    (LinearMap.mul' k (Module.End k V) ∘ₗ
      TensorProduct.map (ev hR β ∘ₗ (adjoint k).flip c) ρ.toLinearMap).rTensor A
  calc _ = Ψ ((comul (R := k)).rTensor A (comul h)) := by
        simp only [tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, add_mul, hu, hv]
        | tmul u v =>
          simp only [Ψ, Ξ, LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
            LinearMap.id_apply, ← hβ u c]
          ext w a
          simp [rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]
    _ = _ := by
        rw [← coassoc_symm_apply]
        induction comul (R := k) h using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
            ev_convComp, LinearMap.comp_apply, AlgHom.toLinearMap_apply, tensorRep,
            AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
          induction comul (R := k) v using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, tmul_add, mul_add, hp, hq]
          | tmul p q =>
            ext w a
            simp [Ψ, Ξ, rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]

/-- The operators `∑ ρ(b) ⊗ (a ▷ Q c)` are equivariant for the diagonal representation. -/
theorem IsAdjointHom.braidLeft (ρ : A →ₐ[k] Module.End k V)
    {Q : WithConv (Transmuted hR →ₗ[k] A)} (hQ : IsAdjointHom hR Q) :
    IsEquivariant hR (tensorRep ρ) (convComp hR (braidLeftHom hR ρ) Q) := by
  intro h c
  have e : ev hR Q ∘ₗ (adjoint k).flip c = (adjoint k).flip (ev hR Q c) :=
    LinearMap.ext fun x => hQ x c
  have h2 := congrArg (mapRep ρ) (comm_comul_mul_braidHom (hR := hR) h (ev hR Q c))
  rw [map_mul] at h2
  rw [ev_convComp, LinearMap.comp_assoc, e]
  refine h2.trans ?_
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [tensorRep, braidLeftHom]

/-- Operators from an equivariant map to `End V` commute with those from a map to `A` that
commutes with the adjoint action. -/
theorem commute_rTensor_braidLeft {ρ : A →ₐ[k] Module.End k V}
    {β : WithConv (Transmuted hR →ₗ[k] Module.End k V)} (hβ : IsEquivariant hR ρ β)
    {Q : WithConv (Transmuted hR →ₗ[k] A)} (hQ : IsAdjointHom hR Q) :
    Commute (convComp hR (Module.End.rTensorAlgHom k V A) β)
      (convComp hR (braidLeftHom hR ρ) Q) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  refine (ev hR).injective (LinearMap.ext fun c => ?_)
  rw [ev_mul, ev_mul]
  conv_lhs => rw [← comm_adjointPair_dualBraidedComul hR c]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul y z =>
    let Ξ : Module.End k V ⊗[k] A →ₗ[k] Module.End k (V ⊗[k] A) :=
      TensorProduct.homTensorHomMap (RingHom.id k) V A V A ∘ₗ
        TensorProduct.map LinearMap.id (LinearMap.mul k A ∘ₗ (adjoint k).flip (ev hR Q y))
    let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] Module.End k (V ⊗[k] A) := Ξ ∘ₗ
      (TensorProduct.comm k A (Module.End k V)).toLinearMap ∘ₗ
        (LinearMap.mul' k (Module.End k V) ∘ₗ
          TensorProduct.map (ev hR β ∘ₗ (adjoint k).flip z) ρ.toLinearMap).lTensor A
    have h := congrArg F (sum_comul_snd_eq hR.toIsUniversalRMatrix hs)
    simp only [F, Ξ, map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, ← hβ _ z,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.mul'_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply] at h
    rw [adjointPair_rMatrix hs]
    simp only [map_sum, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply, ev_convComp, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, braidLeftHom, AlgHom.comp_apply, braidHom_apply hs, hQ _ y,
      Finset.mul_sum, Finset.sum_mul, ← adjoint_mul_left]
    refine Eq.trans ?_ (h.symm.trans ?_)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        ext w a
        simp [rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]
    · exact Finset.sum_congr rfl fun i _ => by
        ext w a
        simp [rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]

/-- Left multiplication by the values of a map commuting with the adjoint action is equivariant
for the adjoint representation. -/
theorem IsAdjointHom.lmul {Q : WithConv (Transmuted hR →ₗ[k] A)} (hQ : IsAdjointHom hR Q) :
    IsEquivariant hR adjointRep (convComp hR (Algebra.lmul k A) Q) := by
  intro h c
  ext y
  conv_rhs => rw [← (ℛ k h).eq]
  simp [map_sum, adjoint_mul_right, hQ _ c]

/-- The powers of the identity commute with the braided comultiplication. -/
theorem dualBraidedComul_pow_apply (m : ℕ) (c : A) :
    dualBraidedComul R (ev hR (toSelf hR ^ m) c) =
      TensorProduct.map (ev hR (toSelf hR ^ m)) (ev hR (toSelf hR ^ m))
        (dualBraidedComul R c) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  set D : WithConv (Transmuted hR →ₗ[k] Module.End k (A ⊗[k] A)) :=
    convComp hR (Module.End.rTensorAlgHom k A A) (convComp hR (Algebra.lmul k A) (toSelf hR)) *
      convComp hR (braidLeftHom hR adjointRep) (toSelf hR) with hD
  have hmul : ∀ x y : A, dualBraidedComul R (x * y) = ev hR D x (dualBraidedComul R y) := by
    intro x y
    rw [dualBraidedComul_mul hR.toIsUniversalRMatrix]
    rfl
  have h1 : dualBraidedComul R (1 : A) = (1 : A) ⊗ₜ[k] (1 : A) := by
    rw [dualBraidedComul_eq_sum hR.toIsUniversalRMatrix hs, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, one_mul, adjoint_one_right,
      Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← sum_tmul, ← map_smul,
      ← map_sum, sum_counit_fst_smul hR.toIsUniversalRMatrix hs, antipode_one]
  have hrec : ∀ (m : ℕ) (c : A), dualBraidedComul R (ev hR (toSelf hR ^ m) c) =
      ev hR (D ^ m) c ((1 : A) ⊗ₜ[k] (1 : A)) := by
    intro m
    induction m with
    | zero => simp [ev_one, Algebra.algebraMap_eq_smul_one, h1]
    | succ m ih =>
      intro c
      rw [pow_succ', pow_succ', ev_mul, ev_mul]
      induction dualBraidedComul R c using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      | tmul u v => simp [hmul, ih]
  rw [hrec, hD, (commute_rTensor_braidLeft isAdjointHom_toSelf.lmul isAdjointHom_toSelf).mul_pow,
    ← map_pow, ← map_pow, ← map_pow, ev_mul]
  induction dualBraidedComul R c using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Module.End.mul_apply, ev_convComp,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, braidLeftHom, AlgHom.comp_apply,
      braidHom_apply hs, map_sum, LinearMap.sum_apply, mapRep_tmul, adjointRep_apply,
      adjoint_one_right, LinearMap.mulLeft_apply, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
    have e : ∀ w : A, ∑ i ∈ s, counit (R := k) i.2 • adjoint k i.1 w = w := fun w => by
      rw [show ∑ i ∈ s, counit (R := k) i.2 • adjoint k i.1 w =
          adjoint k (∑ i ∈ s, counit (R := k) i.2 • i.1) w by simp [map_sum],
        sum_counit_snd_smul hR.toIsUniversalRMatrix hs, adjoint_one_left]
    rw [← map_sum, ← tmul_sum, e]
    simp [rTensorAlgHom_tmul, -Module.End.rTensorAlgHom_apply_apply]

end Hopf.Triangular

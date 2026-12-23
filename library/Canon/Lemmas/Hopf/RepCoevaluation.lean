/-
The coevaluation of a finite-dimensional vector space, endomorphisms and the trace; the
coevaluation of a finite-dimensional representation of a Hopf algebra is a homomorphism of
representations.
-/
import Canon.Lemmas.Hopf.DoubleProduct
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Trace

/-!
# Coevaluation, endomorphisms and the trace

For a finite-dimensional vector space `V` over a field `k`, the tensor product `V ⊗ V*` is
identified with the endomorphisms of `V` by `v ⊗ φ ↦ (x ↦ φ x • v)`
(`LinearMap.tensorDualToEnd`). Under this identification the coevaluation element
`∑ bᵢ ⊗ bᵢ*` is the identity, and the contraction `V* ⊗ V → k` is the trace. The file
records these facts in the forms needed to compute loops (quantum traces) in categories of
representations:

* `LinearMap.contractLeft_map_eval_coevaluation`: closing an endomorphism `c` with the
  coevaluation of `V` and the evaluation of `V*` gives the trace of `c`;
* `LinearMap.contractLeft_map_coevaluation_dual`: closing it with the coevaluation of `V*` and
  the evaluation of `V` gives the trace of `c` as well.

# The coevaluation is a homomorphism of representations

For a representation `ρ` of a Hopf algebra `A` on a finite-dimensional vector space `V` over a
field `k`, the coevaluation `k → V ⊗ V*`, `1 ↦ ∑ bᵢ ⊗ bᵢ*`, is a homomorphism from the trivial
representation to the tensor product of `ρ` with its dual (`Hopf.isRepHom_coevaluation`).
Together with `Hopf.isRepHom_contractLeft` this makes the dual representation a dual object.
The proof identifies `V ⊗ V*` with the endomorphisms of `V`.

# Duals on the other side

When the antipode `S` has an inverse, the dual space with the action through `S⁻¹`
(`Hopf.leftDualRep`) is a dual on the other side: the evaluation `V ⊗ V* → k`, `v ⊗ φ ↦ φ v`
(`Hopf.contractFlip`), and the coevaluation `k → V* ⊗ V`, `1 ↦ ∑ bᵢ* ⊗ bᵢ`
(`Hopf.coevaluationFlip`), are homomorphisms of representations and satisfy the zigzag
identities.
-/

open scoped TensorProduct

namespace LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The linear map `V ⊗ V* → End V` sending `v ⊗ φ` to the endomorphism `x ↦ φ x • v`. -/
noncomputable def tensorDualToEnd (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] Module.Dual k V →ₗ[k] Module.End k V :=
  dualTensorHom k V V ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap

/-- The endomorphism attached to a pure tensor `v ⊗ φ` is `x ↦ φ x • v`. -/
theorem tensorDualToEnd_tmul (v : V) (φ : Module.Dual k V) (x : V) :
    tensorDualToEnd k V (v ⊗ₜ φ) x = φ x • v := rfl

/-- On a finite-dimensional space the map `V ⊗ V* → End V` is injective. -/
theorem tensorDualToEnd_injective [FiniteDimensional k V] :
    Function.Injective (tensorDualToEnd k V) :=
  (dualTensorHom_bijective (R := k) (M := V) (N := V)).1.comp
    (TensorProduct.comm k V (Module.Dual k V)).injective

/-- The coevaluation element `∑ bᵢ ⊗ bᵢ*` corresponds to the identity endomorphism. -/
theorem tensorDualToEnd_coevaluation [FiniteDimensional k V] :
    tensorDualToEnd k V (coevaluation k V 1) = LinearMap.id := by
  rw [coevaluation_apply_one]
  apply LinearMap.ext
  intro x
  simp only [map_sum, LinearMap.sum_apply, tensorDualToEnd_tmul, Module.Basis.coord_apply,
    LinearMap.id_apply]
  exact (Module.Basis.ofVectorSpace k V).sum_repr x

/-- Acting by `f` on the first factor and by the transpose of `h` on the second corresponds to
composing an endomorphism with `f` on the left and `h` on the right. -/
theorem tensorDualToEnd_map (f h : Module.End k V) (t : V ⊗[k] Module.Dual k V) :
    tensorDualToEnd k V (TensorProduct.map f (Module.Dual.transpose (R := k) h) t) =
      f ∘ₗ tensorDualToEnd k V t ∘ₗ h := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ =>
    apply LinearMap.ext
    intro x
    simp [tensorDualToEnd_tmul, Module.Dual.transpose_apply]
  | add x y hx hy => simp [map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]

/-- The contraction of `φ ⊗ v` is the trace of the endomorphism attached to `v ⊗ φ`. -/
theorem contractLeft_comm_eq_trace [FiniteDimensional k V] (t : V ⊗[k] Module.Dual k V) :
    contractLeft k V (TensorProduct.comm k V (Module.Dual k V) t) =
      LinearMap.trace k V (tensorDualToEnd k V t) := by
  rw [tensorDualToEnd, LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.trace k V),
    LinearMap.trace_eq_contract]
  rfl

/-- Evaluating the double dual on the dual: the contraction of `V** ⊗ V*` applied to
`eval v ⊗ φ` is the trace of the endomorphism attached to `v ⊗ φ`. -/
theorem contractLeft_map_eval_eq_trace [FiniteDimensional k V] (t : V ⊗[k] Module.Dual k V) :
    contractLeft k (Module.Dual k V) (TensorProduct.map (Module.Dual.eval k V) LinearMap.id t) =
      LinearMap.trace k V (tensorDualToEnd k V t) := by
  rw [← contractLeft_comm_eq_trace]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The loop `k → V ⊗ V* → V** ⊗ V* → k` made of the coevaluation of `V`, the map
`eval ∘ c` on the first factor and the evaluation of `V*` is the trace of `c`. -/
theorem contractLeft_map_eval_coevaluation [FiniteDimensional k V] (c : Module.End k V) :
    contractLeft k (Module.Dual k V)
        (TensorProduct.map (Module.Dual.eval k V ∘ₗ c) LinearMap.id (coevaluation k V 1)) =
      LinearMap.trace k V c := by
  have h : TensorProduct.map (Module.Dual.eval k V ∘ₗ c) (LinearMap.id : Module.Dual k V →ₗ[k] _) =
      TensorProduct.map (Module.Dual.eval k V) LinearMap.id ∘ₗ
        TensorProduct.map c (Module.Dual.transpose (R := k) LinearMap.id) :=
    TensorProduct.ext' fun _ _ => rfl
  rw [h, LinearMap.comp_apply, contractLeft_map_eval_eq_trace, tensorDualToEnd_map,
    tensorDualToEnd_coevaluation]
  rfl

/-- The coevaluation element of the dual space `V*` is the coevaluation element of `V` with
its factors exchanged and the second one carried to the double dual. -/
theorem coevaluation_dual [FiniteDimensional k V] :
    coevaluation k (Module.Dual k V) 1 =
      TensorProduct.map LinearMap.id (Module.Dual.eval k V)
        (TensorProduct.comm k V (Module.Dual k V) (coevaluation k V 1)) := by
  apply tensorDualToEnd_injective
  rw [tensorDualToEnd_coevaluation, coevaluation_apply_one]
  apply LinearMap.ext
  intro φ
  simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.sum_apply, tensorDualToEnd_tmul, Module.Dual.eval_apply]
  exact ((Module.Basis.ofVectorSpace k V).sum_dual_apply_smul_coord φ).symm

/-- The loop `k → V* ⊗ V** → V* ⊗ V → k` made of the coevaluation of `V*`, the map
`c ∘ eval⁻¹` on the second factor and the evaluation of `V` is the trace of `c`: here the
second factor is given as a map `b` with `b ∘ eval = c`. -/
theorem contractLeft_map_coevaluation_dual [FiniteDimensional k V]
    (b : Module.Dual k (Module.Dual k V) →ₗ[k] V) :
    contractLeft k V
        (TensorProduct.map LinearMap.id b (coevaluation k (Module.Dual k V) 1)) =
      LinearMap.trace k V (b ∘ₗ Module.Dual.eval k V) := by
  rw [coevaluation_dual, ← LinearMap.comp_apply (TensorProduct.map LinearMap.id b),
    ← TensorProduct.map_comp, LinearMap.id_comp]
  have h : TensorProduct.map (LinearMap.id : Module.Dual k V →ₗ[k] _)
        (b ∘ₗ Module.Dual.eval k V) (TensorProduct.comm k V (Module.Dual k V)
          (coevaluation k V 1)) =
      TensorProduct.comm k V (Module.Dual k V)
        (TensorProduct.map (b ∘ₗ Module.Dual.eval k V)
          (Module.Dual.transpose (R := k) LinearMap.id) (coevaluation k V 1)) := by
    generalize coevaluation k V 1 = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v φ => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [h, contractLeft_comm_eq_trace, tensorDualToEnd_map, tensorDualToEnd_coevaluation]
  rfl

end LinearMap

open HopfAlgebra LinearMap
open scoped TensorProduct Coalgebra

namespace Hopf

section Coevaluation

variable {k A V : Type*} [Field k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- The coevaluation `k → V ⊗ V*`, `1 ↦ ∑ bᵢ ⊗ bᵢ*`, is a homomorphism from the trivial
representation to the tensor product of a finite-dimensional representation with its dual. -/
theorem isRepHom_coevaluation (ρ : A →ₐ[k] Module.End k V) :
    IsRepHom (trivialRep k A) (tensorRep ρ (dualRep ρ)) (coevaluation k V) := by
  intro a
  apply LinearMap.ext_ring
  apply tensorDualToEnd_injective
  have key := congrArg ρ (sum_mul_antipode_eq_smul (ℛ k a))
  simp only [map_sum, map_smul, map_mul, map_one] at key
  simp only [LinearMap.comp_apply]
  rw [trivialRep_apply, mul_one, tensorRep_eq_sum, LinearMap.sum_apply, map_sum]
  rw [show (coevaluation k V) (Coalgebra.counit a) =
      (Coalgebra.counit (R := k) a) • coevaluation k V 1 by
    rw [← map_smul, smul_eq_mul, mul_one]]
  rw [map_smul, tensorDualToEnd_coevaluation]
  refine Eq.trans key.symm ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := tensorDualToEnd_map (ρ ((ℛ k a).left i)) (ρ (antipode k ((ℛ k a).right i)))
    (coevaluation k V 1)
  rw [tensorDualToEnd_coevaluation] at h
  exact h.symm

end Coevaluation

section InverseAntipode

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {T : A →ₗ[k] A}
  (hT : ∀ x, T (antipode k x) = x) (hT' : ∀ x, antipode k (T x) = x)

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The representation on the dual space through an inverse `T` of the antipode: `a` acts by the
transpose of `ρ (T a)`. -/
noncomputable def leftDualRep (ρ : A →ₐ[k] Module.End k V) :
    A →ₐ[k] Module.End k (Module.Dual k V) :=
  AlgHom.ofLinearMap
    (Module.Dual.transpose (R := k) ∘ₗ ρ.toLinearMap ∘ₗ T)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply, antipodeInv_one hT])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply, antipodeInv_mul hT hT'])

/-- The evaluation `V ⊗ V* → k`, `v ⊗ φ ↦ φ v`. -/
noncomputable def contractFlip (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] Module.Dual k V →ₗ[k] k :=
  contractLeft k V ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap

/-- The evaluation `V ⊗ V* → k` sends `v ⊗ φ` to `φ v`. -/
theorem contractFlip_tmul (v : V) (φ : Module.Dual k V) : contractFlip k V (v ⊗ₜ φ) = φ v := rfl

/-- The coevaluation `k → V* ⊗ V`, `1 ↦ ∑ bᵢ* ⊗ bᵢ`. -/
noncomputable def coevaluationFlip (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : k →ₗ[k] Module.Dual k V ⊗[k] V :=
  (TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ coevaluation k V

/-- The evaluation `V ⊗ V* → k` is a homomorphism of representations when the dual carries the
action through an inverse of the antipode. -/
theorem isRepHom_contractFlip (ρ : A →ₐ[k] Module.End k V) :
    IsRepHom (tensorRep ρ (leftDualRep hT hT' ρ)) (trivialRep k A) (contractFlip k V) := by
  intro a
  refine TensorProduct.ext' fun v φ => ?_
  have h1 : ∑ i ∈ (ℛ k a).index, T ((ℛ k a).right i) * (ℛ k a).left i =
      Coalgebra.counit (R := k) a • (1 : A) := by
    rw [← hT (∑ i ∈ (ℛ k a).index, T ((ℛ k a).right i) * (ℛ k a).left i), map_sum]
    simp only [antipode_mul_antidistrib, hT']
    rw [sum_antipode_mul_eq_smul (ℛ k a), map_smul, antipodeInv_one hT]
  have key := congrArg (fun x => φ (ρ x v)) h1
  simp only [map_sum, map_smul, map_mul, map_one, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, Module.End.one_apply] at key
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_eq_sum, LinearMap.sum_apply,
    map_sum, trivialRep_apply, contractFlip_tmul]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key.trans ?_)
  · rfl
  · rw [smul_eq_mul]

variable [FiniteDimensional k V]

/-- The coevaluation `k → V* ⊗ V` is a homomorphism of representations when the dual carries
the action through an inverse of the antipode. -/
theorem isRepHom_coevaluationFlip (ρ : A →ₐ[k] Module.End k V) :
    IsRepHom (trivialRep k A) (tensorRep (leftDualRep hT hT' ρ) ρ) (coevaluationFlip k V) := by
  intro a
  apply LinearMap.ext_ring
  apply (TensorProduct.comm k V (Module.Dual k V)).symm.injective
  apply tensorDualToEnd_injective
  have h1 : ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * T ((ℛ k a).left i) =
      Coalgebra.counit (R := k) a • (1 : A) := by
    rw [← hT (∑ i ∈ (ℛ k a).index, (ℛ k a).right i * T ((ℛ k a).left i)), map_sum]
    simp only [antipode_mul_antidistrib, hT']
    rw [sum_mul_antipode_eq_smul (ℛ k a), map_smul, antipodeInv_one hT]
  have key := congrArg ρ h1
  simp only [map_sum, map_smul, map_mul, map_one] at key
  simp only [LinearMap.comp_apply]
  rw [trivialRep_apply, mul_one, tensorRep_eq_sum, LinearMap.sum_apply, map_sum, map_sum]
  rw [show (coevaluationFlip k V) (Coalgebra.counit a) =
      (Coalgebra.counit (R := k) a) • coevaluationFlip k V 1 by
    rw [← map_smul, smul_eq_mul, mul_one]]
  rw [map_smul, map_smul]
  have h2 : (TensorProduct.comm k V (Module.Dual k V)).symm (coevaluationFlip k V 1) =
      coevaluation k V 1 := (TensorProduct.comm k V (Module.Dual k V)).symm_apply_apply _
  rw [h2, tensorDualToEnd_coevaluation]
  refine Eq.trans key.symm ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := tensorDualToEnd_map (ρ ((ℛ k a).right i)) (ρ (T ((ℛ k a).left i)))
    (coevaluation k V 1)
  rw [tensorDualToEnd_coevaluation] at h
  rw [LinearMap.id_comp] at h
  refine h.symm.trans (congrArg _ ?_)
  change _ = (TensorProduct.comm k V (Module.Dual k V)).symm
    (TensorProduct.map (leftDualRep hT hT' ρ ((ℛ k a).left i)) (ρ ((ℛ k a).right i))
      (TensorProduct.comm k V (Module.Dual k V) (coevaluation k V 1)))
  generalize coevaluation k V 1 = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end InverseAntipode

section Zigzag

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The coevaluation `k → V* ⊗ V` sends `c` to `c • ∑ bᵢ* ⊗ bᵢ`, for the basis `bᵢ` of `V` that
Mathlib's coevaluation uses. -/
theorem coevaluationFlip_apply (c : k) :
    coevaluationFlip k V c = c • ∑ i : Module.Basis.ofVectorSpaceIndex k V,
      (Module.Basis.ofVectorSpace k V).coord i ⊗ₜ[k] (Module.Basis.ofVectorSpace k V) i := by
  have h : coevaluationFlip k V 1 = ∑ i : Module.Basis.ofVectorSpaceIndex k V,
      (Module.Basis.ofVectorSpace k V).coord i ⊗ₜ[k] (Module.Basis.ofVectorSpace k V) i := by
    rw [coevaluationFlip, LinearMap.comp_apply, coevaluation_apply_one, map_sum]
    rfl
  rw [← h, ← map_smul, smul_eq_mul, mul_one]

/-- The zigzag identity on `V` for the evaluation `V ⊗ V* → k` and the coevaluation
`k → V* ⊗ V`. -/
theorem contractFlip_assoc_coevaluationFlip :
    (contractFlip k V).rTensor V ∘ₗ
        (TensorProduct.assoc k V (Module.Dual k V) V).symm.toLinearMap ∘ₗ
          (coevaluationFlip k V).lTensor V =
      (TensorProduct.lid k V).symm.toLinearMap ∘ₗ (TensorProduct.rid k V).toLinearMap := by
  refine TensorProduct.ext' fun v c => ?_
  apply (TensorProduct.lid k V).injective
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, coevaluationFlip_apply,
    TensorProduct.tmul_smul, TensorProduct.tmul_sum, map_smul, map_sum,
    LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
    contractFlip_tmul, TensorProduct.rid_tmul, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul]
  exact congrArg (c • ·) ((Module.Basis.ofVectorSpace k V).sum_repr v)

/-- The zigzag identity on `V*` for the evaluation `V ⊗ V* → k` and the coevaluation
`k → V* ⊗ V`. -/
theorem contractFlip_assoc_coevaluationFlip' :
    (contractFlip k V).lTensor (Module.Dual k V) ∘ₗ
        (TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).toLinearMap ∘ₗ
          (coevaluationFlip k V).rTensor (Module.Dual k V) =
      (TensorProduct.rid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        (TensorProduct.lid k (Module.Dual k V)).toLinearMap := by
  refine TensorProduct.ext' fun c φ => ?_
  apply (TensorProduct.rid k (Module.Dual k V)).injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    coevaluationFlip_apply, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul,
    TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
  simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    contractFlip_tmul, TensorProduct.rid_tmul, LinearMap.comp_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul]
  exact congrArg (c • ·) ((Module.Basis.ofVectorSpace k V).sum_dual_apply_smul_coord φ)

end Zigzag

end Hopf

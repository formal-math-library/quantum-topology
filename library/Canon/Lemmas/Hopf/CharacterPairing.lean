/-
The tensor product of two quantum characters evaluated on a two-tensor.
-/
import Canon.Hopf.QuantumTrace
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.SweedlerRep

/-!
# Pairs of quantum characters on two-tensors

Let `A` be a Hopf algebra over a commutative ring `k`, let `ρ` and `σ` be representations of `A`
on finite free `k`-modules `V` and `W`, and let `g` be an element of `A`.  The tensor product of
the quantum characters `χ_ρ x = tr (ρ (g x))` and `χ_σ y = tr (σ (g y))` is a linear form on
`A ⊗ A`; its value on a two-tensor `T` is written `(χ_ρ ⊗ χ_σ)(T)` below.

* `Hopf.mul'_map_quantumCharacter_eq_trace`: `(χ_ρ ⊗ χ_σ)(T)` is the trace of the action of
  `(g ⊗ g) T` on `V ⊗ W`.
* `Hopf.mul'_map_quantumCharacter_comm`: exchanging the two representations amounts to flipping
  the two-tensor.
* `Hopf.mul'_map_quantumCharacter_mul_comm`: `(χ_ρ ⊗ χ_σ)(X Y) = (χ_ρ ⊗ χ_σ)(Y X)` when `X`
  commutes with `g ⊗ g`.
* `Hopf.IsUniversalRMatrix.mul'_map_quantumCharacter_monodromy_symm`: on the monodromy `R₂₁ R` of
  a universal R-matrix, at a group-like `g`, the value is symmetric in the two representations.
* `Hopf.IsUniversalRMatrix.mul'_map_quantumCharacter_trivialRep`: with the trivial representation
  in the first place, the value on the monodromy is the quantum dimension of the second.
* `Hopf.quantumCharacter_eq_of_isRepHom`: isomorphic representations have the same quantum
  character.
* `Hopf.mul'_map_quantumCharacter_scalarRep`: for two characters `χ`, `χ'` of `A`, acting by
  scalars on `k`, the value is `χ g * χ' g * (χ ⊗ χ')(T)`.
* `Hopf.mul'_map_quantumCharacter_one_one`: at `g = 1` the value on `1 ⊗ 1` is the product of
  the ranks.
* `Hopf.mul'_map_quantumCharacter_one_monodromy`: for `R = 1 ⊗ 1` and `v = 1` the balancing
  element is `1`, and the value on the monodromy is the product of the ranks.
-/

open TensorProduct HopfAlgebra

namespace Hopf

section Algebra

variable {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Free k W]
  [Module.Finite k W]

/-- The value of `tr ⊗ tr` on `(g ⊗ g) T` is the value of the tensor product of the quantum
characters at `g` on `T`. -/
theorem mul'_map_trace_tmul_self_mul (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : A) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (LinearMap.trace k V ∘ₗ ρ.toLinearMap)
        (LinearMap.trace k W ∘ₗ σ.toLinearMap) (g ⊗ₜ[k] g * T)) =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    rfl
  | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, map_add, map_add]

/-- The value of the tensor product of two quantum characters at `g` on a two-tensor `T` is the
trace of the action of `(g ⊗ g) T` on the tensor product of the two modules. -/
theorem mul'_map_quantumCharacter_eq_trace (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) (g : A) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) T) =
      LinearMap.trace k (V ⊗[k] W) (extTensorRep ρ σ (g ⊗ₜ[k] g * T)) := by
  rw [← mul'_map_trace_tmul_self_mul]
  induction (g ⊗ₜ[k] g * T) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [extTensorRep_tmul, TensorProduct.map_tmul]
    exact (LinearMap.trace_tensorProduct' (ρ a) (σ b)).symm
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

/-- Exchanging the two representations amounts to flipping the two-tensor. -/
theorem mul'_map_quantumCharacter_comm (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (g : A) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter σ g) (quantumCharacter ρ g)
        (TensorProduct.comm k A A T)) =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add, map_add]

/-- The tensor product of two quantum characters at `g` takes the same value on `X Y` and on
`Y X` when `X` commutes with `g ⊗ g`. -/
theorem mul'_map_quantumCharacter_mul_comm (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) (g : A) {X : A ⊗[k] A} (hX : X * g ⊗ₜ[k] g = g ⊗ₜ[k] g * X)
    (Y : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) (X * Y)) =
      LinearMap.mul' k k
        (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) (Y * X)) := by
  rw [mul'_map_quantumCharacter_eq_trace, mul'_map_quantumCharacter_eq_trace, ← mul_assoc, ← hX,
    mul_assoc, map_mul, LinearMap.trace_mul_comm, ← map_mul, mul_assoc]

/-- Representations related by a linear isomorphism that commutes with the actions have the
same quantum character. -/
theorem quantumCharacter_eq_of_isRepHom {V' : Type*} [AddCommGroup V'] [Module k V']
    [Module.Free k V'] [Module.Finite k V'] {ρ : A →ₐ[k] Module.End k V}
    {ρ' : A →ₐ[k] Module.End k V'} (e : V ≃ₗ[k] V') (he : IsRepHom ρ ρ' e.toLinearMap) (g : A) :
    quantumCharacter ρ' g = quantumCharacter ρ g := by
  refine LinearMap.ext fun x => ?_
  rw [quantumCharacter_apply', quantumCharacter_apply', ← LinearMap.trace_conj' (ρ (g * x)) e]
  congr 1
  refine LinearMap.ext fun y => ?_
  have h := LinearMap.congr_fun (he (g * x)) (e.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [LinearEquiv.conj_apply_apply, h]

/-- For two characters `χ` and `χ'` of `A`, acting by scalars on `k`, the tensor product of the
quantum characters at `g` takes on a two-tensor `T` the value `χ g * χ' g * (χ ⊗ χ')(T)`. -/
theorem mul'_map_quantumCharacter_scalarRep (χ χ' : A →ₐ[k] k) (g : A) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter (scalarRep 1 χ) g)
        (quantumCharacter (scalarRep 1 χ') g) T) =
      χ g * χ' g * Algebra.TensorProduct.lift χ χ' (fun _ _ => Commute.all _ _) T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, quantumCharacter_apply',
      quantumCharacter_apply', trace_scalarRep, trace_scalarRep,
      Algebra.TensorProduct.lift_tmul, map_mul, map_mul, Nat.cast_one, mul_one, mul_one]
    ring
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]

/-- At `g = 1` the tensor product of the quantum characters takes on `1 ⊗ 1` the value
`rank V * rank W`. -/
theorem mul'_map_quantumCharacter_one_one (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ 1) (quantumCharacter σ 1)
        (1 : A ⊗[k] A)) = (Module.finrank k V : k) * (Module.finrank k W : k) := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply,
    quantumCharacter_one, quantumCharacter_one, quantumDim_eq_trace, quantumDim_eq_trace,
    map_one ρ, map_one σ, LinearMap.trace_one, LinearMap.trace_one]

end Algebra

section Hopf

variable {k A V W : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Free k W]
  [Module.Finite k W]

/-- A universal R-matrix commutes with `g ⊗ g` for a group-like `g`. -/
theorem IsUniversalRMatrix.mul_tmul_self {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {g : A}
    (hg : IsGroupLikeElem k g) : R * g ⊗ₜ[k] g = g ⊗ₜ[k] g * R := by
  have h := hR.mul_comul g
  rwa [hg.comul_eq_tmul_self, TensorProduct.comm_tmul] at h

/-- The Hopf link is symmetric: on the monodromy `R₂₁ R` of a universal R-matrix `R`, the
tensor product of the quantum characters at a group-like `g` takes the same value for the two
orders of the representations. -/
theorem IsUniversalRMatrix.mul'_map_quantumCharacter_monodromy_symm {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {g : A} (hg : IsGroupLikeElem k g)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g)
        (TensorProduct.comm k A A R * R)) =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter σ g) (quantumCharacter ρ g)
        (TensorProduct.comm k A A R * R)) := by
  rw [← mul'_map_quantumCharacter_comm σ ρ g (TensorProduct.comm k A A R * R), comm_mul,
    TensorProduct.comm_comm, mul'_map_quantumCharacter_mul_comm ρ σ g (hR.mul_tmul_self hg)]

/-- The quantum character of the trivial representation at an element `g` with `ε g = 1` is the
counit. -/
theorem quantumCharacter_trivialRep {g : A} (hg : Coalgebra.counit (R := k) g = 1) :
    quantumCharacter (trivialRep k A) g = Coalgebra.counit (R := k) (A := A) := by
  refine LinearMap.ext fun x => ?_
  rw [quantumCharacter_apply, quantumTrace_trivialRep, hg, one_mul, trivialRep_apply, mul_one]

/-- The tensor product of the counit and a linear form `f`, on a two-tensor `T`, is the value
of `f` on `(ε ⊗ id)(T)`. -/
theorem mul'_map_counit (f : A →ₗ[k] k) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (Coalgebra.counit (R := k) (A := A)) f T) =
      f (counitLeft k A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply, counitLeft_tmul, map_smul, smul_eq_mul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

/-- A Hopf link with one component labelled by the trivial representation is an unknot: on the
monodromy of a universal R-matrix, the tensor product of the quantum characters of the trivial
representation and of `σ`, at a group-like `g`, is the quantum dimension of `σ`. -/
theorem IsUniversalRMatrix.mul'_map_quantumCharacter_trivialRep {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {g : A} (hg : IsGroupLikeElem k g)
    (σ : A →ₐ[k] Module.End k W) :
    LinearMap.mul' k k (TensorProduct.map (quantumCharacter (trivialRep k A) g)
        (quantumCharacter σ g) (TensorProduct.comm k A A R * R)) = quantumDim σ g := by
  rw [quantumCharacter_trivialRep hg.counit_eq_one, mul'_map_counit, map_mul, counitLeft_comm,
    hR.counitRight_eq_one, hR.counitLeft_eq_one, mul_one, quantumCharacter_one]

/-- For `R = 1 ⊗ 1` and `v = 1` the tensor product of the quantum characters at the balancing
element takes on the monodromy the value `rank V * rank W`. -/
theorem mul'_map_quantumCharacter_one_monodromy (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    LinearMap.mul' k k
        (TensorProduct.map (quantumCharacter ρ (balancingElement k (1 : A ⊗[k] A) (1 : A)))
          (quantumCharacter σ (balancingElement k (1 : A ⊗[k] A) (1 : A)))
          (TensorProduct.comm k A A (1 : A ⊗[k] A) * 1)) =
      (Module.finrank k V : k) * (Module.finrank k W : k) := by
  have hu : drinfeldElement k (1 : A ⊗[k] A) = 1 := by
    rw [drinfeldElement, Algebra.TensorProduct.one_def, LinearMap.lTensor_tmul, antipode_one,
      TensorProduct.comm_tmul, LinearMap.mul'_apply, one_mul]
  rw [balancingElement_one, hu, comm_one, one_mul, mul'_map_quantumCharacter_one_one]

end Hopf

end Hopf

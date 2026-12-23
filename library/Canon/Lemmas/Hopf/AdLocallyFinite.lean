/-
The ad-locally finite part of a Hopf algebra is a left coideal subalgebra.
-/
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.RingTheory.HopfAlgebra.BraidedDual
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The ad-locally finite part is a left coideal subalgebra

Let `U'` be the part of a Hopf algebra `U` over a field on which the adjoint action is locally
finite. It contains `1`, is closed under products because the adjoint action respects products,
and satisfies `Δ(U') ⊆ U ⊗ U'`: this is a theorem of Joseph and Letzter, read off from the
identity `∑ x₁ ⊗ ad h x₂ = ∑ (S h₁ ⊗ 1) Δ(ad h₂ x) (h₃ ⊗ 1)`, which is proved in the convolution
algebra of linear maps `U → U ⊗ U`.

## Main results

* `HopfAlgebra.one_mem_adLocallyFinitePart`, `HopfAlgebra.mul_mem_adLocallyFinitePart`.
* `HopfAlgebra.comul_mem_range_adLocallyFinitePart`.
-/

universe u v

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

section Convolution

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- An algebra map turns the convolution identity `S * id = 1` into `(f ∘ S) * f = 1`. -/
theorem comp_antipode_mul_toConv {B : Type*} [Ring B] [Algebra R B] (f : A →ₐ[R] B) :
    toConv (f.toLinearMap ∘ₗ antipode R) * toConv f.toLinearMap = 1 := by
  apply WithConv.ext
  have h := (LinearMap.algHom_comp_convMul_distrib f (toConv (antipode R (A := A)))
    (toConv LinearMap.id)).symm
  simp only [LinearMap.comp_id] at h
  rw [h, LinearMap.antipode_mul_id]
  exact LinearMap.ext fun c => by simp

/-- The coproduct is the convolution product of the two embeddings of `A` into `A ⊗ A`. -/
theorem toConv_comul_eq_includeLeft_mul_includeRight :
    toConv (comul : A →ₗ[R] A ⊗[R] A) =
      toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap *
        toConv (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toLinearMap := by
  ext x
  rw [(ℛ R x).convMul_apply]
  simp [← (ℛ R x).eq]

/-- The composite of the coproduct with the adjoint action on a fixed element, conjugated in the
first factor, is the adjoint action in the second factor:
`∑ (S h₁ ⊗ 1) Δ(ad h₂ x) (h₃ ⊗ 1) = ∑ x₁ ⊗ ad h x₂`. -/
theorem lTensor_adjoint_comul_eq (h x : A) :
    (Hopf.adjoint R h).lTensor A (comul x) =
      ((toConv ((Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap ∘ₗ antipode R) *
        toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ (Hopf.adjoint R).flip x) *
        toConv (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toLinearMap) :
          WithConv (A →ₗ[R] A ⊗[R] A)) h := by
  set i1 : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  set i2 : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  set c : WithConv (A →ₗ[R] A ⊗[R] A) :=
    toConv (LinearMap.toSpanSingleton R (A ⊗[R] A) (comul x) ∘ₗ counit) with hc
  set D : WithConv (A →ₗ[R] A ⊗[R] A) := toConv (comul : A →ₗ[R] A ⊗[R] A) with hD
  have hmulRight : toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ LinearMap.mulRight R x) = D * c := by
    ext a
    have e := congrArg (TensorProduct.lift (LinearMap.lsmul R A).flip)
      (sum_tmul_counit_eq (ℛ R a))
    simp only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
      one_smul] at e
    rw [(ℛ R a).convMul_apply]
    change comul (a * x) = _
    rw [Bialgebra.comul_mul]
    conv_lhs => rw [← e]
    simp [hc, hD, map_sum, Finset.sum_mul]
  have hinv : toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ antipode R) =
      toConv (i2.toLinearMap ∘ₗ antipode R) * toConv (i1.toLinearMap ∘ₗ antipode R) := by
    refine (left_inv_eq_right_inv ?_ (LinearMap.comul_right_inv (R := R) (C := A))).symm
    rw [toConv_comul_eq_includeLeft_mul_includeRight]
    rw [show toConv (i2.toLinearMap ∘ₗ antipode R) * toConv (i1.toLinearMap ∘ₗ antipode R) *
        (toConv i1.toLinearMap * toConv i2.toLinearMap) =
        toConv (i2.toLinearMap ∘ₗ antipode R) *
          (toConv (i1.toLinearMap ∘ₗ antipode R) * toConv i1.toLinearMap) *
          toConv i2.toLinearMap from by simp only [mul_assoc],
      comp_antipode_mul_toConv, mul_one, comp_antipode_mul_toConv]
  have had : toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ (Hopf.adjoint R).flip x) =
      toConv i1.toLinearMap * toConv i2.toLinearMap * c *
        (toConv (i2.toLinearMap ∘ₗ antipode R) * toConv (i1.toLinearMap ∘ₗ antipode R)) := by
    rw [← hinv, ← toConv_comul_eq_includeLeft_mul_includeRight, ← hD, ← hmulRight]
    apply WithConv.ext
    have e := LinearMap.algHom_comp_convMul_distrib (Bialgebra.comulAlgHom R A)
      (toConv (LinearMap.mulRight R x)) (toConv (antipode R (A := A)))
    rw [← Hopf.toConv_adjoint_flip] at e
    simpa using e
  have key : toConv (i1.toLinearMap ∘ₗ antipode R) *
      toConv ((comul : A →ₗ[R] A ⊗[R] A) ∘ₗ (Hopf.adjoint R).flip x) * toConv i1.toLinearMap =
      toConv i2.toLinearMap * c * toConv (i2.toLinearMap ∘ₗ antipode R) := by
    rw [had, show toConv (i1.toLinearMap ∘ₗ antipode R) *
        (toConv i1.toLinearMap * toConv i2.toLinearMap * c *
          (toConv (i2.toLinearMap ∘ₗ antipode R) * toConv (i1.toLinearMap ∘ₗ antipode R))) *
        toConv i1.toLinearMap =
        toConv (i1.toLinearMap ∘ₗ antipode R) * toConv i1.toLinearMap *
          (toConv i2.toLinearMap * c * toConv (i2.toLinearMap ∘ₗ antipode R)) *
          (toConv (i1.toLinearMap ∘ₗ antipode R) * toConv i1.toLinearMap) from by
        simp only [mul_assoc], comp_antipode_mul_toConv, one_mul, mul_one]
  rw [key]
  have hc' : toConv i2.toLinearMap * c =
      toConv (LinearMap.mulRight R (comul x) ∘ₗ i2.toLinearMap) := by
    ext a
    have e := congrArg (TensorProduct.lift (LinearMap.lsmul R A).flip)
      (sum_tmul_counit_eq (ℛ R a))
    simp only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
      one_smul] at e
    rw [(ℛ R a).convMul_apply]
    conv_rhs => rw [← e]
    simp [hc, map_sum]
  rw [hc', (ℛ R h).convMul_apply]
  induction (comul x : A ⊗[R] A) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [i2, Hopf.adjoint_eq_sum, tmul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  | add s t hs ht => rw [map_add, hs, ht]; simp [mul_add, add_mul, Finset.sum_add_distrib]

end Convolution

section Field

variable {k : Type u} [Field k] {U : Type v} [Ring U] [HopfAlgebra k U]

/-- The adjoint action of the braided dual file is `Hopf.adjoint`. -/
theorem adjointAction_eq_hopfAdjoint (a x : U) :
    adjointAction (k := k) a x = Hopf.adjoint k a x := by
  have key : ∀ t : U ⊗[k] U, sandwich ((antipode k : U →ₗ[k] U).lTensor U t) x =
      LinearMap.mul' k U (TensorProduct.map (LinearMap.mulRight k x) (antipode k) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [sandwich, mul_assoc]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  exact key _

/-- An element whose adjoint orbit lies in a finite-dimensional space is ad-locally finite. -/
theorem mem_adLocallyFinitePart_of_forall {x : U} (N : Submodule k U) [Module.Finite k N]
    (h : ∀ a : U, Hopf.adjoint k a x ∈ N) : x ∈ adLocallyFinitePart k U := by
  have hle : LinearMap.range ((Hopf.adjoint k).flip x) ≤ N := by
    rintro _ ⟨a, rfl⟩
    exact h a
  refine ⟨LinearMap.range ((Hopf.adjoint k).flip x), Submodule.finiteDimensional_of_le hle,
    ⟨(1 : U), Hopf.adjoint_one_left x⟩, ?_⟩
  rintro b _ ⟨a, rfl⟩
  exact ⟨b * a, by simp [adjointAction_eq_hopfAdjoint, Hopf.adjoint_mul_left]⟩

/-- The unit is ad-locally finite. -/
theorem one_mem_adLocallyFinitePart : (1 : U) ∈ adLocallyFinitePart k U :=
  mem_adLocallyFinitePart_of_forall (Submodule.span k {(1 : U)}) fun a => by
    rw [Hopf.adjoint_one_right, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The ad-locally finite part is closed under products. -/
theorem mul_mem_adLocallyFinitePart {x y : U} (hx : x ∈ adLocallyFinitePart k U)
    (hy : y ∈ adLocallyFinitePart k U) : x * y ∈ adLocallyFinitePart k U := by
  obtain ⟨W, hW, hxW, hWs⟩ := hx
  obtain ⟨W', hW', hyW', hW's⟩ := hy
  have : Module.Finite k ↥(W * W') := Module.Finite.iff_fg.2
    (Submodule.FG.mul (Module.Finite.iff_fg.1 hW) (Module.Finite.iff_fg.1 hW'))
  refine mem_adLocallyFinitePart_of_forall (W * W') fun a => ?_
  rw [Hopf.adjoint_mul_right]
  refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ ?_ <;>
    rw [← adjointAction_eq_hopfAdjoint]
  exacts [hWs _ _ hxW, hW's _ _ hyW']

/-- The ad-locally finite part is a left coideal: `Δ(U') ⊆ U ⊗ U'`. -/
theorem comul_mem_range_adLocallyFinitePart {x : U} (hx : x ∈ adLocallyFinitePart k U) :
    (comul x : U ⊗[k] U) ∈ LinearMap.range ((adLocallyFinitePart k U).subtype.lTensor U) := by
  classical
  obtain ⟨W, hW, hxW, hWs⟩ := hx
  obtain ⟨g, hg⟩ : ∃ g : Finset U, Submodule.span k (g : Set U) = W := Module.Finite.iff_fg.1 hW
  obtain ⟨N, hN, hsub⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    ((comul : U →ₗ[k] U ⊗[k] U) '' (g : Set U)) (g.finite_toSet.image _)
  have hW' : ∀ w ∈ W, (comul w : U ⊗[k] U) ∈ LinearMap.range (N.subtype.lTensor U) := by
    intro w hw
    have hle : Submodule.span k (g : Set U) ≤
        (LinearMap.range (N.subtype.lTensor U)).comap (comul : U →ₗ[k] U ⊗[k] U) :=
      Submodule.span_le.2 fun v hv => hsub ⟨v, hv, rfl⟩
    exact hle (hg ▸ hw)
  have hconj : ∀ (p q : U) (t : U ⊗[k] U), t ∈ LinearMap.range (N.subtype.lTensor U) →
      (p ⊗ₜ[k] (1 : U)) * t * (q ⊗ₜ[k] 1) ∈ LinearMap.range (N.subtype.lTensor U) := by
    rintro p q _ ⟨s, rfl⟩
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact ⟨(p * a * q) ⊗ₜ b, by simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
    | add s t hs ht =>
      rw [map_add, mul_add, add_mul]
      exact Submodule.add_mem _ hs ht
  have hmem : ∀ a : U, (Hopf.adjoint k a).lTensor U (comul x) ∈
      LinearMap.range (N.subtype.lTensor U) := by
    intro a
    rw [lTensor_adjoint_comul_eq, (ℛ k a).convMul_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [(ℛ k ((ℛ k a).left i)).convMul_apply, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hw := hWs ((ℛ k ((ℛ k a).left i)).right j) x hxW
    rw [adjointAction_eq_hopfAdjoint] at hw
    exact hconj _ _ _ (hW' _ hw)
  have hmem' : ∀ (φ : U →ₗ[k] k) (t : U ⊗[k] U), t ∈ LinearMap.range (N.subtype.lTensor U) →
      TensorProduct.lid k U (φ.rTensor U t) ∈ N := by
    rintro φ _ ⟨s, rfl⟩
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using N.smul_mem (φ a) b.2
    | add s t hs ht => simp only [map_add]; exact N.add_mem hs ht
  let B := Module.Free.chooseBasis k U
  have hcoord : ∀ i, TensorProduct.lid k U ((B.coord i).rTensor U (comul x)) ∈
      adLocallyFinitePart k U := by
    intro i
    refine mem_adLocallyFinitePart_of_forall N fun a => ?_
    have e : ∀ t : U ⊗[k] U, Hopf.adjoint k a (TensorProduct.lid k U ((B.coord i).rTensor U t)) =
        TensorProduct.lid k U ((B.coord i).rTensor U ((Hopf.adjoint k a).lTensor U t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [e]
    exact hmem' _ _ (hmem a)
  set f := TensorProduct.equivFinsuppOfBasisLeft (N := U) B with hf
  rw [← f.symm_apply_apply (comul x), hf, TensorProduct.equivFinsuppOfBasisLeft_symm_apply,
    Finsupp.sum]
  refine Submodule.sum_mem _ fun i _ => ⟨B i ⊗ₜ ⟨_, hcoord i⟩, ?_⟩
  simp [TensorProduct.equivFinsuppOfBasisLeft_apply]

end Field

end HopfAlgebra

/-
Balanced functions as linear forms on the tensor product of two tensor products of lattices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.LegFunctions

/-!
# Two families of factors

The balanced functions on `G^(γ ⊕ δ) × S` are the linear forms on the tensor products of lattices
over the factors `γ` and over the factors `δ`, taken together.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.gluedFunction z`: the function of a form.

## Main results

* `FurtherTheory.GinzburgKazhdan.gluedFunction_mem_balancedFunctions`: it is balanced.
* `FurtherTheory.GinzburgKazhdan.exists_gluedFunction_eq`: every balanced function is of this form.
* `FurtherTheory.GinzburgKazhdan.eq_zero_of_gluedFunction_eq_zero`: it determines the form.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)}
  {hS : HasAbelianCentralisers S} {α γ δ : Type}

/-- Two families of representations with cyclic vectors, put side by side. -/
def CyclicFamily.sum (C : CyclicFamily G γ) (D : CyclicFamily G δ) : CyclicFamily G (γ ⊕ δ) where
  rep := Sum.elim C.rep D.rep
  vec := Sum.rec C.vec D.vec
  span_eq_top := Sum.rec C.span_eq_top D.span_eq_top

/-- A linear form on a tensor product of lattices is determined by the translates. -/
theorem CyclicFamily.form_eq_zero [Fintype α] [Nonempty α] (C : CyclicFamily G α)
    {y : C.Tensor hS →ₗ[SliceRing S] SliceRing S} (h : ∀ g, y (C.point hS g) = 0) : y = 0 := by
  classical
  have h0 : CyclicFamily.multi y = 0 := C.multilinearMap_ext hS h
  obtain ⟨a⟩ := ‹Nonempty α›
  refine LinearMap.ext fun t ↦ ?_
  induction t using PiTensorProduct.induction_on with
  | smul_tprod x w =>
    have := (PiTensorProduct.tprod (CentraliserAlgebra S)).map_update_smul w a x (w a)
    rw [Function.update_eq_self] at this
    rw [← this]
    exact congrArg (fun z : MultilinearMap _ _ _ ↦ z _) h0
  | add t t' ht ht' => rw [map_add, ht, ht', map_add]

section

variable [Algebra.Smooth ℂ G.functions] [DecidableEq α] [Fintype α]

/-- The function of a linear form on a tensor product of lattices is balanced. -/
theorem CyclicFamily.mem_balancedFunctions (hsec : HasCentraliserSections S)
    (C : CyclicFamily G α) (y : C.Tensor hS →ₗ[SliceRing S] SliceRing S) :
    (fun g s ↦ sliceEval s (y (C.point hS g))) ∈ balancedFunctions S α := by
  refine ⟨C.mem_regularFunctions hS (CyclicFamily.multi y), fun s x hx g a b ↦ ?_⟩
  obtain ⟨ξ, rfl⟩ := hsec s x hx
  let ξ' := SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) ξ
  have key (a : α) : legDerivative (valueAt s ξ.1) a
      (fun g s ↦ sliceEval s (y (C.point hS g))) g s = -sliceEval s (y (ξ' • C.point hS g)) := by
    refine (C.legDerivative_eq hS (CyclicFamily.multi y) (fun _ _ ↦ rfl) ξ a g s).trans ?_
    refine congrArg (fun t ↦ -sliceEval s (y t))
      (((PiTensorProduct.tprod (CentraliserAlgebra S)).map_update_smul _ a _ _).trans ?_)
    rw [Function.update_eq_self]
    rfl
  rw [key a, key b]

end

variable {C : CyclicFamily G γ} {D : CyclicFamily G δ}

/-- The function on `G^(γ ⊕ δ) × S` of a linear form on two tensor products of lattices. -/
def gluedFunction (z : C.Tensor hS ⊗[CentraliserAlgebra S] D.Tensor hS →ₗ[SliceRing S] SliceRing S)
    (g : γ ⊕ δ → PointGroup G) (s : S) : ℂ :=
  sliceEval s (z (C.point hS (g ∘ Sum.inl) ⊗ₜ D.point hS (g ∘ Sum.inr)))

/-- The tensor products of lattices over two families of factors, taken together. -/
def sumEquiv (C : CyclicFamily G γ) (D : CyclicFamily G δ) :
    C.Tensor hS ⊗[CentraliserAlgebra S] D.Tensor hS ≃ₗ[CentraliserAlgebra S] (C.sum D).Tensor hS :=
  PiTensorProduct.tmulEquivDep (CentraliserAlgebra S) fun a ↦ Lattice hS ((C.sum D).rep a)

/-- The equivalence on the tensor products of the translates. -/
theorem sumEquiv_symm_point (g : γ ⊕ δ → PointGroup G) :
    (sumEquiv C D).symm ((C.sum D).point hS g) =
      C.point hS (g ∘ Sum.inl) ⊗ₜ D.point hS (g ∘ Sum.inr) :=
  PiTensorProduct.tmulEquivDep_symm_apply _ _ ((C.sum D).translate hS g)

variable [Fintype γ] [Fintype δ]

/-- The function determines the form. -/
theorem eq_zero_of_gluedFunction_eq_zero [Nonempty (γ ⊕ δ)]
    {z : C.Tensor hS ⊗[CentraliserAlgebra S] D.Tensor hS →ₗ[SliceRing S] SliceRing S}
    (h : gluedFunction z = 0) : z = 0 := by
  have h' := (C.sum D).form_eq_zero
    (y := z ∘ₗ (sumEquiv C D).symm.toLinearMap.restrictScalars (SliceRing S)) fun g ↦
      ext_sliceEval fun s ↦ (congrArg (fun t ↦ sliceEval s (z t)) (sumEquiv_symm_point g)).trans
        ((congrFun₂ h g s).trans (map_zero _).symm)
  refine LinearMap.ext fun t ↦ ?_
  have := LinearMap.congr_fun h' (sumEquiv C D t)
  simpa using this

variable [Algebra.Smooth ℂ G.functions] [DecidableEq γ] [DecidableEq δ]

/-- The function of a form is balanced. -/
theorem gluedFunction_mem_balancedFunctions (hsec : HasCentraliserSections S)
    (z : C.Tensor hS ⊗[CentraliserAlgebra S] D.Tensor hS →ₗ[SliceRing S] SliceRing S) :
    gluedFunction z ∈ balancedFunctions S (γ ⊕ δ) := by
  convert (C.sum D).mem_balancedFunctions hsec
    (z ∘ₗ (sumEquiv C D).symm.toLinearMap.restrictScalars (SliceRing S)) using 3 with g s
  exact congrArg (fun t ↦ sliceEval s (z t)) (sumEquiv_symm_point g).symm

/-- Every balanced function is the function of a form. -/
theorem exists_gluedFunction_eq [Nonempty (γ ⊕ δ)] (hS : HasAbelianCentralisers S)
    {F : (γ ⊕ δ → PointGroup G) → S → ℂ} (hF : F ∈ balancedFunctions S (γ ⊕ δ)) :
    ∃ (C : CyclicFamily G γ) (D : CyclicFamily G δ)
      (z : C.Tensor hS ⊗[CentraliserAlgebra S] D.Tensor hS →ₗ[SliceRing S] SliceRing S),
        gluedFunction z = F := by
  obtain ⟨E, y, hy⟩ := exists_form_of_mem_balancedFunctions hS hF
  let τ := PiTensorProduct.tmulEquivDep (CentraliserAlgebra S) fun a ↦ Lattice hS (E.rep a)
  refine ⟨⟨fun a ↦ E.rep (.inl a), fun a ↦ E.vec (.inl a), fun a ↦ E.span_eq_top (.inl a)⟩,
    ⟨fun a ↦ E.rep (.inr a), fun a ↦ E.vec (.inr a), fun a ↦ E.span_eq_top (.inr a)⟩,
    y ∘ₗ τ.toLinearMap.restrictScalars (SliceRing S), funext₂ fun g s ↦ ?_⟩
  rw [hy]
  refine congrArg (fun t ↦ sliceEval s (y t)) ?_
  exact (τ.symm_apply_eq.1 (PiTensorProduct.tmulEquivDep_symm_apply _ _ (E.translate hS g))).symm

end FurtherTheory.GinzburgKazhdan

/-
Tensor products of representations of the base changes of a flat subalgebra over a domain
inside an algebra with a coproduct over its fraction field.
-/
import Canon.Lemmas.Hopf.SubalgebraHopf
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Tensor products of representations of an integral form

Let `A` be a domain with fraction field `K`, let `H` be a `K`-algebra with an algebra map
`Δ : H → H ⊗[K] H`, and let `S` be an `A`-subalgebra of `H`, flat over `A`, such that `Δ` maps
`S` into the image of `S ⊗[A] S`.  Flatness makes the map `S ⊗[A] S → H ⊗[K] H` injective
(`Subalgebra.tensorVal_injective`), so `Δ` restricts to an algebra map `S → S ⊗[A] S`
(`Subalgebra.comulRestrict`).

So for a commutative `A`-algebra `k` and two representations `ρ`, `σ` of the base change
`k ⊗[A] S` on `k`-modules `V`, `W` there is a tensor product representation on `V ⊗[k] W`:
`1 ⊗ x` acts as `∑ ρ (1 ⊗ x₁) ⊗ σ (1 ⊗ x₂)` when `Δ x` is the image of `∑ x₁ ⊗ x₂`
(`Subalgebra.tensorRep`).  It is natural, associative when `Δ` is coassociative, and has the
representation through a counit as unit.  No Hopf algebra structure on `H` or on `k ⊗[A] S` is
used: `Δ` and the counit are arguments.

## Main definitions

* `Subalgebra.pairRep S ρ σ`: the action of `S ⊗[A] S` on `V ⊗[k] W`.
* `Subalgebra.comulRestrict S Δ hΔ`: the restriction of `Δ` to `S`.
* `Subalgebra.tensorRep S Δ hΔ ρ σ`: the tensor product representation of `k ⊗[A] S`.
* `Subalgebra.counitRep S k ε hε`: the representation of `k ⊗[A] S` on `k` through a counit.

## Main results

* `Subalgebra.tensorRep_one_tmul`: the action of `1 ⊗ x` on a tensor product.
* `Subalgebra.tensorRep_eq_tensorRep_hopfAlgebraOfFractionRing`: when `H` is a Hopf algebra and
  `S` inherits its structure, this is the tensor product of representations of the bialgebra
  `k ⊗[A] S`.
* `Subalgebra.isRepHom_map_tensorRep`, `Subalgebra.isRepHom_assoc_tensorRep`,
  `Subalgebra.isRepHom_lid_tensorRep`, `Subalgebra.isRepHom_rid_tensorRep`: the tensor product
  of intertwiners and the associativity and unit isomorphisms of the tensor product of modules
  are intertwiners.
-/

open TensorProduct Hopf

namespace Subalgebra

section Pair

variable {A H : Type*} [CommRing A] [Ring H] [Algebra A H] (S : Subalgebra A H)
variable (k : Type*) [CommRing k] [Algebra A k]

/-- The canonical map `S ⊗[A] S → (k ⊗[A] S) ⊗[k] (k ⊗[A] S)`, `x ⊗ y ↦ (1 ⊗ x) ⊗ (1 ⊗ y)`. -/
noncomputable def inclTensor : S ⊗[A] S →ₐ[A] (k ⊗[A] S) ⊗[k] (k ⊗[A] S) :=
  (Algebra.TensorProduct.mapOfCompatibleSMul k A A (k ⊗[A] S) (k ⊗[A] S)).comp
    (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight
      Algebra.TensorProduct.includeRight)

/-- On pure tensors `Subalgebra.inclTensor` is `x ⊗ y ↦ (1 ⊗ x) ⊗ (1 ⊗ y)`. -/
@[simp]
theorem inclTensor_tmul (x y : S) :
    S.inclTensor k (x ⊗ₜ[A] y) = ((1 : k) ⊗ₜ[A] x) ⊗ₜ[k] ((1 : k) ⊗ₜ[A] y) := rfl

/-- The canonical map `S ⊗[A] (S ⊗[A] S) → (k ⊗[A] S) ⊗[k] ((k ⊗[A] S) ⊗[k] (k ⊗[A] S))`. -/
noncomputable def inclTensor₃ :
    S ⊗[A] (S ⊗[A] S) →ₗ[A] (k ⊗[A] S) ⊗[k] ((k ⊗[A] S) ⊗[k] (k ⊗[A] S)) :=
  (TensorProduct.mapOfCompatibleSMul k A A (k ⊗[A] S) ((k ⊗[A] S) ⊗[k] (k ⊗[A] S))).comp
    (TensorProduct.map
      (Algebra.TensorProduct.includeRight : S →ₐ[A] k ⊗[A] S).toLinearMap
      (S.inclTensor k).toLinearMap)

/-- On pure tensors `Subalgebra.inclTensor₃` is `x ⊗ t ↦ (1 ⊗ x) ⊗ inclTensor t`. -/
@[simp]
theorem inclTensor₃_tmul (x : S) (t : S ⊗[A] S) :
    S.inclTensor₃ k (x ⊗ₜ[A] t) = ((1 : k) ⊗ₜ[A] x) ⊗ₜ[k] S.inclTensor k t := rfl

variable {k}
variable {V W X V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

/-- A linear map intertwines two representations of `k ⊗[A] S` as soon as it commutes with the
action of the elements `1 ⊗ x`. -/
theorem isRepHom_of_one_tmul {ρ : k ⊗[A] S →ₐ[k] Module.End k V}
    {σ : k ⊗[A] S →ₐ[k] Module.End k W} {f : V →ₗ[k] W}
    (h : ∀ x : S, f ∘ₗ ρ ((1 : k) ⊗ₜ[A] x) = σ ((1 : k) ⊗ₜ[A] x) ∘ₗ f) : IsRepHom ρ σ f := by
  intro u
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul c x =>
    have e : c ⊗ₜ[A] x = c • ((1 : k) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, h x]
  | add u u' hu hu' => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hu, hu']

/-- The action of `S ⊗[A] S` on `V ⊗[k] W` made from two representations of `k ⊗[A] S`:
`x ⊗ y` acts as `ρ (1 ⊗ x) ⊗ σ (1 ⊗ y)`. -/
noncomputable def pairRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) : S ⊗[A] S →+* Module.End k (V ⊗[k] W) :=
  (extTensorRep ρ σ).toRingHom.comp (S.inclTensor k).toRingHom

/-- On pure tensors, `x ⊗ y` acts as `ρ (1 ⊗ x) ⊗ σ (1 ⊗ y)`. -/
@[simp]
theorem pairRep_tmul (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) (x y : S) :
    S.pairRep ρ σ (x ⊗ₜ[A] y) = TensorProduct.map (ρ (1 ⊗ₜ[A] x)) (σ (1 ⊗ₜ[A] y)) := rfl

/-- The action of `S ⊗[A] S` is linear over `A`, which acts on the endomorphisms through
`k`. -/
theorem pairRep_smul (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) (a : A) (y : S ⊗[A] S) :
    S.pairRep ρ σ (a • y) = algebraMap A k a • S.pairRep ρ σ y := by
  change extTensorRep ρ σ (S.inclTensor k (a • y)) = _
  rw [map_smul, ← algebraMap_smul k a, map_smul]
  rfl

/-- The tensor product of two intertwiners commutes with the action of `S ⊗[A] S`. -/
theorem map_comp_pairRep {ρ : k ⊗[A] S →ₐ[k] Module.End k V}
    {σ : k ⊗[A] S →ₐ[k] Module.End k W} {ρ' : k ⊗[A] S →ₐ[k] Module.End k V'}
    {σ' : k ⊗[A] S →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {g : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) (y : S ⊗[A] S) :
    TensorProduct.map f g ∘ₗ S.pairRep ρ σ y = S.pairRep ρ' σ' y ∘ₗ TensorProduct.map f g := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul x y =>
    rw [pairRep_tmul, pairRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp, hf, hg]
  | add y y' hy hy' => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hy']

/-- The action of `S ⊗[A] (S ⊗[A] S)` on `V ⊗[k] (W ⊗[k] X)` made from three representations of
`k ⊗[A] S`: `x ⊗ (y ⊗ z)` acts as `ρ (1 ⊗ x) ⊗ (σ (1 ⊗ y) ⊗ τ (1 ⊗ z))`. -/
noncomputable def tripleRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) (τ : k ⊗[A] S →ₐ[k] Module.End k X) :
    S ⊗[A] (S ⊗[A] S) →+ Module.End k (V ⊗[k] (W ⊗[k] X)) :=
  ((extTensorRep ρ (extTensorRep σ τ)).toLinearMap.toAddMonoidHom).comp
    (S.inclTensor₃ k).toAddMonoidHom

/-- On pure tensors, `x ⊗ t` acts as `ρ (1 ⊗ x) ⊗ pairRep σ τ t`. -/
@[simp]
theorem tripleRep_tmul (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) (τ : k ⊗[A] S →ₐ[k] Module.End k X) (x : S)
    (t : S ⊗[A] S) :
    S.tripleRep ρ σ τ (x ⊗ₜ[A] t) = TensorProduct.map (ρ (1 ⊗ₜ[A] x)) (S.pairRep σ τ t) := rfl

/-- The action of `(S ⊗[A] S) ⊗[A] S` on `(V ⊗[k] W) ⊗[k] X`, carried to `V ⊗[k] (W ⊗[k] X)` by
the associativity isomorphism, is the action of `S ⊗[A] (S ⊗[A] S)`. -/
theorem assoc_comp_map_pairRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) (τ : k ⊗[A] S →ₐ[k] Module.End k X) (u : S ⊗[A] S)
    (c : S) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        TensorProduct.map (S.pairRep ρ σ u) (τ (1 ⊗ₜ[A] c)) =
      S.tripleRep ρ σ τ (TensorProduct.assoc A S S S (u ⊗ₜ[A] c)) ∘ₗ
        (TensorProduct.assoc k V W X).toLinearMap := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, TensorProduct.map_zero_left, LinearMap.comp_zero, zero_tmul,
      LinearEquiv.map_zero, map_zero, LinearMap.zero_comp]
  | tmul a b =>
    ext v w x
    simp
  | add u u' hu hu' =>
    rw [map_add, TensorProduct.map_add_left, LinearMap.comp_add, hu, hu', add_tmul, map_add,
      map_add, LinearMap.add_comp]

end Pair

section Flat

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)
  [Module.Flat A S]
variable {k : Type*} [CommRing k] [Algebra A k]
variable {V W X V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

variable (A k) in
/-- The ring `A` acts on the endomorphisms of a `k`-module through `k`. -/
@[reducible] noncomputable def endAlgebraOfAlgebra (M : Type*) [AddCommGroup M] [Module k M] :
    Algebra A (Module.End k M) :=
  Algebra.compHom (Module.End k M) (algebraMap A k)

variable (A k) in
/-- The action of `A` on the endomorphisms of a `k`-module through `k` is compatible with that of
`k`. -/
theorem isScalarTower_endAlgebraOfAlgebra (M : Type*) [AddCommGroup M] [Module k M] :
    letI := endAlgebraOfAlgebra A k M
    IsScalarTower A k (Module.End k M) :=
  letI := endAlgebraOfAlgebra A k M
  ⟨fun a c f => by
    change (a • c) • f = algebraMap A k a • (c • f)
    rw [Algebra.smul_def a c, mul_smul]⟩

variable (Δ : H →ₐ[K] H ⊗[K] H) (hΔ : ∀ x : S, Δ x ∈ (S.tensorVal (K := K)).range)

/-- The restriction to a flat `A`-subalgebra `S` of an algebra map `Δ : H → H ⊗[K] H` that maps
`S` into the image of `S ⊗[A] S`: the element of `S ⊗[A] S` with image `Δ x`. -/
noncomputable def comulRestrict : S →ₐ[A] S ⊗[A] S :=
  ((AlgEquiv.ofInjective (S.tensorVal (K := K)) S.tensorVal_injective).symm : _ →ₐ[A] _).comp
    (((Δ.restrictScalars A).comp S.val).codRestrict (S.tensorVal (K := K)).range hΔ)

/-- The image of `Subalgebra.comulRestrict S Δ hΔ x` in `H ⊗[K] H` is `Δ x`. -/
theorem tensorVal_comulRestrict (x : S) :
    S.tensorVal (K := K) (S.comulRestrict Δ hΔ x) = Δ x := by
  have := (AlgEquiv.ofInjective (S.tensorVal (K := K)) S.tensorVal_injective).apply_symm_apply
    ((((Δ.restrictScalars A).comp S.val).codRestrict (S.tensorVal (K := K)).range hΔ) x)
  exact congrArg Subtype.val this

/-- The restriction of `Δ` sends `x` to the element `y` of `S ⊗[A] S` as soon as the image of `y`
is `Δ x`. -/
theorem comulRestrict_eq {x : S} {y : S ⊗[A] S} (h : S.tensorVal (K := K) y = Δ x) :
    S.comulRestrict Δ hΔ x = y :=
  S.tensorVal_injective ((S.tensorVal_comulRestrict Δ hΔ x).trans h.symm)

/-- The tensor product of two representations `ρ`, `σ` of `k ⊗[A] S` on `k`-modules `V`, `W`:
the element `1 ⊗ x` acts as `∑ ρ (1 ⊗ x₁) ⊗ σ (1 ⊗ x₂)`, where `∑ x₁ ⊗ x₂` is the element of
`S ⊗[A] S` with image `Δ x` (`Subalgebra.tensorRep_one_tmul`). -/
noncomputable def tensorRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W) : k ⊗[A] S →ₐ[k] Module.End k (V ⊗[k] W) :=
  letI := endAlgebraOfAlgebra A k (V ⊗[k] W)
  haveI := isScalarTower_endAlgebraOfAlgebra A k (V ⊗[k] W)
  Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k (V ⊗[k] W)))
    { __ := (S.pairRep ρ σ).comp (S.comulRestrict Δ hΔ : S →+* S ⊗[A] S)
      commutes' := fun a => by
        change S.pairRep ρ σ (S.comulRestrict Δ hΔ (algebraMap A S a)) = _
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, pairRep_smul, map_one]
        rfl }
    (fun c x => Algebra.commutes c _)

/-- The element `1 ⊗ x` acts on the tensor product of two representations as `y` does, for the
element `y` of `S ⊗[A] S` with image `Δ x`. -/
theorem tensorRep_one_tmul (ρ : k ⊗[A] S →ₐ[k] Module.End k V)
    (σ : k ⊗[A] S →ₐ[k] Module.End k W)
    {x : S} {y : S ⊗[A] S} (h : S.tensorVal (K := K) y = Δ x) :
    S.tensorRep Δ hΔ ρ σ ((1 : k) ⊗ₜ[A] x) = S.pairRep ρ σ y := by
  let _ := endAlgebraOfAlgebra A k (V ⊗[k] W)
  have := isScalarTower_endAlgebraOfAlgebra A k (V ⊗[k] W)
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul]
  exact congrArg (S.pairRep ρ σ) (S.comulRestrict_eq Δ hΔ h)

/-- The tensor product of two intertwiners intertwines the tensor product representations. -/
theorem isRepHom_map_tensorRep {ρ : k ⊗[A] S →ₐ[k] Module.End k V}
    {σ : k ⊗[A] S →ₐ[k] Module.End k W} {ρ' : k ⊗[A] S →ₐ[k] Module.End k V'}
    {σ' : k ⊗[A] S →ₐ[k] Module.End k W'} {f : V →ₗ[k] V'} {g : W →ₗ[k] W'}
    (hf : IsRepHom ρ ρ' f) (hg : IsRepHom σ σ' g) :
    IsRepHom (S.tensorRep Δ hΔ ρ σ) (S.tensorRep Δ hΔ ρ' σ') (TensorProduct.map f g) := by
  refine S.isRepHom_of_one_tmul fun x => ?_
  rw [S.tensorRep_one_tmul Δ hΔ ρ σ (S.tensorVal_comulRestrict Δ hΔ x),
    S.tensorRep_one_tmul Δ hΔ ρ' σ' (S.tensorVal_comulRestrict Δ hΔ x)]
  exact S.map_comp_pairRep hf hg _

section Assoc

variable (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (σ : k ⊗[A] S →ₐ[k] Module.End k W)
  (τ : k ⊗[A] S →ₐ[k] Module.End k X)

/-- The action of `y` in `S ⊗[A] S` through `ρ` and the tensor product of `σ` and `τ` is that of
an element of `S ⊗[A] (S ⊗[A] S)` with image `(id ⊗ Δ) y`. -/
theorem exists_tripleRep_eq_pairRep_tensorRep (y : S ⊗[A] S) :
    ∃ w : S ⊗[A] (S ⊗[A] S),
      S.tensorVal₃ (K := K) w = Algebra.TensorProduct.map (.id K H) Δ (S.tensorVal (K := K) y) ∧
        S.pairRep ρ (S.tensorRep Δ hΔ σ τ) y = S.tripleRep ρ σ τ w := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero, map_zero], by rw [map_zero, map_zero]⟩
  | tmul a b =>
    refine ⟨a ⊗ₜ[A] S.comulRestrict Δ hΔ b, ?_, ?_⟩
    · rw [tensorVal₃_tmul, tensorVal_comulRestrict, tensorVal_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    · rw [pairRep_tmul, tripleRep_tmul,
        S.tensorRep_one_tmul Δ hΔ σ τ (S.tensorVal_comulRestrict Δ hΔ b)]
  | add y y' hy hy' =>
    obtain ⟨w, hw, hw'⟩ := hy
    obtain ⟨u, hu, hu'⟩ := hy'
    exact ⟨w + u, by rw [map_add, hw, hu, map_add, map_add], by rw [map_add, hw', hu', map_add]⟩

/-- The action of `y` in `S ⊗[A] S` through the tensor product of `ρ` and `σ` and through `τ`,
carried over by the associativity isomorphism, is that of an element of `S ⊗[A] (S ⊗[A] S)` with
image `(Δ ⊗ id) y`, reassociated. -/
theorem exists_tripleRep_eq_pairRep_tensorRep_left (y : S ⊗[A] S) :
    ∃ w : S ⊗[A] (S ⊗[A] S),
      S.tensorVal₃ (K := K) w = Algebra.TensorProduct.assoc K K K H H H
          (Algebra.TensorProduct.map Δ (.id K H) (S.tensorVal (K := K) y)) ∧
        (TensorProduct.assoc k V W X).toLinearMap ∘ₗ S.pairRep (S.tensorRep Δ hΔ ρ σ) τ y =
          S.tripleRep ρ σ τ w ∘ₗ (TensorProduct.assoc k V W X).toLinearMap := by
  induction y using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, by rw [map_zero, map_zero, map_zero, map_zero],
      by rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]⟩
  | tmul a b =>
    refine ⟨TensorProduct.assoc A S S S (S.comulRestrict Δ hΔ a ⊗ₜ[A] b), ?_, ?_⟩
    · rw [tensorVal₃_assoc_tmul, tensorVal_comulRestrict, tensorVal_tmul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      rfl
    · rw [pairRep_tmul, S.tensorRep_one_tmul Δ hΔ ρ σ (S.tensorVal_comulRestrict Δ hΔ a)]
      exact S.assoc_comp_map_pairRep ρ σ τ _ b
  | add y y' hy hy' =>
    obtain ⟨w, hw, hw'⟩ := hy
    obtain ⟨u, hu, hu'⟩ := hy'
    exact ⟨w + u, by rw [map_add, hw, hu, map_add, map_add, map_add],
      by rw [map_add, LinearMap.comp_add, hw', hu', map_add, LinearMap.add_comp]⟩

/-- The tensor product of representations is associative when `Δ` is coassociative: the
associativity isomorphism of the tensor product of modules intertwines `(ρ ⊗ σ) ⊗ τ` and
`ρ ⊗ (σ ⊗ τ)`. -/
theorem isRepHom_assoc_tensorRep
    (hco : (Algebra.TensorProduct.assoc K K K H H H).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (.id K H)).comp Δ) =
      (Algebra.TensorProduct.map (.id K H) Δ).comp Δ) :
    IsRepHom (S.tensorRep Δ hΔ (S.tensorRep Δ hΔ ρ σ) τ)
      (S.tensorRep Δ hΔ ρ (S.tensorRep Δ hΔ σ τ))
      (TensorProduct.assoc k V W X).toLinearMap := by
  refine S.isRepHom_of_one_tmul fun x => ?_
  rw [S.tensorRep_one_tmul Δ hΔ _ τ (S.tensorVal_comulRestrict Δ hΔ x),
    S.tensorRep_one_tmul Δ hΔ ρ _ (S.tensorVal_comulRestrict Δ hΔ x)]
  obtain ⟨w, hw, hw'⟩ :=
    S.exists_tripleRep_eq_pairRep_tensorRep_left Δ hΔ ρ σ τ (S.comulRestrict Δ hΔ x)
  obtain ⟨u, hu, hu'⟩ :=
    S.exists_tripleRep_eq_pairRep_tensorRep Δ hΔ ρ σ τ (S.comulRestrict Δ hΔ x)
  rw [hw', hu']
  congr 2
  refine S.tensorVal₃_injective (K := K) ?_
  rw [hw, hu, tensorVal_comulRestrict]
  exact AlgHom.congr_fun hco (x : H)

end Assoc

end Flat

section Unit

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [Algebra K H] [Algebra A H] [IsScalarTower A K H] (S : Subalgebra A H)
variable {k : Type*} [CommRing k] [Algebra A k]
variable {V : Type*} [AddCommGroup V] [Module k V]
variable (Δ : H →ₐ[K] H ⊗[K] H) (hΔ : ∀ x : S, Δ x ∈ (S.tensorVal (K := K)).range)
variable (ε : H →ₐ[K] K) (hε : ∀ x : S, ε x ∈ (algebraMap A K).range)

/-- The restriction to `S` of an algebra map `ε : H → K` whose values on `S` lie in `A`. -/
noncomputable def counitRestrict : S →ₐ[A] A :=
  ((AlgEquiv.ofInjective (Algebra.ofId A K) (IsFractionRing.injective A K)).symm : _ →ₐ[A] _).comp
    (((ε.restrictScalars A).comp S.val).codRestrict (Algebra.ofId A K).range
      (fun x => by obtain ⟨a, ha⟩ := hε x; exact ⟨a, ha⟩))

/-- The restriction of `ε` to `S` is compatible with `ε`. -/
theorem algebraMap_counitRestrict (x : S) :
    algebraMap A K (S.counitRestrict ε hε x) = ε x := by
  have := (AlgEquiv.ofInjective (Algebra.ofId A K) (IsFractionRing.injective A K)).apply_symm_apply
    ((((ε.restrictScalars A).comp S.val).codRestrict (Algebra.ofId A K).range
      (fun x => by obtain ⟨a, ha⟩ := hε x; exact ⟨a, ha⟩)) x)
  exact congrArg Subtype.val this

variable (k) in
/-- The representation of `k ⊗[A] S` on `k` through an algebra map `ε : H → K` whose values on
`S` lie in `A`: the element `1 ⊗ x` multiplies by the image in `k` of `ε x`. -/
noncomputable def counitRep : k ⊗[A] S →ₐ[k] Module.End k k :=
  (Algebra.ofId k (Module.End k k)).comp
    (Algebra.TensorProduct.lift (AlgHom.id k k) ((Algebra.ofId A k).comp (S.counitRestrict ε hε))
      (fun _ _ => Commute.all _ _))

/-- The element `1 ⊗ x` acts on `k` as multiplication by the image in `k` of `ε x`. -/
theorem counitRep_one_tmul (x : S) :
    S.counitRep k ε hε ((1 : k) ⊗ₜ[A] x) =
      algebraMap A k (S.counitRestrict ε hε x) • (1 : Module.End k k) := by
  refine (congrArg (algebraMap k (Module.End k k))
    (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) (1 : k) x)).trans ?_
  rw [map_one, one_mul, Algebra.algebraMap_eq_smul_one]
  rfl

/-- Compatibility of `ε ⊗ id` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_lid_rTensor_counitRestrict (u : S ⊗[A] S) :
    ((TensorProduct.lid A S ((S.counitRestrict ε hε).toLinearMap.rTensor S u) : S) : H) =
      Algebra.TensorProduct.lid K H
        (Algebra.TensorProduct.map ε (.id K H) (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
      tensorVal_tmul, Subalgebra.coe_smul, ← algebraMap_counitRestrict (K := K) S ε hε,
      algebraMap_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.lid_tmul]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

/-- Compatibility of `id ⊗ ε` on `S ⊗[A] S` and on `H ⊗[K] H`. -/
theorem coe_rid_lTensor_counitRestrict (u : S ⊗[A] S) :
    ((TensorProduct.rid A S ((S.counitRestrict ε hε).toLinearMap.lTensor S u) : S) : H) =
      Algebra.TensorProduct.rid K K H
        (Algebra.TensorProduct.map (.id K H) ε (S.tensorVal (K := K) u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
      tensorVal_tmul, Subalgebra.coe_smul, ← algebraMap_counitRestrict (K := K) S ε hε,
      algebraMap_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.rid_tmul]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

/-- The action of `u` in `S ⊗[A] S` through the counit and `ρ`, carried to `V` by the left unit
isomorphism, is the action of `(ε ⊗ id) u`. -/
theorem lid_comp_pairRep_counitRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (u : S ⊗[A] S) :
    (TensorProduct.lid k V).toLinearMap ∘ₗ S.pairRep (S.counitRep k ε hε) ρ u =
      ρ ((1 : k) ⊗ₜ[A]
          TensorProduct.lid A S ((S.counitRestrict ε hε).toLinearMap.rTensor S u)) ∘ₗ
        (TensorProduct.lid k V).toLinearMap := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, tmul_zero, map_zero, LinearMap.comp_zero,
      LinearMap.zero_comp]
  | tmul a b =>
    refine TensorProduct.ext' fun c v => ?_
    simp only [pairRep_tmul, counitRep_one_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.smul_apply, Module.End.one_apply,
      TensorProduct.lid_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_smul,
      TensorProduct.tmul_smul, algebraMap_smul]
    have e : S.counitRestrict ε hε a • ((1 : k) ⊗ₜ[A] b) =
        algebraMap A k (S.counitRestrict ε hε a) • ((1 : k) ⊗ₜ[A] b) :=
      (algebraMap_smul k _ _).symm
    rw [e, map_smul, LinearMap.smul_apply, smul_smul, Algebra.smul_def, mul_comm]
  | add u u' hu hu' =>
    rw [map_add, LinearMap.comp_add, hu, hu', map_add, map_add, tmul_add, map_add,
      LinearMap.add_comp]

/-- The action of `u` in `S ⊗[A] S` through `ρ` and the counit, carried to `V` by the right unit
isomorphism, is the action of `(id ⊗ ε) u`. -/
theorem rid_comp_pairRep_counitRep (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (u : S ⊗[A] S) :
    (TensorProduct.rid k V).toLinearMap ∘ₗ S.pairRep ρ (S.counitRep k ε hε) u =
      ρ ((1 : k) ⊗ₜ[A]
          TensorProduct.rid A S ((S.counitRestrict ε hε).toLinearMap.lTensor S u)) ∘ₗ
        (TensorProduct.rid k V).toLinearMap := by
  induction u using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero, tmul_zero, map_zero, LinearMap.comp_zero,
      LinearMap.zero_comp]
  | tmul a b =>
    refine TensorProduct.ext' fun v c => ?_
    simp only [pairRep_tmul, counitRep_one_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, TensorProduct.map_tmul, LinearMap.smul_apply, Module.End.one_apply,
      TensorProduct.rid_tmul, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_smul,
      TensorProduct.tmul_smul, algebraMap_smul]
    have e : S.counitRestrict ε hε b • ((1 : k) ⊗ₜ[A] a) =
        algebraMap A k (S.counitRestrict ε hε b) • ((1 : k) ⊗ₜ[A] a) :=
      (algebraMap_smul k _ _).symm
    rw [e, map_smul, LinearMap.smul_apply, smul_smul, Algebra.smul_def, mul_comm]
  | add u u' hu hu' =>
    rw [map_add, LinearMap.comp_add, hu, hu', map_add, map_add, tmul_add, map_add,
      LinearMap.add_comp]

variable [Module.Flat A S]

/-- The representation through the counit is a left unit for the tensor product of
representations: the left unit isomorphism of the tensor product of modules intertwines `ε ⊗ ρ`
and `ρ`. -/
theorem isRepHom_lid_tensorRep
    (hcounit : (Algebra.TensorProduct.map ε (.id K H)).comp Δ =
      (Algebra.TensorProduct.lid K H).symm)
    (ρ : k ⊗[A] S →ₐ[k] Module.End k V) :
    IsRepHom (S.tensorRep Δ hΔ (S.counitRep k ε hε) ρ) ρ
      (TensorProduct.lid k V).toLinearMap := by
  refine S.isRepHom_of_one_tmul fun x => ?_
  rw [S.tensorRep_one_tmul Δ hΔ _ ρ (S.tensorVal_comulRestrict Δ hΔ x),
    lid_comp_pairRep_counitRep]
  congr 3
  apply Subtype.val_injective
  rw [coe_lid_rTensor_counitRestrict, tensorVal_comulRestrict]
  have h := AlgHom.congr_fun hcounit (x : H)
  rw [AlgHom.comp_apply] at h
  rw [h]
  exact (Algebra.TensorProduct.lid K H).apply_symm_apply _

/-- The representation through the counit is a right unit for the tensor product of
representations: the right unit isomorphism of the tensor product of modules intertwines `ρ ⊗ ε`
and `ρ`. -/
theorem isRepHom_rid_tensorRep
    (hcounit : (Algebra.TensorProduct.map (.id K H) ε).comp Δ =
      (Algebra.TensorProduct.rid K K H).symm)
    (ρ : k ⊗[A] S →ₐ[k] Module.End k V) :
    IsRepHom (S.tensorRep Δ hΔ ρ (S.counitRep k ε hε)) ρ
      (TensorProduct.rid k V).toLinearMap := by
  refine S.isRepHom_of_one_tmul fun x => ?_
  rw [S.tensorRep_one_tmul Δ hΔ ρ _ (S.tensorVal_comulRestrict Δ hΔ x),
    rid_comp_pairRep_counitRep]
  congr 3
  apply Subtype.val_injective
  rw [coe_rid_lTensor_counitRestrict, tensorVal_comulRestrict]
  have h := AlgHom.congr_fun hcounit (x : H)
  rw [AlgHom.comp_apply] at h
  rw [h]
  exact (Algebra.TensorProduct.rid K K H).apply_symm_apply _

end Unit

section Hopf

variable {A K H : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Ring H] [HopfAlgebra K H] [Algebra A H] [IsScalarTower A K H]
  (S : Subalgebra A H) [Module.Flat A S]
  (hΔ : ∀ x : S, Coalgebra.comul (R := K) (x : H) ∈ (S.tensorVal (K := K)).range)
  (hε : ∀ x : S, Coalgebra.counit (R := K) (x : H) ∈ (algebraMap A K).range)
  (hS : ∀ x : S, HopfAlgebra.antipode K (x : H) ∈ S)
variable {k : Type*} [CommRing k] [Algebra A k]
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- For a flat subalgebra `S` of a Hopf algebra `H` that inherits the Hopf algebra structure
(`Subalgebra.hopfAlgebraOfFractionRing`), the tensor product of two representations of the base
change `k ⊗[A] S` is their tensor product as representations of the bialgebra `k ⊗[A] S`: an
element `a` acts as `(ρ ⊗ σ) (Δ a)`. -/
theorem tensorRep_eq_tensorRep_hopfAlgebraOfFractionRing
    (ρ : k ⊗[A] S →ₐ[k] Module.End k V) (σ : k ⊗[A] S →ₐ[k] Module.End k W) :
    letI := S.hopfAlgebraOfFractionRing hΔ hε hS
    S.tensorRep (Bialgebra.comulAlgHom K H) hΔ ρ σ = Hopf.tensorRep ρ σ := by
  let _ := S.hopfAlgebraOfFractionRing hΔ hε hS
  have key : ∀ x : S, Coalgebra.comul (R := k) ((1 : k) ⊗ₜ[A] x : k ⊗[A] S) =
      S.inclTensor k (S.comulOfFractionRing hΔ x) := by
    intro x
    rw [TensorProduct.comul_tmul]
    change _ = S.inclTensor k (Coalgebra.comul (R := A) x)
    generalize Coalgebra.comul (R := A) x = y
    induction y using TensorProduct.induction_on with
    | zero => rw [tmul_zero, LinearEquiv.map_zero, map_zero]
    | tmul a b => rfl
    | add y y' hy hy' => rw [tmul_add, LinearEquiv.map_add, hy, hy', map_add]
  refine AlgHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul c x =>
    have e : c ⊗ₜ[A] x = c • ((1 : k) ⊗ₜ[A] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, S.tensorRep_one_tmul (Bialgebra.comulAlgHom K H) hΔ ρ σ
      (S.tensorVal_comulOfFractionRing hΔ x), tensorRep_eq_extTensorRep, key]
    rfl
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']

end Hopf

end Subalgebra

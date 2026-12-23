/-
Completed tensor products and completed tensor powers of injective maps are injective.
-/
import Canon.Lemmas.Hadic.PowerBasis

/-!
# Completed tensor products of injective maps

Let `W₁ → V₁` and `W₂ → V₂` be injective linear maps between `k⟦X⟧`-algebras that are
topologically free as modules.  Then the induced map `W₁ ⊗̂ W₂ → V₁ ⊗̂ V₂` of completed tensor
products is injective, and so is the map `W^{⊗̂ n} → V^{⊗̂ n}` of completed tensor powers
induced by an injective linear map `W → V`.  This is the completed half of Proposition 2.3
of Habiro and Lê, for linear maps and for any number of factors; in the source `Wⱼ` is a
submodule of `Vⱼ`.

The proof follows the source.  An element of a completed tensor product is determined by its
coordinates in the topological basis of tensors of basis elements.  A coordinate is a product
form, and a product form can be evaluated one slot at a time, through a slice with values in
one factor, where the injectivity of the map on that factor applies.

## Main results

* `Hadic.completionLinearMap_map_injective`: the map `A ⊗̂ B → A' ⊗̂ B'` induced by `f ⊗ g`
  is injective for injective linear maps `f` and `g`.
* `Hadic.completionLinearMap_piTensorMap_injective`: the map `A^{⊗̂ n} → A'^{⊗̂ n}` induced by
  `f^{⊗ n}` is injective for an injective linear map `f`.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k : Type*} [CommRing k]

section Power

variable {A A' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A'] {n : ℕ}

/-- The slice of the completed tensor power `A^{⊗̂ n}` in the slot `j`, for linear forms
`g₁, …, gₙ` on an algebra `A` that is separated and complete: the extension to the completion
of the linear map that sends `x₁ ⊗ ⋯ ⊗ xₙ` to `(∏_{i ≠ j} gᵢ xᵢ) • xⱼ`. -/
noncomputable def completedPowerSlice [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (j : Fin n)
    (g : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) : completion k (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] A :=
  completionLinearLift k (powerSlice j g)

/-- A linear form `l` applied to the slice in the slot `j` is the form on the completed tensor
power in which `l` takes the place of the form of the slot `j`. -/
theorem apply_completedPowerSlice [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (j : Fin n)
    (g : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧) (l : A →ₗ[k⟦X⟧] k⟦X⟧)
    (x : completion k (⨂[k⟦X⟧] _ : Fin n, A)) :
    l (completedPowerSlice j g x) =
      completionLinearLift k (powerForm (Function.update g j l)) x := by
  have h : l ∘ₗ completedPowerSlice j g =
      completionLinearLift k (powerForm (Function.update g j l)) :=
    completion_linearMap_ext k fun s => by
      rw [LinearMap.comp_apply, completedPowerSlice, completionLinearLift_toCompletion,
        apply_powerSlice, completionLinearLift_toCompletion]
  exact LinearMap.congr_fun h x

/-- The form `g₁ ⊗̂ ⋯ ⊗̂ gₙ` of the image of an element under the map of completed tensor
powers induced by `f` is the form `(g₁ ∘ f) ⊗̂ ⋯ ⊗̂ (gₙ ∘ f)` of the element. -/
theorem completionLinearLift_powerForm_completionLinearMap (g : Fin n → A' →ₗ[k⟦X⟧] k⟦X⟧)
    (f : A →ₗ[k⟦X⟧] A') (x : completion k (⨂[k⟦X⟧] _ : Fin n, A)) :
    completionLinearLift k (powerForm g)
        (completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f) x) =
      completionLinearLift k (powerForm fun i => g i ∘ₗ f) x := by
  have h : completionLinearLift k (powerForm g) ∘ₗ
      completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f) =
        completionLinearLift k (powerForm fun i => g i ∘ₗ f) :=
    completion_linearMap_ext k fun s => by
      rw [LinearMap.comp_apply, completionLinearMap_toCompletion,
        completionLinearLift_toCompletion, completionLinearLift_toCompletion, powerForm_map]
  exact LinearMap.congr_fun h x

variable (k)

/-- The map of completed tensor powers induced by an injective linear map between algebras
with topological bases is injective. -/
theorem completionLinearMap_piTensorMap_injective_of_isTopologicalBasis {ι ι' : Type*}
    {e : ι → A} {e' : ι' → A'} (he : IsTopologicalBasis k e) (he' : IsTopologicalBasis k e')
    (f : A →ₗ[k⟦X⟧] A') (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f)) := by
  have := he.isAdicComplete
  refine (injective_iff_map_eq_zero
    (completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f))).2 fun x hx => ?_
  refine he.eq_zero_of_powerCoord_eq_zero fun p => ?_
  have hΨ : ∀ m : A, (∀ ψ ∈ Set.range fun q : ι' => ((LinearMap.proj q).comp he'.coord).comp f,
      ψ m = 0) → ∀ φ ∈ Set.range fun p : ι => (LinearMap.proj p).comp he.coord, φ m = 0 := by
    intro m hm φ hφ
    have hfm : f m = 0 := he'.coord_injective (funext fun q => by
      rw [map_zero]
      exact hm _ (Set.mem_range_self q))
    obtain ⟨p, rfl⟩ := hφ
    rw [hf (hfm.trans (map_zero f).symm), map_zero]
  have hx' : ∀ g : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧,
      (∀ i, g i ∈ Set.range fun q : ι' => ((LinearMap.proj q).comp he'.coord).comp f) →
        completionLinearLift k (powerForm g) x = 0 := by
    intro g hg
    choose q hq using hg
    obtain rfl : (fun i => ((LinearMap.proj (q i)).comp he'.coord).comp f) = g := funext hq
    rw [← completionLinearLift_powerForm_completionLinearMap, hx, map_zero]
  exact forall_eq_zero_of_apply_slice (R := k⟦X⟧) (M := A) (n := n)
    (T := completion k (⨂[k⟦X⟧] _ : Fin n, A)) (fun g x => completionLinearLift k (powerForm g) x)
    (fun j g x => completedPowerSlice j g x) (fun j g l x => apply_completedPowerSlice j g l x)
    _ _ hΨ x hx' (fun i => (LinearMap.proj (p i)).comp he.coord)
    fun i => Set.mem_range_self (p i)

/-- **Completed tensor powers of injective maps.**  For `k⟦X⟧`-algebras `A` and `A'` that are
topologically free as modules, the map `A^{⊗̂ n} → A'^{⊗̂ n}` of completed tensor powers
induced by an injective linear map `A → A'` is injective. -/
theorem completionLinearMap_piTensorMap_injective (hA : IsTopologicallyFree k A)
    (hA' : IsTopologicallyFree k A') (f : A →ₗ[k⟦X⟧] A') (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (completionLinearMap k (PiTensorProduct.map fun _ : Fin n => f)) := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨s', hs'⟩ := hA'
  exact completionLinearMap_piTensorMap_injective_of_isTopologicalBasis k hs hs' f hf n

end Power

section Tensor

variable {A B A' B' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B] [Ring A']
  [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The slice of the completed tensor product `A ⊗̂ B` along a linear form `ψ` on `B`, for an
algebra `A` that is separated and complete: the extension to the completion of the linear map
that sends `a ⊗ b` to `ψ(b) • a`. -/
noncomputable def completedTensorSliceLeft [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) : completedTensor k A B →ₗ[k⟦X⟧] A :=
  completionLinearLift k (TensorProduct.lift ((LinearMap.lsmul k⟦X⟧ A).flip.compl₂ ψ))

/-- The slice of the completed tensor product `A ⊗̂ B` along a linear form `φ` on `A`, for an
algebra `B` that is separated and complete: the extension to the completion of the linear map
that sends `a ⊗ b` to `φ(a) • b`. -/
noncomputable def completedTensorSliceRight [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (φ : A →ₗ[k⟦X⟧] k⟦X⟧) : completedTensor k A B →ₗ[k⟦X⟧] B :=
  completionLinearLift k (TensorProduct.lift ((LinearMap.lsmul k⟦X⟧ B).comp φ))

/-- A linear form `φ` applied to the slice along `ψ` is the form `φ ⊗̂ ψ`. -/
theorem apply_completedTensorSliceLeft [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (x : completedTensor k A B) :
    φ (completedTensorSliceLeft ψ x) = completedTensorForm k φ ψ x := by
  have h : φ ∘ₗ completedTensorSliceLeft ψ = completedTensorForm k φ ψ :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completedTensorSliceLeft, completionLinearLift_lift_tmul,
        completedTensorForm_tmul]
      simp [mul_comm]
  exact LinearMap.congr_fun h x

/-- A linear form `ψ` applied to the slice along `φ` is the form `φ ⊗̂ ψ`. -/
theorem apply_completedTensorSliceRight [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
    (φ : A →ₗ[k⟦X⟧] k⟦X⟧) (ψ : B →ₗ[k⟦X⟧] k⟦X⟧) (x : completedTensor k A B) :
    ψ (completedTensorSliceRight φ x) = completedTensorForm k φ ψ x := by
  have h : ψ ∘ₗ completedTensorSliceRight φ = completedTensorForm k φ ψ :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completedTensorSliceRight, completionLinearLift_lift_tmul,
        completedTensorForm_tmul]
      simp
  exact LinearMap.congr_fun h x

/-- The form `φ' ⊗̂ ψ'` of the image of an element under the map of completed tensor products
induced by `f ⊗ g` is the form `(φ' ∘ f) ⊗̂ (ψ' ∘ g)` of the element. -/
theorem completedTensorForm_completionLinearMap_map (φ' : A' →ₗ[k⟦X⟧] k⟦X⟧)
    (ψ' : B' →ₗ[k⟦X⟧] k⟦X⟧) (f : A →ₗ[k⟦X⟧] A') (g : B →ₗ[k⟦X⟧] B')
    (x : completedTensor k A B) :
    completedTensorForm k φ' ψ' (completionLinearMap k (TensorProduct.map f g) x) =
      completedTensorForm k (φ' ∘ₗ f) (ψ' ∘ₗ g) x := by
  have h : completedTensorForm k φ' ψ' ∘ₗ completionLinearMap k (TensorProduct.map f g) =
      completedTensorForm k (φ' ∘ₗ f) (ψ' ∘ₗ g) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, completedTensorForm_tmul,
        completedTensorForm_tmul]
      rfl
  exact LinearMap.congr_fun h x

variable (k)

/-- The map of completed tensor products induced by `f₁ ⊗ f₂`, for injective linear maps `f₁`
and `f₂` between algebras with topological bases, is injective. -/
theorem completionLinearMap_map_injective_of_isTopologicalBasis {ι κ ι' κ' : Type*}
    {e : ι → A} {d : κ → B} {e' : ι' → A'} {d' : κ' → B'} (he : IsTopologicalBasis k e)
    (he' : IsTopologicalBasis k e') (hd : IsTopologicalBasis k d)
    (hd' : IsTopologicalBasis k d') (f₁ : A →ₗ[k⟦X⟧] A') (f₂ : B →ₗ[k⟦X⟧] B')
    (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂) :
    Function.Injective (completionLinearMap k (TensorProduct.map f₁ f₂)) := by
  have := he.isAdicComplete
  have := hd.isAdicComplete
  refine (injective_iff_map_eq_zero (completionLinearMap k (TensorProduct.map f₁ f₂))).2
    fun x hx => ?_
  have hx1 : ∀ (q : ι') (q' : κ'), completedTensorForm k
      (((LinearMap.proj q).comp he'.coord) ∘ₗ f₁) (((LinearMap.proj q').comp hd'.coord) ∘ₗ f₂)
      x = 0 := fun q q' => by
    rw [← completedTensorForm_completionLinearMap_map, hx, map_zero]
  have hx2 : ∀ (i : ι) (q' : κ'), completedTensorForm k ((LinearMap.proj i).comp he.coord)
      (((LinearMap.proj q').comp hd'.coord) ∘ₗ f₂) x = 0 := fun i q' => by
    have hm : completedTensorSliceLeft (((LinearMap.proj q').comp hd'.coord) ∘ₗ f₂) x = 0 := by
      refine h₁ ((he'.coord_injective (funext fun q => ?_)).trans (map_zero f₁).symm)
      rw [map_zero]
      exact (apply_completedTensorSliceLeft (((LinearMap.proj q).comp he'.coord) ∘ₗ f₁) _ x).trans
        (hx1 q q')
    rw [← apply_completedTensorSliceLeft, hm, map_zero]
  refine IsTopologicalBasis.eq_zero_of_tensorCoord_eq_zero he hd fun p => ?_
  have hm : completedTensorSliceRight ((LinearMap.proj p.1).comp he.coord) x = 0 := by
    refine h₂ ((hd'.coord_injective (funext fun q' => ?_)).trans (map_zero f₂).symm)
    rw [map_zero]
    exact (apply_completedTensorSliceRight _ (((LinearMap.proj q').comp hd'.coord) ∘ₗ f₂) x).trans
      (hx2 p.1 q')
  rw [IsTopologicalBasis.tensorCoord, ← apply_completedTensorSliceRight, hm, map_zero]

/-- **Completed tensor products of injective linear maps** (Proposition 2.3 of Habiro and Lê,
completed half).  Let `W₁`, `V₁`, `W₂`, `V₂` be `k⟦X⟧`-algebras that are topologically free as
modules.  For injective linear maps `f₁ : W₁ → V₁` and `f₂ : W₂ → V₂`, such as the inclusions
of subalgebras, the induced map `W₁ ⊗̂ W₂ → V₁ ⊗̂ V₂` is injective. -/
theorem completionLinearMap_map_injective {W₁ V₁ W₂ V₂ : Type*} [Ring W₁] [Algebra k⟦X⟧ W₁]
    [Ring V₁] [Algebra k⟦X⟧ V₁] [Ring W₂] [Algebra k⟦X⟧ W₂] [Ring V₂] [Algebra k⟦X⟧ V₂]
    (hW₁ : IsTopologicallyFree k W₁) (hV₁ : IsTopologicallyFree k V₁)
    (hW₂ : IsTopologicallyFree k W₂) (hV₂ : IsTopologicallyFree k V₂)
    (f₁ : W₁ →ₗ[k⟦X⟧] V₁) (f₂ : W₂ →ₗ[k⟦X⟧] V₂) (h₁ : Function.Injective f₁)
    (h₂ : Function.Injective f₂) :
    Function.Injective (completionLinearMap k (TensorProduct.map f₁ f₂)) := by
  obtain ⟨s, hs⟩ := hW₁
  obtain ⟨s', hs'⟩ := hV₁
  obtain ⟨t, ht⟩ := hW₂
  obtain ⟨t', ht'⟩ := hV₂
  exact completionLinearMap_map_injective_of_isTopologicalBasis k hs hs' ht ht' f₁ f₂ h₁ h₂

end Tensor

end Hadic

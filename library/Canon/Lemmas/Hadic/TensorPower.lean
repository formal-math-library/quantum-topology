/-
Completed tensor powers of orders one and two over a power series ring.
-/
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Mathlib.RingTheory.PiTensorProduct

/-!
# Completed tensor powers of small order

For an algebra `A` over the power series ring `k⟦X⟧`, the tensor power of `A` indexed by `Fin 1`
is the algebra `A` (`Hadic.piTensorOneEquiv`) and the tensor power indexed by `Fin 2` is the
tensor square `A ⊗ A` (`Hadic.piTensorTwoEquiv`), as algebras.  An isomorphism of algebras
induces an isomorphism of the `h`-adic completions (`Hadic.completionAlgEquiv`), so that the
completion of the tensor power of order `1` is the completion of `A`
(`Hadic.completionPiTensorOneEquiv`) and the completion of the tensor power of order `2` is the
completed tensor product `A ⊗̂ A` (`Hadic.completionPiTensorTwoEquiv`).
-/

open PowerSeries TensorProduct

namespace Hadic

variable (k : Type*) [CommRing k]

section Completion

variable {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T]

/-- The isomorphism of completions induced by an isomorphism of algebras. -/
noncomputable def completionAlgEquiv (e : S ≃ₐ[k⟦X⟧] T) :
    completion k S ≃ₐ[k⟦X⟧] completion k T :=
  AlgEquiv.ofAlgHom (completionMap k (e : S →ₐ[k⟦X⟧] T))
    (completionMap k (e.symm : T →ₐ[k⟦X⟧] S))
    (by rw [← completionMap_comp, AlgEquiv.comp_symm, completionMap_id])
    (by rw [← completionMap_comp, AlgEquiv.symm_comp, completionMap_id])

theorem completionAlgEquiv_toCompletion (e : S ≃ₐ[k⟦X⟧] T) (s : S) :
    completionAlgEquiv k e (toCompletion k S s) = toCompletion k T (e s) :=
  completionMap_toCompletion k (e : S →ₐ[k⟦X⟧] T) s

end Completion

section Power

variable (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The multilinear map `(x₀, x₁) ↦ x₀ ⊗ x₁`. -/
noncomputable def tmulMultilinear :
    MultilinearMap k⟦X⟧ (fun _ : Fin 2 => A) (A ⊗[k⟦X⟧] A) where
  toFun x := x 0 ⊗ₜ[k⟦X⟧] x 1
  map_update_add' := by
    intro _ m i x y
    fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
  map_update_smul' := by
    intro _ m i c x
    fin_cases i <;> simp [TensorProduct.smul_tmul']

theorem singleAlgHom_zero_commute_one (a b : A) :
    Commute (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 2 => A) 0 a)
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 2 => A) 1 b) :=
  Commute.tprod ((show ∀ ⦃i j : Fin 2⦄, i ≠ j → ∀ x y : A,
      Commute (Pi.mulSingle (M := fun _ : Fin 2 => A) i x)
        (Pi.mulSingle (M := fun _ : Fin 2 => A) j y) from Pi.mulSingle_commute) (by decide) a b)

/-- The tensor power of order two is the tensor square: the isomorphism of algebras sending
`x₀ ⊗ x₁`, as a pure tensor indexed by `Fin 2`, to `x₀ ⊗ x₁`. -/
noncomputable def piTensorTwoEquiv : (⨂[k⟦X⟧] _ : Fin 2, A) ≃ₐ[k⟦X⟧] A ⊗[k⟦X⟧] A :=
  AlgEquiv.ofAlgHom
    (PiTensorProduct.liftAlgHom (tmulMultilinear k A) Algebra.TensorProduct.one_def.symm
      fun x y => by simp [tmulMultilinear])
    (Algebra.TensorProduct.lift
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 2 => A) 0)
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 2 => A) 1)
      (singleAlgHom_zero_commute_one k A))
    (by
      refine Algebra.TensorProduct.ext' fun a b => ?_
      rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul]
      simp [tmulMultilinear])
    (by
      refine PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => ?_
      fin_cases i
      · simp [tmulMultilinear, Algebra.TensorProduct.lift_tmul]
      · simp [tmulMultilinear, Algebra.TensorProduct.lift_tmul])

theorem piTensorTwoEquiv_tprod (x : Fin 2 → A) :
    piTensorTwoEquiv k A (PiTensorProduct.tprod k⟦X⟧ x) = x 0 ⊗ₜ[k⟦X⟧] x 1 := by
  simp [piTensorTwoEquiv, tmulMultilinear]

/-- The tensor power of order one is the algebra itself: the isomorphism of algebras sending
the pure tensor `x`, indexed by `Fin 1`, to `x`. -/
noncomputable def piTensorOneEquiv : (⨂[k⟦X⟧] _ : Fin 1, A) ≃ₐ[k⟦X⟧] A :=
  AlgEquiv.ofLinearEquiv
    (PiTensorProduct.subsingletonEquiv (R := k⟦X⟧) (s := fun _ : Fin 1 => A) 0)
    (by rw [PiTensorProduct.one_def, PiTensorProduct.subsingletonEquiv_apply_tprod]; rfl)
    (by
      intro x y
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod r' y =>
          rw [PiTensorProduct.smul_tprod_mul_smul_tprod, map_smul, map_smul, map_smul,
            PiTensorProduct.subsingletonEquiv_apply_tprod,
            PiTensorProduct.subsingletonEquiv_apply_tprod,
            PiTensorProduct.subsingletonEquiv_apply_tprod, smul_mul_smul_comm]
          rfl
        | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
      | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx'])

theorem piTensorOneEquiv_tprod (x : Fin 1 → A) :
    piTensorOneEquiv k A (PiTensorProduct.tprod k⟦X⟧ x) = x 0 :=
  PiTensorProduct.subsingletonEquiv_apply_tprod (R := k⟦X⟧) (s := fun _ : Fin 1 => A) 0 x

/-- The completion of the tensor power of order two is the completed tensor product `A ⊗̂ A`,
as algebras. -/
noncomputable def completionPiTensorTwoEquiv :
    completion k (⨂[k⟦X⟧] _ : Fin 2, A) ≃ₐ[k⟦X⟧] completedTensor k A A :=
  completionAlgEquiv k (piTensorTwoEquiv k A)

theorem completionPiTensorTwoEquiv_tprod (x : Fin 2 → A) :
    completionPiTensorTwoEquiv k A (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      tmul k (x 0) (x 1) := by
  rw [completionPiTensorTwoEquiv, completionAlgEquiv_toCompletion, piTensorTwoEquiv_tprod]
  rfl

/-- The completion of the tensor power of order one is the completion of `A`, as algebras. -/
noncomputable def completionPiTensorOneEquiv :
    completion k (⨂[k⟦X⟧] _ : Fin 1, A) ≃ₐ[k⟦X⟧] completion k A :=
  completionAlgEquiv k (piTensorOneEquiv k A)

theorem completionPiTensorOneEquiv_tprod (x : Fin 1 → A) :
    completionPiTensorOneEquiv k A (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      toCompletion k A (x 0) := by
  rw [completionPiTensorOneEquiv, completionAlgEquiv_toCompletion, piTensorOneEquiv_tprod]

end Power

end Hadic

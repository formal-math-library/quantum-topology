import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.Hopf.DoubleCenter.Free

/-!
# Representations of the Drinfeld double induced from the Hopf algebra

Let `H` be a finite-dimensional Hopf algebra and `X` a finite-dimensional representation of it.
Induction along the inclusion `h ↦ 1 ⊗ h` of `H` in its Drinfeld double makes of `X` the
representation `D(H) ⊗_H X`, which `Hopf.FDRep.induce` defines as a quotient of `D(H) ⊗ X`. As
`D(H) = H* ⊗ H`, its space is `H* ⊗ X`, and there the action is `Hopf.DoubleCenter.inducedLin`.

## Main results

* `Published.Links.InducedAction.inducedEquiv`: the isomorphism `H* ⊗ X ≅ D(H) ⊗_H X`.
* `Published.Links.InducedAction.inducedEquiv_inducedLin`: it carries the one action to the other.
* `Published.Links.InducedAction.inducedEquiv_map`: it is natural in `X`.
-/

open TensorProduct CategoryTheory Hopf Hopf.DrinfeldDouble Hopf.DoubleCenter

noncomputable section

namespace Published.Links.InducedAction

universe u

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The inclusion `h ↦ 1 ⊗ h` of the Hopf algebra `H` in `D(H)`, as a morphism of algebras. -/
abbrev inclusion : H →ₐ[k] DrinfeldDouble k H :=
  (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)

/-- The isomorphism `H* ⊗ X ≅ D(H) ⊗_H X` of vector spaces, `f ⊗ x ↦ (f ⊗ 1) ⊗ x`. Its inverse is
`(f ⊗ h) ⊗ x ↦ f ⊗ h x`. -/
def inducedEquiv (X : FDRep k H) :
    Dual k H ⊗[k] X.V ≃ₗ[k] ((FDRep.induce (inclusion k H)).obj X).V :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (FDRep.inducedMk (inclusion k H) X ∘ₗ inl k H))
    (Submodule.liftQ _ (TensorProduct.lift (inducedProj X.ρ)) (Submodule.span_le.2 (by
      rintro _ ⟨⟨w, h, x⟩, rfl⟩
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (inducedProj_mul_inr X.ρ w h x)))))
    (FDRep.inducedSpace_ext _ fun w x => by
      change TensorProduct.lift _ (inducedProj X.ρ w x) = FDRep.inducedMk (inclusion k H) X w x
      refine induction_inl_mul_inr k H (p := fun w => TensorProduct.lift
        (FDRep.inducedMk (inclusion k H) X ∘ₗ inl k H) (inducedProj X.ρ w x) =
          FDRep.inducedMk (inclusion k H) X w x) (by simp) (fun v w hv hw => ?_) (fun f h => ?_) w
      · simp only [map_add, LinearMap.add_apply, hv, hw]
      · rw [inducedProj_inl_mul_inr]
        exact (FDRep.inducedMk_mul (inclusion k H) X (inl k H f) h x).symm)
    (TensorProduct.ext' fun f x => inducedProj_inl X.ρ f x)

/-- The isomorphism on a pure tensor. -/
@[simp]
theorem inducedEquiv_tmul (X : FDRep k H) (f : Dual k H) (x : X.V) :
    inducedEquiv X (f ⊗ₜ[k] x) = FDRep.inducedMk (inclusion k H) X (inl k H f) x :=
  rfl

/-- The map `(f ⊗ h) ⊗ x ↦ f ⊗ h x` followed by the isomorphism takes `w ⊗ x` to its class. -/
theorem inducedEquiv_inducedProj (X : FDRep k H) (w : DrinfeldDouble k H) (x : X.V) :
    inducedEquiv X (inducedProj X.ρ w x) = FDRep.inducedMk (inclusion k H) X w x :=
  (inducedEquiv X).apply_symm_apply (FDRep.inducedMk (inclusion k H) X w x)

/-- **The induced representation of the Drinfeld double.** For a finite-dimensional representation
`X` of `H`, the isomorphism `H* ⊗ X ≅ D(H) ⊗_H X` carries the action `Hopf.DoubleCenter.inducedLin`
of `D(H)` to that on the induced representation `Hopf.FDRep.induce`. -/
theorem inducedEquiv_inducedLin (X : FDRep k H) (s : DrinfeldDouble k H) (v : Dual k H ⊗[k] X.V) :
    inducedEquiv X (inducedLin X.ρ s v) =
      ((FDRep.induce (inclusion k H)).obj X).ρ s (inducedEquiv X v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul f x => exact inducedEquiv_inducedProj X (s * inl k H f) x
  | add v w hv hw => simp only [map_add, hv, hw]

/-- The isomorphism `H* ⊗ X ≅ D(H) ⊗_H X` is natural in the representation `X`. -/
theorem inducedEquiv_map {X Y : FDRep k H} (g : X ⟶ Y) (v : Dual k H ⊗[k] X.V) :
    ((FDRep.induce (inclusion k H)).map g).1 (inducedEquiv X v) =
      inducedEquiv Y (g.1.lTensor (Dual k H) v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => rfl
  | add v w hv hw => simp only [map_add, hv, hw]

end Published.Links.InducedAction

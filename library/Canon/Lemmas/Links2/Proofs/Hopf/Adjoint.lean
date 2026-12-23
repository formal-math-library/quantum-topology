/-
The adjoint actions in the proofs are the official adjoint action of a Hopf algebra.
-/
import Canon.Hadic.Core
import Canon.Hopf.Adjoint
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.QuantumAffine.LoopExistence.Adjoint
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Other.Proofs.HopfAlgebra.AdInvariant
import Canon.RingTheory.HopfAlgebra.Transmutation

/-!
# The adjoint action of a Hopf algebra

The official adjoint action of a Hopf algebra on itself is `Hopf.adjoint`: the element `x` acts on
`y` by `∑ x₁ y S(x₂)`. The action `Canon.adjointValue` of the proofs is the same map. The action
`QuantumAffine.adjointHom σ` of a quantum group `U` on the target `A` of an algebra map `σ` is the
official one carried along `σ`: on the image of `σ` always, and on all of `A` when `A` is a Hopf
algebra and `σ` a map of Hopf algebras. The library also has the adjoint action of a topological
Hopf algebra, `Hadic.adjoint`; it is the same map where both are defined.

## Main statements

* `Published2.Links.Hopf.adjointValue_eq`, `Published2.Links.Hopf.isAdInvariant_iff`.
* `Published2.Links.Hopf.adjointAction_eq`, `Published2.Links.Hopf.hadicAdjoint_eq`: the other
  adjoint actions of the library.
* `Published2.Links.Hopf.adjointHom_map`, `Published2.Links.Hopf.adjointHom_eq_adjoint`.
-/

open PowerSeries TensorProduct QuantumGroup

namespace Published2.Links.Hopf

section Ring

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The adjoint action of the proofs is the official one, for every Hopf algebra over a
commutative ring. -/
theorem adjointValue_eq (h x : H) : Canon.adjointValue (k := k) h x = Hopf.adjoint k h x :=
  rfl

/-- The forms that the proofs call invariant under the adjoint action are the official ones. -/
theorem isAdInvariant_iff (χ : H →ₗ[k] k) : Canon.IsAdInvariant χ ↔ Hopf.IsAdInvariant k χ :=
  Iff.rfl

end Ring

/-- Over a field the map `HopfAlgebra.adjointAction` is the official adjoint action as well. -/
theorem adjointAction_eq {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] :
    (HopfAlgebra.adjointAction : H →ₗ[k] H →ₗ[k] H) = Hopf.adjoint k := by
  ext x y
  change HopfAlgebra.sandwich ((HopfAlgebra.antipode k).lTensor H (Coalgebra.comul x)) y =
    LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k y) (HopfAlgebra.antipode k)
      (Coalgebra.comul x))
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [HopfAlgebra.sandwich]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

/-- For a Hopf algebra over `k⟦X⟧` that is complete for the `X`-adic topology, the adjoint action
of the topological Hopf algebra with the same coproduct and antipode is the official one. -/
theorem hadicAdjoint_eq {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (x y : A) :
    Hadic.adjoint k ((Hadic.toCompletion k (A ⊗[k⟦X⟧] A)).comp (Bialgebra.comulAlgHom k⟦X⟧ A))
      (HopfAlgebra.antipode k⟦X⟧) x y = Hopf.adjoint k⟦X⟧ x y := by
  rw [Hadic.adjoint, AlgHom.comp_apply, Hadic.completionLinearLift_toCompletion]
  change TensorProduct.lift _ (Coalgebra.comul x) =
    LinearMap.mul' k⟦X⟧ A (TensorProduct.map (LinearMap.mulRight k⟦X⟧ y)
      (HopfAlgebra.antipode k⟦X⟧) (Coalgebra.comul x))
  induction Coalgebra.comul (R := k⟦X⟧) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

section QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {q : ℂˣ} {R : LatticeDatum C Λ}
  {A : Type*} [Ring A]

/-- The action of a quantum group along an algebra map `σ` in terms of the official coproduct and
antipode: `u` sends `a` to `∑ σ(u₁) a σ(S u₂)`. -/
theorem adjointHom_apply [Algebra ℂ A] (σ : Uq ℂ q R →ₐ[ℂ] A) (u : Uq ℂ q R) (a : A) :
    QuantumAffine.adjointHom σ u a =
      LinearMap.mul' ℂ A (TensorProduct.map (LinearMap.mulRight ℂ a ∘ₗ σ.toLinearMap)
        (σ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) (Coalgebra.comul u)) := by
  rw [Uq.comul_apply, QuantumAffine.adjointHom, AlgHom.comp_apply]
  induction Uq.comul ℂ q R u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [QuantumAffine.rightAntipode, Uq.antipode_apply, mul_assoc]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- On the image of `σ` the action is the official adjoint action of the quantum group. -/
theorem adjointHom_map [Algebra ℂ A] (σ : Uq ℂ q R →ₐ[ℂ] A) (u w : Uq ℂ q R) :
    QuantumAffine.adjointHom σ u (σ w) = σ (Hopf.adjoint ℂ u w) := by
  rw [adjointHom_apply]
  change _ = σ (LinearMap.mul' ℂ _ (TensorProduct.map (LinearMap.mulRight ℂ w)
    (HopfAlgebra.antipode ℂ) (Coalgebra.comul u)))
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a map `σ` of Hopf algebras the action is the official adjoint action of the target,
restricted along `σ`. -/
theorem adjointHom_eq_adjoint [HopfAlgebra ℂ A] (σ : Uq ℂ q R →ₐc[ℂ] A) (u : Uq ℂ q R) :
    QuantumAffine.adjointHom (σ : Uq ℂ q R →ₐ[ℂ] A) u = Hopf.adjoint ℂ (σ u) := by
  ext a
  rw [adjointHom_apply]
  change _ = LinearMap.mul' ℂ A (TensorProduct.map (LinearMap.mulRight ℂ a)
    (HopfAlgebra.antipode ℂ) (Coalgebra.comul (σ u)))
  rw [← CoalgHomClass.map_comp_comul_apply]
  induction Coalgebra.comul (R := ℂ) u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Hopf.bialgHom_antipode]
  | add x y hx hy => simp only [map_add, hx, hy]

end QuantumGroup

end Published2.Links.Hopf

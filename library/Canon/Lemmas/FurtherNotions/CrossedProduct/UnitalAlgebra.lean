/-
The theorem of Green and Julg for algebras with a unit.
-/
import Canon.Lemmas.KTheory.SplitAugmentation
import Canon.Lemmas.FurtherNotions.CrossedProduct.GreenJulg

/-!
# The theorem of Green and Julg for algebras with a unit

For an algebra with a unit the equivariant `K_0` is made of equivariant idempotents over the algebra
itself, and for one without it is the group of the classes of rank zero over the algebra with a unit
adjoined. When there is a unit the two agree, so for a compact group that acts on a unital
`C^*`-algebra `KTheory.equivariantK0` is the `K_0` of the crossed product.

## Main results

* `FurtherNotions.CrossedProduct.nonempty_equivariantK0_addEquiv_k0`: the two groups agree.
* `FurtherNotions.CrossedProduct.IsCrossedProduct.nonempty_k0_addEquiv_equivariantK0`: the theorem of
  Green and Julg.
-/

open KTheory KTheory.AlgAction

namespace FurtherNotions.CrossedProduct

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [CStarAlgebra A]
  {α : AlgAction G A} {β : G →* (A →ₐ[ℂ] A)}

/-- For an algebra with a unit the classes of rank zero over the algebra with a new unit adjoined
are the equivariant `K_0` of the algebra. -/
theorem nonempty_equivariantK0_addEquiv_k0 (h : ∀ g a, α.toFun g a = β g a) :
    Nonempty (equivariantK0 β ≃+ α.k0) := by
  obtain ⟨φ, -⟩ := equivariantK0.exists_addEquiv_ker (β := β) (α := α.unitAction)
    (Unitization.lift (NonUnitalAlgHom.id ℂ A)) (fun g r => by
      simp [unitAction_apply, unitMap, h, Unitization.algebraMap_eq_inl])
    (Unitization.inrNonUnitalAlgHom ℂ A) (fun g a => by ext <;> simp [unitAction_apply, h])
    (Unitization.fstHom ℂ A) α.fstHom_unitAction (fun a => by simp) (fun a => by simp)
    (fun r => by ext <;> simp [sub_eq_add_neg, Algebra.algebraMap_eq_smul_one])
  exact ⟨φ⟩

/-- **The theorem of Green and Julg** for a `C^*`-algebra with a unit: the `K_0` of its crossed
product with a compact group is its equivariant `K_0`. -/
theorem IsCrossedProduct.nonempty_k0_addEquiv_equivariantK0 [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {B : Type*} [NonUnitalCStarAlgebra B] {j : C(G, A) →L[ℂ] B}
    (hj : IsCrossedProduct α j) (h : ∀ g a, α.toFun g a = β g a)
    (hβ : ∀ g a, β g (star a) = star (β g a)) :
    Nonempty ((trivialAction B).k0 ≃+ equivariantK0 β) := by
  obtain ⟨φ, -⟩ := hj.exists_addEquiv fun g a => by rw [h, h, hβ]
  exact (nonempty_equivariantK0_addEquiv_k0 h).map fun ψ => φ.trans ψ.symm

end FurtherNotions.CrossedProduct

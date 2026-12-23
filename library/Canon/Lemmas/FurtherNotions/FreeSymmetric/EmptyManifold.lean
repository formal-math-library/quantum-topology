/-
The identity of the empty manifold has no automorphisms in the oriented bordism bicategory.
-/
import Canon.Bordism.BordismBicat

/-!
# Automorphisms of the identity of the empty manifold

The vertical composite of two bordisms between bordisms contains both of them.  So an invertible
endomorphism of the identity of the empty manifold, a closed manifold, has no points.

* `BordismB.TwoBordism.equiv_of_isEmpty`: bordisms between bordisms without points are equivalent.
* `Oriented.CobBicat.hom_eq_id_of_empty`: every automorphism of the identity 1-morphism of the
  empty manifold is the identity.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- Two bordisms without points between the same two bordisms are equivalent. -/
theorem TwoBordism.equiv_of_isEmpty {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (W W' : TwoBordism S T) [IsEmpty W.carrier] [IsEmpty W'.carrier] : W.Equiv W' :=
  ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
     contMDiff_toFun := fun x => isEmptyElim x
     contMDiff_invFun := fun x => isEmptyElim x },
    fun x => isEmptyElim x, 1, one_pos, fun p _ => isEmptyElim (W.sourceCollar p),
    fun p _ => isEmptyElim (W.targetCollar p), fun p _ => isEmptyElim (W.inCollar p),
    fun p _ => isEmptyElim (W.outCollar p)⟩

/-- If the vertical composite of two classes of bordisms between bordisms is the class of a bordism
without points, then the first is the class of a bordism without points. -/
theorem TwoBordism.Class.IsVComp.exists_isEmpty {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {a : Class S T} {b : Class T U} {X : TwoBordism S U}
    [IsEmpty X.carrier] (h : Class.IsVComp a b (Class.mk X)) :
    ∃ W : TwoBordism S T, IsEmpty W.carrier ∧ Class.mk W = a := by
  obtain ⟨W₁, W₂, Y, j₁, j₂, rfl, rfl, hY, -⟩ := h
  obtain ⟨ψ, -⟩ := Class.mk_eq_mk_iff.1 hY
  exact ⟨W₁, ⟨fun w => isEmptyElim (ψ (j₁ w))⟩, rfl⟩

end BordismB

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism

/-- Every automorphism of the identity 1-morphism of the empty manifold in the oriented bordism
bicategory is the identity. -/
theorem hom_eq_id_of_empty (m : ℕ) (e : 𝟙 (emptyObj m) ≅ 𝟙 (emptyObj m)) : e.hom = 𝟙 _ := by
  have := isEmpty_cylinder_cylinder_empty m
  have h : Class.IsVComp (M := ClosedOrientedManifold.empty m) (N := ClosedOrientedManifold.empty m)
      e.hom e.inv (Class.mk (cylinder (BordismB.cylinder (ClosedOrientedManifold.empty m)))) := by
    have h' := Class.isVComp_vcomp (M := ClosedOrientedManifold.empty m)
      (N := ClosedOrientedManifold.empty m) e.hom e.inv
    rwa [← comp₂_eq, e.hom_inv_id] at h'
  obtain ⟨W, hW, hWe⟩ := h.exists_isEmpty
  exact hWe.symm.trans (Class.mk_eq_mk_iff.2 (equiv_of_isEmpty _ _))

end Oriented.CobBicat

import Canon.Lemmas.Links.Proofs.DrinfeldDouble.DualAction
import Canon.Published.DrinfeldDouble.Center

/-!
# From the centre to the representations of the Drinfeld double

An object of the centre of the category of representations of a finite-dimensional Hopf algebra `H`
gives a representation of the Drinfeld double of `H` on the same space.
`Hopf.DoubleCenter.ofCenter` and `Hopf.DoubleCenter.ofRightCenter` do so for half-braidings
`V ⊗ X ≅ X ⊗ V` and `X ⊗ V ≅ V ⊗ X`, and `Published.DrinfeldDouble.ofCenter` for the latter. They
are the same functor, up to the inversion of half-braidings.

## Main results

* `Published.Links.OfCenter.ofCenter_eq`: the functors for `V ⊗ X ≅ X ⊗ V`.
* `Published.Links.OfCenter.ofCenterMap_eq`: their values at morphisms.
* `Published.Links.OfCenter.ofRightCenter_eq`: the functors for `X ⊗ V ≅ V ⊗ X`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite
open Hopf (FDRep)
open Hopf.DoubleCenter (ofCenterObj heq_of_val_heq)

noncomputable section

namespace Published.Links.OfCenter

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The representation `Hopf.DoubleCenter.ofCenterObj` of the double is the value of
`Published.DrinfeldDouble.ofCenter` at the object with the inverse half-braiding. -/
theorem ofCenterObj_eq (Z : Center (FDRep k H)) :
    ofCenterObj Z =
      (Center.leftToRight (FDRep k H) ⋙ Published.DrinfeldDouble.ofCenter).obj Z := by
  have h : (ofCenterObj Z).ρ =
      ((Center.leftToRight (FDRep k H) ⋙ Published.DrinfeldDouble.ofCenter).obj Z).ρ :=
    AlgHom.toLinearMap_injective
      (congrArg (Hopf.doubleLift · Z.1.ρ) (DualAction.formHom_eq Z))
  exact congrArg (fun ρ => ({ V := Z.1.V, ρ := ρ } : FDRep k (Hopf.DrinfeldDouble k H))) h

variable (k H) in
/-- **The functors from the centre to the representations of the double agree**:
`Hopf.DoubleCenter.ofCenter` is `Published.DrinfeldDouble.ofCenter` after the functor that inverts
the half-braidings. -/
theorem ofCenter_eq : Hopf.DoubleCenter.ofCenter =
    Center.leftToRight (FDRep k H) ⋙ Published.DrinfeldDouble.ofCenter :=
  Functor.hext ofCenterObj_eq fun Z W f =>
    heq_of_val_heq (ofCenterObj_eq Z) (ofCenterObj_eq W)
      (show HEq (f.f.1 : Z.1.V →ₗ[k] W.1.V) (f.f.1 : Z.1.V →ₗ[k] W.1.V) from HEq.rfl)

/-- **The functors from the centre agree on morphisms.** For every morphism `f` of the centre the
morphism `Hopf.DoubleCenter.ofCenterMap f` is the value of `Published.DrinfeldDouble.ofCenter` at
`f`, seen as a morphism between the objects with the inverse half-braidings. -/
theorem ofCenterMap_eq {Z W : Center (FDRep k H)} (f : Z ⟶ W) :
    Hopf.DoubleCenter.ofCenterMap f = eqToHom (ofCenterObj_eq Z) ≫
      (Center.leftToRight (FDRep k H) ⋙ Published.DrinfeldDouble.ofCenter).map f ≫
        eqToHom (ofCenterObj_eq W).symm :=
  CategoryTheory.Functor.congr_hom (ofCenter_eq k H) f

variable (k H) in
/-- **The functors from the centre of right half-braidings to the representations of the double
agree**: `Hopf.DoubleCenter.ofRightCenter` and `Published.DrinfeldDouble.ofCenter` are equal. -/
theorem ofRightCenter_eq :
    Hopf.DoubleCenter.ofRightCenter k H = Published.DrinfeldDouble.ofCenter := by
  rw [Hopf.DoubleCenter.ofRightCenter, ofCenter_eq, ← Functor.assoc,
    Center.rightToLeft_leftToRight, Functor.id_comp]

end Published.Links.OfCenter

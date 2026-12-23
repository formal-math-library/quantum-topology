import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Canon.Lemmas.Hopf.DoubleCenter.CentralIso
import Canon.Published.HopfMonad.DoubleCentralizer

/-!
# The coends of the modules of a Hopf algebra

For a module `X` of a finite-dimensional Hopf algebra `H`, the coend of `Y ⊗ X ⊗ Y∨` is
`D(H) ⊗_H X`.  `Published.HopfMonad.doubleCentralizer` has the quotient `D(H) ⊗_H X` with the
universal dinatural transformation `y ⊗ x ⊗ f ↦ f(· y) ⊗ x`.  `Hopf.DoubleCenter.freeConjCoend` has
the same module in the coordinates `H* ⊗ X`, with the universal natural transformation
`y ⊗ x ↦ ∑ (eⁱ ⊗ x) ⊗ eᵢ y` from `Y ⊗ X`.  The conjugation coend of a centralizer
(`CategoryTheory.Centralizer.conjCoend`) puts the first into the form of the second.

## Main results

* `Published.Links.DoubleCentralizer.u_comp_eq_iff`: exactly one morphism takes the one universal
  transformation to the other, the isomorphism that sends `f ⊗ x` to its class.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open Hopf Hopf.FDRep Hopf.DrinfeldDouble Hopf.DoubleCenter Published.HopfMonad

namespace Published.Links.DoubleCentralizer

attribute [local instance] MonoidalOpposite.rightRigidCategory

/-- In the monoidal opposite, bending a family of morphisms `Y ⊗ X ⊗ Y∨ ⟶ W` is transposing it. -/
theorem unmop_bend {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
    {X W : C} (g : ∀ Y : C, Y ⊗ X ⊗ (ᘁY : C) ⟶ W) (Y : C) :
    (CentralMonad.bend (V := mop X) (W := mop W)
      (fun Z => (α_ (Zᘁ : Cᴹᵒᵖ) (mop X) Z).inv ≫ (g Z.unmop).mop) (mop Y)).unmop =
        𝟙 (Y ⊗ X) ⊗≫ (Y ⊗ X) ◁ η_ (ᘁY : C) Y ⊗≫ g Y ▷ Y := by
  change (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ η_ (ᘁY : C) Y ≫ (α_ (Y ⊗ X) (ᘁY : C) Y).inv ≫
    ((α_ Y X (ᘁY : C)).hom ≫ g Y) ▷ Y = _
  monoidal

attribute [local instance] FDRep.rigidCategory

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The isomorphism from `H* ⊗ X` to `D(H) ⊗_H X` respects the universal transformations. -/
theorem u_comp_freeCoendsIso (X : FDRep k H) (Z : (FDRep k H)ᴹᵒᵖ) :
    (freeConjCoend X).u Z ≫ Z ◁ (freeCoendsIso (mop X)).hom =
      ((doubleCentralizer k H).conjCoend (mop X)).u Z := by
  let M := (induce (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)).obj X
  let g : X ⟶ DoubleCenter.restrictObj M := (doubleMonad k H).η.app X
  have h := transpose_moduleLeg M g Z.unmop
  rw [← show doubleLeg X Z.unmop = moduleLeg M g Z.unmop from
    FDRep.hom_ext (eq_moduleLeg_of_tmul fun _ _ _ => rfl)] at h
  exact Quiver.Hom.unmop_inj ((freeU_freeLift M g Z.unmop).trans
    (h.symm.trans (unmop_bend (doubleLeg X) Z.unmop).symm))

/-- **The two coends agree.** A morphism takes the universal transformation of
`Hopf.DoubleCenter.freeConjCoend` to that of `Published.HopfMonad.doubleCentralizer` exactly when it
is the isomorphism from `H* ⊗ X` to `D(H) ⊗_H X` that sends `f ⊗ x` to its class. -/
theorem u_comp_eq_iff (X : FDRep k H)
    (e : (freeConjCoend X).T ⟶ ((doubleCentralizer k H).conjCoend (mop X)).T) :
    (∀ Z, (freeConjCoend X).u Z ≫ Z ◁ e = ((doubleCentralizer k H).conjCoend (mop X)).u Z) ↔
      e = (freeCoendsIso (mop X)).hom := by
  refine ⟨fun h => (freeConjCoend X).hom_ext₀ _ _ fun Z => (h Z).trans ?_, ?_⟩
  · exact (u_comp_freeCoendsIso X Z).symm
  · rintro rfl Z
    exact u_comp_freeCoendsIso X Z

end Published.Links.DoubleCentralizer

/-
Isomorphisms between inverses of isomorphic equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCells

/-!
# Inverses of isomorphic equivalences

Isomorphic equivalences in a bicategory have isomorphic inverses, naturally.

* `FurtherProofs.EmergentFermions.inverseCell`: the isomorphism.
* `FurtherProofs.EmergentFermions.inverseCells_inverseCell`: it carries one unit to the other.
* `FurtherProofs.EmergentFermions.inverseCell_squareComm`: it is natural.
* `FurtherProofs.EmergentFermions.core_changeEnds`: squares with isomorphic ends have isomorphic
  inverses.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {Q : Type u} [Bicategory.{w, v} Q] {a b a' b' : Q} {x x₂ : a ⟶ b} {y y₂ : b ⟶ a}
  {x' x₂' : a' ⟶ b'} {y' y₂' : b' ⟶ a'} {f : a ⟶ a'} {g : b ⟶ b'}

/-- Isomorphic equivalences have isomorphic inverses. -/
def inverseCell (hx : Bicategory.IsEquivalence x) (η : 𝟙 a ≅ x ≫ y) (η₂ : 𝟙 a ≅ x₂ ≫ y₂)
    (φ : x₂ ≅ x) : y₂ ≅ y :=
  (λ_ y₂).symm ≪≫ inverseSquare hx η η₂ (λ_ x₂ ≪≫ φ ≪≫ (ρ_ x).symm) ≪≫ ρ_ y

/-- The isomorphism of the inverses carries one unit to the other. -/
theorem inverseCells_inverseCell (hx : Bicategory.IsEquivalence x) (η : 𝟙 a ≅ x ≫ y)
    (η₂ : 𝟙 a ≅ x₂ ≫ y₂) (φ : x₂ ≅ x) :
    InverseCells η₂ η φ.hom (inverseCell hx η η₂ φ).hom :=
  .of_isInverseSquare
    (isInverseSquare_inverseSquare hx η η₂ (λ_ x₂ ≪≫ φ ≪≫ (ρ_ x).symm)) (Iso.refl _) (Iso.refl _)
    (LegsComm.refl _) (by simp [LegsComm, inverseCell])

/-- The isomorphism of the inverses is natural when the given one is. -/
theorem inverseCell_squareComm (hx : Bicategory.IsEquivalence x)
    (hx' : Bicategory.IsEquivalence x') {η : 𝟙 a ≅ x ≫ y} {η₂ : 𝟙 a ≅ x₂ ≫ y₂}
    {η' : 𝟙 a' ≅ x' ≫ y'} {η₂' : 𝟙 a' ≅ x₂' ≫ y₂'} {φ : x₂ ≅ x} {φ' : x₂' ≅ x'}
    {Nx : f ≫ x' ≅ x ≫ g} {Nx₂ : f ≫ x₂' ≅ x₂ ≫ g} {Ny : g ≫ y' ≅ y ≫ f} {Ny₂ : g ≫ y₂' ≅ y₂ ≫ f}
    (hη : IsInverseSquare η η' Nx Ny) (hη₂ : IsInverseSquare η₂ η₂' Nx₂ Ny₂)
    (h : SquareComm Nx₂ Nx φ.hom φ'.hom) :
    SquareComm Ny₂ Ny (inverseCell hx η η₂ φ).hom (inverseCell hx' η' η₂' φ').hom := by
  have h₁ := (SquareComm.leftUnitor_hom Nx₂).comp (h.comp (SquareComm.rightUnitor_inv Nx))
  have h₂ := IsInverseSquare.cube hx
    (isInverseSquare_inverseSquare hx η η₂ (λ_ x₂ ≪≫ φ ≪≫ (ρ_ x).symm))
    (isInverseSquare_inverseSquare hx' η' η₂' (λ_ x₂' ≪≫ φ' ≪≫ (ρ_ x').symm)) hη hη₂ h₁
  exact (SquareComm.leftUnitor_inv Ny₂).comp (h₂.comp (SquareComm.rightUnitor_hom Ny))

/-- Squares with isomorphic ends have inverses with isomorphic ends. -/
theorem core_changeEnds {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 a' ≅ x' ≫ y'} {ξ : 𝟙 a ≅ x₂ ≫ y₂}
    {ξ' : 𝟙 a' ≅ x₂' ≫ y₂'} {n : f ≫ x' ≅ x ≫ g} {n₂ : f ≫ x₂' ≅ x₂ ≫ g} {Z : g ≫ y' ≅ y ≫ f}
    {Z₂ : g ≫ y₂' ≅ y₂ ≫ f} (h : IsInverseSquare η η' n Z) (h₂ : IsInverseSquare ξ ξ' n₂ Z₂)
    (hx₂ : Bicategory.IsEquivalence x₂) (e : x ≅ x₂) (e' : x' ≅ x₂') (i : y ≅ y₂) (i' : y' ≅ y₂')
    (hξ : η.hom ≫ e.hom ▷ y ≫ x₂ ◁ i.hom = ξ.hom)
    (hξ' : η'.hom ≫ e'.hom ▷ y' ≫ x₂' ◁ i'.hom = ξ'.hom) (hn : SquareComm n n₂ e.hom e'.hom) :
    SquareComm Z Z₂ i.hom i'.hom := by
  have hc : conjSquare n e e' = n₂ := Iso.ext ((Iso.inv_comp_eq (whiskerLeftIso f e')).2 hn.symm)
  have h' := h.conj e e' i i' hξ hξ'
  rw [hc] at h'
  exact h'.unique hx₂ h₂ ▸ conjSquare_squareComm Z i i'

end FurtherProofs.EmergentFermions

end

/-
The simple objects of a presented 2-category come in pairs.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.EvenHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation

/-!
# The components of a presented 2-category

The simple objects of a 2-category that a delooping presents come in pairs: there are nonzero
1-morphisms between two of them when their elements of the group agree up to the involution.

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.nonempty_equivalence_or`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory Limits MonoidalCategory

namespace FurtherProofs.EmergentFermions.FermionDatum.Presentation

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Two simple objects in each component**: a simple object that receives a nonzero 1-morphism
from the value at `x` is equivalent to this value or to that at the translate of `x`. -/
theorem nonempty_equivalence_or [LocallyLinear ℂ D] (p : d.Presentation P MD) {X Y : D}
    {x : FermionDelooping F d.involution} (e : Bicategory.Equivalence X (p.functor.obj x))
    (hY : Simple (𝟙 Y)) {f : X ⟶ Y} (hf : ¬ IsZero f) : Nonempty (Bicategory.Equivalence X Y) ∨
      Nonempty (Bicategory.Equivalence Y (p.functor.obj ⟨d.involution.elt * x.elt⟩)) := by
  obtain ⟨⟨y⟩, ⟨e'⟩⟩ := p.exists_equivalence Y hY
  have := p.isEquivalence_mapFunctor x ⟨y⟩
  let G := p.functor.mapFunctor x ⟨y⟩
  let g := G.objPreimage (e.inv ≫ f ≫ e'.hom)
  obtain h | ⟨a, -, rfl⟩ := g.isStep
  · have h' : IsZero g := ⟨fun Z => h.1 Z.obj, fun Z => h.2 Z.obj⟩
    exact absurd (isZero_of_comp_isEquivalence ℂ (e := e'.hom) ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩
      (isZero_of_isEquivalence_comp ℂ (e := e.inv) ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
        ((G.map_isZero h').of_iso (G.objObjPreimageIso _).symm))) hf
  · obtain rfl | rfl : a = 0 ∨ a = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a
    · rw [d.involution.shift_zero] at e'
      obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := IsEquivalence.comp (f := e.hom) (g := e'.inv)
        ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ ⟨e'.hom, ⟨e'.counit.symm⟩, ⟨e'.unit.symm⟩⟩
      exact .inl ⟨.mkOfAdjointifyCounit η ε⟩
    · rw [d.involution.shift_one] at e'
      exact .inr ⟨e'⟩

end FurtherProofs.EmergentFermions.FermionDatum.Presentation

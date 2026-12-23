/-
Foams between all sl2 webs over a commutative ring.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.OverRing
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Structure

/-!
# Foams between all webs over a commutative ring

* `FoamCat.Sl2.AllWebs.exists_isBaseChange_hom`: the foams over a commutative ring are the integral
  ones with coefficients in the ring.
-/

open CategoryTheory PresentedBicategory FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

attribute [local instance] InducedLinear.homPreadditive InducedLinear.homLinear

variable {m : ℕ} {Z : Prop}

/-- **Extension of scalars.** The 2-morphisms over a commutative ring `k` between two webs are the
extension of scalars of the 2-morphisms over `ℤ` between the same webs. -/
theorem exists_isBaseChange_hom (k : Type) [CommRing k] {x y : AllWebs m Z ℤ} (f g : x ⟶ y) :
    ∃ (x' y' : AllWebs m Z k) (f' g' : x' ⟶ y') (φ : (f ⟶ g) →+ (f' ⟶ g')),
      (x' = x ∧ y' = y ∧ f'.hom.1 = f.hom.1 ∧ g'.hom.1 = g.hom.1) ∧
        IsBaseChange k φ.toIntLinearMap := by
  obtain ⟨φ, -, hφ, -⟩ := FurtherTheory.PresentedBaseChange.exists_isBaseChange
    (relationsOver_relations (Z := Z) (k := k)) Gen.degree (Option.map labelLevel x) f.hom.1 g.hom.1
  let x' : AllWebs m Z k := x
  let y' : AllWebs m Z k := y
  let f' : x' ⟶ y' := Bicategory.InducedBicategory.mkHom ⟨f.hom.1, f.hom.2⟩
  let g' : x' ⟶ y' := Bicategory.InducedBicategory.mkHom ⟨g.hom.1, g.hom.2⟩
  let e : (f' ⟶ g') ≃ₗ[k] (f'.hom ⟶ g'.hom) :=
    { InducedLinear.homAddEquiv f' g' with map_smul' := fun _ _ => rfl }
  refine ⟨x', y', f', g', (e.symm.toAddEquiv.toAddMonoidHom.comp φ).comp
    (InducedLinear.homAddEquiv f g).toAddMonoidHom, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  exact (IsBaseChange.iff_of_equiv_comm (InducedLinear.homAddEquiv f g).toIntLinearEquiv e
    (LinearMap.ext fun η => rfl)).2 hφ

end FoamCat.Sl2.AllWebs

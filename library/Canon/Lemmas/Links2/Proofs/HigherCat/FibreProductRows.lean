/-
Homotopy fibre products of bisimplicial spaces, row by row and level by level.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Pinned
import Canon.Published2.HomotopyFibreProduct.LevelwiseMaps

/-!
# Homotopy fibre products of bisimplicial spaces

The proofs form the homotopy fibre product of two maps of bisimplicial spaces row by row
(`HigherCat.Bridge.hoPullbackRows`). Read as a diagram of spaces over pairs of simplices it is the
official levelwise homotopy fibre product `Published2.HomotopyFibreProduct.levelwise`
(`rowsIso`, the identity at every pair of simplices), with the same first projection
(`rowsIso_hom_fst`) and the same induced maps (`uncurry_map_rowsIso_hom`).
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Published2.HomotopyFibreProduct

namespace Published2.Links.HigherCat

variable {A B C A' B' C' : SimplicialObject (SimplicialObject SSet.{u})}

/-- The homotopy fibre product of two maps of bisimplicial spaces taken row by row is the levelwise
homotopy fibre product over pairs of simplices. -/
noncomputable def rowsIso (f : A ⟶ C) (g : B ⟶ C) :
    Functor.uncurry.obj (hoPullbackRows f g) ≅
      levelwise (Functor.uncurry.map f) (Functor.uncurry.map g) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} φ => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact hoPullback.map_comp _ _ _ (congrArg (fun t => t.app p.2) (f.naturality φ.1).symm)
      (congrArg (fun t => t.app p.2) (g.naturality φ.1).symm) _ _ _
      ((f.app q.1).naturality φ.2).symm ((g.app q.1).naturality φ.2).symm

/-- At every pair of simplices the two homotopy fibre products are the same space. -/
theorem rowsIso_hom_app (f : A ⟶ C) (g : B ⟶ C) (p : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    (rowsIso f g).hom.app p = 𝟙 _ :=
  rfl

/-- The two homotopy fibre products have the same first projection. -/
theorem rowsIso_hom_fst (f : A ⟶ C) (g : B ⟶ C) :
    (rowsIso f g).hom ≫ levelwise.fst _ _ = Functor.uncurry.map (hoPullbackRows.fst f g) :=
  NatTrans.ext (funext fun _ => Category.id_comp _)

/-- A map of cospans induces the same map between the two homotopy fibre products. -/
theorem uncurry_map_rowsIso_hom {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} (α : A ⟶ A')
    (β : B ⟶ B') (γ : C ⟶ C') (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') :
    Functor.uncurry.map (hoPullbackRows.map α β γ h₁ h₂) ≫ (rowsIso f' g').hom =
      (rowsIso f g).hom ≫ levelwise.map (Functor.uncurry.map α) (Functor.uncurry.map β)
        (Functor.uncurry.map γ)
        (by rw [← Functor.map_comp, h₁, Functor.map_comp])
        (by rw [← Functor.map_comp, h₂, Functor.map_comp]) :=
  NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end Published2.Links.HigherCat

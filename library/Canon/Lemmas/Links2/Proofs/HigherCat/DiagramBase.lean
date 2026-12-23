import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeNerve

/-!
# The projection of the relative nerve of a diagram on `(Δⁿ)ᵒᵖ`

For a diagram `F` of simplicial sets on `(Δⁿ)ᵒᵖ`, the map `HigherCat.Bridge.diagramBase F` sends a
simplex of the relative nerve of `F` to its chain in `(Δⁿ)ᵒᵖ`.  The official projection
`Export.relativeNerve.proj` does so for diagrams on a category whose objects and morphisms lie in
the universe of the values.  Up to this change of universe of the index category the two maps agree.

## Main definitions and results

* `Published2.Links.HigherCat.diagramNerveIso`: the isomorphism of the relative nerves.
* `Published2.Links.HigherCat.smallNerveIso`: the isomorphism of the bases.
* `Published2.Links.HigherCat.diagramBase_eq_proj`: the two projections agree.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (MultiSimplex)

noncomputable section

namespace Published2.Links.HigherCat

variable {n : ℕ} (F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u})

/-- The diagram on `(Δⁿ)ᵒᵖ` with the objects and morphisms of the index category moved to the
universe of the values. -/
abbrev smallDiagram : AsSmall.{u} (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} := AsSmall.down ⋙ F

/-- The relative nerve of a diagram does not change when the index category is moved to a larger
universe. -/
def smallDiagramIso : Canon.relativeNerve F ≅ Canon.relativeNerve (smallDiagram F) where
  hom :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ AsSmall.up
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s =>
        { base := s.base ⋙ AsSmall.down
          fibre := s.fibre
          compat := s.compat }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The relative nerve of a diagram on `(Δⁿ)ᵒᵖ` is isomorphic to the official one. -/
def diagramNerveIso : Canon.relativeNerve F ≅ Export.relativeNerve (smallDiagram F) :=
  smallDiagramIso F ≪≫ HigherCategory.relativeNerveIso _

variable (n) in
/-- The nerve of `(Δⁿ)ᵒᵖ` with objects and morphisms lifted to the universe `u` is `NDelta n`. -/
def smallNerveIso : nerve (AsSmall.{u} (MultiSimplex n)ᵒᵖ) ≅ NDelta.{u} n where
  hom :=
    { app := fun m => ↾fun c =>
        (c ⋙ AsSmall.down ⋙ (DeltaN.lift.{u} n).op : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun m => ↾fun c =>
        (c ⋙ (_root_.HigherCat.Bridge.downFunctor n).op ⋙ AsSmall.up :
          ComposableArrows (AsSmall.{u} (MultiSimplex n)ᵒᵖ) m.unop.len)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **The projections agree**: under the isomorphism of the relative nerves, the projection
`HigherCat.Bridge.diagramBase` is the official projection `Export.relativeNerve.proj`. -/
theorem diagramBase_eq_proj :
    (diagramNerveIso F).hom ≫ Export.relativeNerve.proj _ ≫ (smallNerveIso n).hom =
      _root_.HigherCat.Bridge.diagramBase F :=
  rfl

end Published2.Links.HigherCat

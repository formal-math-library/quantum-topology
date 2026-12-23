import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Published2.HomotopyFixedPoints.Comparison

/-!
# Constant homotopy fixed points

In the proofs a map `c : Z ⟶ R` of simplicial sets whose values are fixed by the simplicial group
`G` gives the family `FusionFieldTheory.fixedFamily c` of constant homotopy fixed points of `R`.  It
is the official comparison map `R^G → R^{hG}` composed with `c`, read as a map to the fixed points.
For the inclusion of the fixed points it is the comparison map itself.

## Main results

* `Published2.Links.HomotopyFixedPoints.fixedFamily_eq`: the family of any map with fixed values.
* `Published2.Links.HomotopyFixedPoints.fixedFamily_ι`: the family of the inclusion.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2.Links.HomotopyFixedPoints

open Published2.HomotopyFixedPoints

variable {G R Z : SSet.{u}} [GrpObj G] [ModObj G R]

/-- A map has fixed values exactly when its image lies in the official fixed points. -/
theorem range_le_fixedPoints_iff (c : Z ⟶ R) :
    SSet.Subcomplex.range c ≤ fixedPoints G R ↔
      ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
        smulApp G R g (c.app L z) = c.app L z := by
  constructor
  · intro h L g z
    simpa using h L ⟨z, rfl⟩ L (𝟙 L) g
  · rintro h n _ ⟨z, rfl⟩ L b g
    rw [← NatTrans.naturality_apply c]
    exact h L g _

/-- **The constant homotopy fixed points at the values of a map** are the images of these values
under the official comparison map, for every map whose values are fixed. -/
theorem fixedFamily_eq (c : Z ⟶ R) (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
    smulApp G R g (c.app L z) = c.app L z) :
    FusionFieldTheory.fixedFamily c hc =
      SSet.Subcomplex.lift c ((range_le_fixedPoints_iff c).2 hc) ≫ comparison G R :=
  rfl

/-- The constant homotopy fixed points at all fixed points are given by the official comparison
map. -/
theorem fixedFamily_ι : FusionFieldTheory.fixedFamily (G := G) (fixedPoints G R).ι
    (fun L g z => by simpa using z.2 L (𝟙 L) g) = comparison G R :=
  rfl

end Published2.Links.HomotopyFixedPoints

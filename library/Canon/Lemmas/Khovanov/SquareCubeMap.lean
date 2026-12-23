/-
The sides of the square of two crossings as morphisms of the Khovanov complexes.
-/
import Canon.Khovanov.TangencySquare
import Canon.Khovanov.NormalizedComplex

/-!
# The sides of the square as morphisms of cochain complexes

A map of cubes between two of the four diagrams `D₁(∗uv)` in which two crossings of a diagram
`D₁` are smoothed (`KhovanovB.SquareCubeMap`) is a linear map between the chains that keeps the
height, lowers the degree by one and commutes with the differentials.  This file proves that it
gives, in each degree `j`, a morphism of cochain complexes from the part of degree `j` of the
Khovanov complex of the first diagram to the part of degree `j - 1` of the Khovanov complex of
the second, with the same values.

## Main results

* `KhovanovB.SquareCubeMap.exists_hom`: the morphism of cochain complexes in each degree.
-/

open CategoryTheory

namespace KhovanovB

open Diagram

variable {R : Type*} [CommRing R] {D₁ : PD} {a b : D₁.Crossing} {hab : a ≠ b} {u v u' v' : Bool}

/-- **A side of the square is a morphism of complexes in each degree.**  For each degree `j`, a
map of cubes from `D₁(∗uv)` to `D₁(∗u'v')` restricts to a morphism of cochain complexes from the
part of degree `j` of the Khovanov complex of `D₁(∗uv)` to the part of degree `j - 1` of the
Khovanov complex of `D₁(∗u'v')`. -/
theorem SquareCubeMap.exists_hom (f : SquareCubeMap R D₁ a b hab u v u' v') (j : ℤ) :
    ∃ φ : unnormalizedComplex R (D₁.resolveTwo a b hab u v) j ⟶
        unnormalizedComplex R (D₁.resolveTwo a b hab u' v') (j - 1),
      ∀ (i : ℤ) (y : bracketPiece R (D₁.resolveTwo a b hab u v) i j),
        (bracketPiece R (D₁.resolveTwo a b hab u' v') i (j - 1)).subtype ((φ.f i).hom y) =
          f.val y := by
  refine ⟨{ f := fun i => ModuleCat.ofHom
              (f.val.restrict fun y hy => f.property.2.2.1 i j y hy)
            comm' := ?_ }, fun i y => rfl⟩
  intro i i' h
  ext y
  refine Subtype.ext ?_
  have h1 := ModuleComplex.ofPieces_d_apply (differential R (D₁.resolveTwo a b hab u v))
    (fun r => bracketPiece R (D₁.resolveTwo a b hab u v) r j)
    (fun _ _ hx => differential_mem_bracketPiece R (D₁.resolveTwo a b hab u v).isPlanar hx)
    (fun _ x _ => LinearMap.congr_fun
      (differential_comp_differential R (D₁.resolveTwo a b hab u v).isPlanar) x) h y
  have h2 := ModuleComplex.ofPieces_d_apply (differential R (D₁.resolveTwo a b hab u' v'))
    (fun r => bracketPiece R (D₁.resolveTwo a b hab u' v') r (j - 1))
    (fun _ _ hx => differential_mem_bracketPiece R (D₁.resolveTwo a b hab u' v').isPlanar hx)
    (fun _ x _ => LinearMap.congr_fun
      (differential_comp_differential R (D₁.resolveTwo a b hab u' v').isPlanar) x) h
    (f.val.restrict (fun y hy => f.property.2.2.1 i j y hy) y)
  exact h2.trans ((f.property.2.2.2 y.1).symm.trans (congrArg f.val h1.symm))

end KhovanovB

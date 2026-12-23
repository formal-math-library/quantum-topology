import Canon.Lemmas.InfinityCat.CatColimits.CoconeGlue
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The cylinder of a strict cocone

A strict cocone with apex `a` under a diagram in a coherent nerve, glued to the constant diagram
at `a`, is a map out of the product of the shape with `Δ[1]`: the diagram over `0` and constant at
`a` over `1`.

## Main definitions and results

* `CoherentNerve.StrictCocone.cylinder`, with `ι₀_cylinder` and `ι₁_cylinder`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

namespace CoherentNerve.StrictCocone

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{v}}
  {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a : C}

/-- The cylinder on a shape, read in the universe of the shape. -/
noncomputable def lowerCylinder (K : SSet.{v}) :
    SSet.uliftFunctor.{u, v}.obj K ⊗ Δ[1] ⟶ SSet.uliftFunctor.{u, v}.obj (K ⊗ Δ[1]) where
  app _ := ↾fun z => ⟨(z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
  naturality _ _ _ := rfl

/-- The constant diagram at the apex is based at it. -/
theorem isBasedAt_vertexOf (a : C) (τ : K ⟶ Δ[1]) :
    IsBasedAt (SSet.const (vertexOf a) : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)
      τ a :=
  fun _ _ _ => rfl

/-- The cylinder of a strict cocone. -/
noncomputable def cylinder (U : StrictCocone p a) :
    SSet.uliftFunctor.{u, v}.obj K ⊗ Δ[1] ⟶ SimplicialNerve C :=
  lowerCylinder K ≫ (U.comap (fst K Δ[1])).glue (isBasedAt_vertexOf a (snd K Δ[1]))

/-- The cylinder of a strict cocone starts at the diagram. -/
theorem ι₀_cylinder (U : StrictCocone p a) : SSet.ι₀ ≫ U.cylinder = p := by
  ext d σ
  exact (U.comap (fst K Δ[1])).glue_app_of_zero _ _ fun _ => rfl

/-- The cylinder of a strict cocone ends at the apex. -/
theorem ι₁_cylinder (U : StrictCocone p a) :
    SSet.ι₁ ≫ U.cylinder = SSet.const (vertexOf a) := by
  ext d σ
  exact (U.comap (fst K Δ[1])).glue_app_of_one _ _ fun _ => rfl

end CoherentNerve.StrictCocone

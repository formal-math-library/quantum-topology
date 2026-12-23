/-
Missing colours at the points dual to a triangulation as units.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.FurtherTheorems.GeneralisedOrbifolds.PointLabel

/-!
# Missing colours as units

A ribbon graph may lie along some of the lines dual to a triangulation.  A line without a ribbon can
be drawn as a ribbon of the unit colour, and then the coupon of every tetrahedron has four legs.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsUnitFilling`: a coupon with the missing colours as units.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isUnitFilling`: every coupon has such a filling.
-/

open CategoryTheory DefectTQFT.SpecialOrbifoldDatum MonoidalCategory RibbonGraphB

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- At a tetrahedron of sign `ε` whose faces have the colours `x`, some of them missing, the coupon
`f` is the coupon `g` with the missing colours drawn as the unit. -/
def IsUnitFilling (ε : ℤˣ) (x : Fin 4 → Option V) (f g : Arrow V) : Prop :=
  let X (i : Fin 4) := (x i).getD (𝟙_ V)
  let meet (i j i' j' : Fin 4) : Prop := ∃ f₀ : X i ⊗ X j ⟶ X i' ⊗ X j', g = Arrow.mk f₀ ∧
    f = Arrow.mk ((mergeUnits (x i) (x j)).inv ≫ f₀ ≫ (mergeUnits (x i') (x j')).hom)
  if ε = 1 then meet 2 0 1 3 else meet 1 3 2 0

/-- Every coupon that fits to the colours that there are can be filled. -/
theorem exists_isUnitFilling (ε : ℤˣ) (x : Fin 4 → Option V)
    (f : tensorList ((legFaces ε false).filterMap x) ⟶ tensorList ((legFaces ε true).filterMap x)) :
    ∃ g : tensorList ((legFaces ε false).map fun i => (x i).getD (𝟙_ V)) ⟶
        tensorList ((legFaces ε true).map fun i => (x i).getD (𝟙_ V)),
      IsUnitFilling ε x (Arrow.mk f) (Arrow.mk g) := by
  have hlist : ∀ i j : Fin 4, (x i).toList ++ (x j).toList = [i, j].filterMap x := fun i j => by
    cases hi : x i <;> cases hj : x j <;> simp [hi, hj]
  have key : ∀ {i j i' j' : Fin 4} (f : tensorList ([i, j].filterMap x) ⟶
      tensorList ([i', j'].filterMap x)), ∃ f₀ : (x i).getD (𝟙_ _) ⊗ (x j).getD (𝟙_ _) ⟶
        (x i').getD (𝟙_ _) ⊗ (x j').getD (𝟙_ _), Arrow.mk f =
          Arrow.mk ((mergeUnits (x i) (x j)).inv ≫ f₀ ≫ (mergeUnits (x i') (x j')).hom) := by
    intro i j i' j' f
    refine ⟨(mergeUnits (x i) (x j)).hom ≫ eqToHom (congrArg tensorList (hlist i j)) ≫ f ≫
      eqToHom (congrArg tensorList (hlist i' j')).symm ≫ (mergeUnits (x i') (x j')).inv, ?_⟩
    simp
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨f₀, hf⟩ := key (i := 2) (j := 0) (i' := 1) (j' := 3) f
    exact ⟨f₀, f₀, rfl, hf⟩
  · obtain ⟨f₀, hf⟩ := key (i := 1) (j := 3) (i' := 2) (j' := 0) f
    exact ⟨f₀, f₀, rfl, hf⟩

end FurtherTheorems.GeneralisedOrbifolds

end

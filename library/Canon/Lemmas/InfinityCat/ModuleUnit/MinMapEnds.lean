import Canon.Lemmas.InfinityCat.ModuleUnit.NerveCube

/-!
# The minimum on the interval at the ends

## Main results

* `InfinityCat.lift_zero_minMap`, `InfinityCat.lift_one_minMap`, `InfinityCat.lift_minMap_one`,
  `InfinityCat.lift_minMap_zero`: the minimum with an end of the interval.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The minimum with the start of the interval. -/
theorem lift_zero_minMap {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f ≫ minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => min_eq_left (Fin.zero_le _))))

/-- The minimum with the end of the interval, on the left. -/
theorem lift_one_minMap {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) f ≫ minMap = f :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => min_eq_right (Fin.le_last _))))

/-- The minimum with the end of the interval, on the right. -/
theorem lift_minMap_one {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ minMap = f :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => min_eq_left (Fin.le_last _))))

/-- The minimum with the start of the interval, on the right. -/
theorem lift_minMap_zero {X : SSet.{u}} (f : X ⟶ Δ[1]) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => min_eq_right (Fin.zero_le _))))

end InfinityCat

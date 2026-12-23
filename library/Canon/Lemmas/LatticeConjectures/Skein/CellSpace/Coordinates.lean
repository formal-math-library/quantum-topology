import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing

/-!
# Points of the cellulated space

The cellulated space is glued from the tetrahedra of the flags by their four changes, so two
points are equal exactly when they have the same coordinates and their flags are joined by
changes of entries with coordinate zero; and it is compact Hausdorff.

## Main results

* `LatticeConjectures.PlaquetteCurves.toCellulatedSpace_eq_iff`: equality of points.
* `LatticeConjectures.PlaquetteCurves.compactSpace_cellulatedSpace`,
  `LatticeConjectures.PlaquetteCurves.t2Space_cellulatedSpace`: compact and Hausdorff.
-/

namespace LatticeConjectures.PlaquetteCurves

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- Two points are equal exactly when their coordinates agree and their flags are joined by
changes of entries with coordinate zero. -/
theorem toCellulatedSpace_eq_iff (f g : L.Flag) (t u : stdSimplex ℝ (Fin 4)) :
    L.toCellulatedSpace f t = L.toCellulatedSpace g u ↔
      t = u ∧ SimplexGluing.changeSetoid L.change {i | (t : Fin 4 → ℝ) i = 0} f g :=
  SimplexGluing.mk_eq_iff L.change f g t u

/-- The cellulated space is compact. -/
instance compactSpace_cellulatedSpace : CompactSpace L.cellulatedSpace :=
  SimplexGluing.compactSpace_space L.change

/-- The cellulated space is Hausdorff. -/
instance t2Space_cellulatedSpace : T2Space L.cellulatedSpace :=
  SimplexGluing.t2Space_space L.change

end LatticeConjectures.PlaquetteCurves

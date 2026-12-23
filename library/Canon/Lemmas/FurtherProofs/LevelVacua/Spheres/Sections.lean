/-
The dimensions of the covariantly constant sections on spheres.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Spheres.Vacua
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Equiv

/-!
# The sections of spheres with one or two marked points

Where evaluation at a curve is bijective the sections have the dimension of its vacua: it is
finite, and on spheres with one or two marked points it is the one the modular functor asks for.

## Main results

* `LevelVacua.finiteDimensional_sectionSpace`: the sections are finite dimensional.
* `LevelVacua.finrank_sectionSpace_sphere_one`: MF4 for the sections.
* `LevelVacua.finrank_sectionSpace_sphere_two`: MF5 for the sections.
-/

noncomputable section

open BordismB CFT Function Module FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold

namespace LevelVacua

variable {D : LevelData}

/-- Sections are finite dimensional where evaluation at a curve is bijective. -/
theorem finiteDimensional_sectionSpace {X : MarkedSurface.Labeled D.Label} {m : ℕ}
    (c : PointedCurve X.toMarkedSurface m) (hev : Bijective (vacuumValue D X.label c)) :
    FiniteDimensional ℂ (sectionSpace X) := by
  have := finiteDimensional_vacua (D := D) c X.label
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ hev).symm

variable {P : Finset (ClosedOrientedManifold.sphere 2).carrier}
  {r : ∀ x : P, Module.RaySpace
    (TangentSpace (𝓡 2) (x : (ClosedOrientedManifold.sphere 2).carrier))}
  (l : P → D.Label) {m : ℕ} (c : PointedCurve (MarkedSurface.markedSphere P r) m)
  (hev : Bijective (vacuumValue D
    (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l).label c))

include hev

/-- **MF4 for the sections**: on the sphere with one marked point they form a line when its
label is `0` and vanish otherwise. -/
theorem finrank_sectionSpace_sphere_one (x : P) (hx : ∀ z : P, z = x) :
    (l x = LabelSet.one → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.one → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 0) := by
  rw [(LinearEquiv.ofBijective _ hev).finrank_eq]
  exact finrank_vacua_markedSphere_one D l x hx c

/-- **MF5 for the sections**: on the sphere with two marked points they form a line when the
labels are dual and vanish otherwise. -/
theorem finrank_sectionSpace_sphere_two (x y : P) (hxy : x ≠ y) (h : ∀ z : P, z = x ∨ z = y) :
    (l x = LabelSet.dual (l y) → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 1) ∧
      (l x ≠ LabelSet.dual (l y) → finrank ℂ
        (sectionSpace (MarkedSurface.Labeled.mk (MarkedSurface.markedSphere P r) l)) = 0) := by
  rw [(LinearEquiv.ofBijective _ hev).finrank_eq]
  exact finrank_vacua_markedSphere_two D l x y hxy h c

end LevelVacua

end

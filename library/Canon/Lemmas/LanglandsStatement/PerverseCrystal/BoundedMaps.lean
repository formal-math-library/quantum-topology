import Canon.Lemmas.DerivedGeometry.DGModule.ModuleOrthogonal
import Canon.Lemmas.DerivedGeometry.SheafSuspensions
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Spaces of maps between modules with bounded homology

Over a semifree algebra let `M` be a module without homology in degrees below `a` and `N` one
without homology from degree `a` on.  Then the space of maps from `M` to `N` is contractible.

See more: Lurie, *Higher algebra*, Proposition 7.1.1.13.

## Main results

* `DerivedGeometry.subsingleton_hoHom_of_bounds`: there is one class of maps.
* `DerivedGeometry.arrowsFill_of_bounds`: spheres of maps fill.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {a : ℤ} {x y : (moduleCategory R) _⦋0⦌}

/-- There is at most one map in the homotopy category from a module without homology below degree
`a` to one without homology from degree `a` on. -/
theorem subsingleton_hoHom_of_bounds
    (hx : ∀ i, ∀ m < a,
      ((tupleOf ((moduleCategoryIncl R).app _ x)).obj i).toDGModule.HomologyVanishes m)
    (hy : ∀ i, ∀ m, a ≤ m →
      ((tupleOf ((moduleCategoryIncl R).app _ y)).obj i).toDGModule.HomologyVanishes m) :
    Subsingleton (hoObj x ⟶ hoObj y) := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject y
  have hC := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  obtain ⟨e⟩ := SatakeTheory.StableHomotopy.nonempty_shift_iso hC
    (FurtherNotions.PerfectModules.isShift_shift M (-a))
  obtain ⟨e'⟩ := SatakeTheory.StableHomotopy.nonempty_shift_iso hC
    (FurtherNotions.PerfectModules.isShift_shift N (-a))
  have h : Subsingleton (hoObj (moduleObject R (M.shift (-a))) ⟶
      hoObj (moduleObject R (N.shift (-a)))) :=
    subsingleton_hoHom_of_homologyVanishes
      (fun _ i hi => (SatakeTheory.Tori.homologyVanishes_shiftModule_iff (-a) i).2
        (hx (⟨0, Nat.one_pos⟩ : Fin 1) _ (by omega)))
      fun _ i hi => (SatakeTheory.Tori.homologyVanishes_shiftModule_iff (-a) i).2
        (hy (⟨0, Nat.one_pos⟩ : Fin 1) _ (by omega))
  exact ⟨fun f g => (shiftFunctor (SatakeTheory.StableHomotopy hC) (-a)).map_injective
    ((e.homCongr e').injective (h.elim _ _))⟩

/-- **The space of maps** from a module without homology below degree `a` to one without homology
from degree `a` on **is contractible**: its spheres fill. -/
theorem arrowsFill_of_bounds
    (hx : ∀ i, ∀ m < a,
      ((tupleOf ((moduleCategoryIncl R).app _ x)).obj i).toDGModule.HomologyVanishes m)
    (hy : ∀ i, ∀ m, a ≤ m →
      ((tupleOf ((moduleCategoryIncl R).app _ y)).obj i).toDGModule.HomologyVanishes m) (n : ℕ) :
    ArrowsFill x y n := by
  have hC := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R
  refine arrowsFill_of_orthogonal hC (N := {y | ∀ i, ∀ m, a ≤ m →
    ((tupleOf ((moduleCategoryIncl R).app _ y)).obj i).toDGModule.HomologyVanishes m})
    (fun y hy w hw => ?_) (exists_isSuspension_to hC)
    (fun y hy => subsingleton_hoHom_of_bounds hx hy) hy n
  exact fun i m hm => (SheafSuspensions.homologyVanishes_iff_of_isSuspension hw m).1
    (fun i => hy i _ (by omega)) i

end DerivedGeometry

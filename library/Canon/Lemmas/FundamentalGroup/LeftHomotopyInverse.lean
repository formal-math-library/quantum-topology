/-
Maps with a left inverse up to homotopy.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Maps with a left inverse up to homotopy

A map with a left inverse up to homotopy is injective on fundamental groups, and its source is
path connected when its target is.

## Main results

* `FundamentalGroup.map_injective_of_homotopic_id`.
* `FundamentalGroup.isFreeGroup_of_homotopic_id`.
* `pathConnectedSpace_of_homotopic_id`.
-/

open CategoryTheory

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {g : C(Y, X)}

namespace FundamentalGroup

/-- A map with a left inverse up to homotopy is injective on fundamental groups. -/
theorem map_injective_of_homotopic_id (h : (g.comp f).Homotopic (ContinuousMap.id X)) (x : X) :
    Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨H⟩ := h
  have hiso : 𝟭 (FundamentalGroupoid X) ≅ FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g := by
    simpa only [FundamentalGroupoid.map_id, FundamentalGroupoid.map_comp]
      using (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)).symm
  have := Functor.Faithful.of_iso hiso
  have := Functor.Faithful.of_comp (FundamentalGroupoid.map f) (FundamentalGroupoid.map g)
  exact fun p q hpq => (FundamentalGroupoid.map f).map_injective hpq

/-- A space with a map to `Y` that has a left inverse up to homotopy has free fundamental groups
when those of `Y` are free. -/
theorem isFreeGroup_of_homotopic_id (h : (g.comp f).Homotopic (ContinuousMap.id X))
    (hY : ∀ y : Y, IsFreeGroup (FundamentalGroup Y y)) (x : X) :
    IsFreeGroup (FundamentalGroup X x) :=
  have := hY (f x)
  IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (map_injective_of_homotopic_id h x)).symm

end FundamentalGroup

/-- A space with a map to a path connected space that has a left inverse up to homotopy is path
connected. -/
theorem pathConnectedSpace_of_homotopic_id (h : (g.comp f).Homotopic (ContinuousMap.id X))
    [PathConnectedSpace Y] : PathConnectedSpace X := by
  obtain ⟨H⟩ := h
  have hj : ∀ x, Joined (g (f x)) x := fun x =>
    ⟨(H.evalAt x).cast (by simp) (by simp)⟩
  exact ⟨(PathConnectedSpace.nonempty (X := Y)).map g, fun x y =>
    ((hj x).symm.trans (((PathConnectedSpace.joined (f x) (f y)).somePath.map g.continuous
      : Path _ _) |> Nonempty.intro)).trans (hj y)⟩

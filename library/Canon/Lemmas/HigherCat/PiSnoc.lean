import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# A power with one more factor

The power of a simplicial set `Y` with `m + 1` factors is the product of the power with `m`
factors and `Y`: the map that keeps the first `m` coordinates and the last one is an
isomorphism.

## Main results

* `HigherCat.isIso_lift_pi_lift_castSucc_π_last`: the comparison map is an isomorphism.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-- The map from the power of a simplicial set `Y` with `m + 1` factors to the product of its
power with `m` factors and `Y`, which keeps the first `m` coordinates and the last coordinate,
is an isomorphism. -/
theorem isIso_lift_pi_lift_castSucc_π_last (Y : SSet.{u}) (m : ℕ) :
    IsIso (lift (Pi.lift fun i : Fin m => Pi.π (fun _ : Fin (m + 1) => Y) i.castSucc)
      (Pi.π (fun _ : Fin (m + 1) => Y) (Fin.last m))) := by
  refine ⟨Pi.lift (Fin.lastCases (snd _ _) fun i => fst _ _ ≫ Pi.π _ i), ?_, ?_⟩
  · refine Limits.Pi.hom_ext _ _ fun j => ?_
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    · simp

end HigherCat

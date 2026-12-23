/-
The parts between two links of the orbifold of all changes of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# Maps between the links of a cube

The links of a cube lie in the surface of all their changes along graphs.  The part of the surface
between two of these graphs induces a map of the homology of the links, up to a sign.

## Main definitions

* `FurtherProofs.SingularCube.SaddleCube.Realization.neck R v`: the neck along the graph of the
  link `v`.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsEdge R v w g`: the part between the links
  `v` and `w` induces the map `g`, up to a sign.
-/

open Metric Set Manifold
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot.Join Orbifold

variable {N m : ℕ} {X : SaddleCube N}

namespace SaddleCube.Realization

/-- The neck along the graph of the link `v`. -/
def neck (R : X.Realization m) (v : Fin N → Fin (m + 1)) :
    OpenPartialHomeomorph (ℝ × (R.slice (pictures v)).Space)
      (ConeManifold (R.equations.surface X.isSaddleCube m)) :=
  graphNeck (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.homeo (pictures v))
    (R.graph v : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ℝ)) one_half_pos

/-- The map `g` or `-g` is induced by the part of the surface of all changes between the links `v`
and `w`. -/
def IsEdge (R : X.Realization m) (v w : Fin N → Fin (m + 1))
    (g : (R.slice (pictures v)).homology →+ (R.slice (pictures w)).homology) : Prop :=
  ∃ Z : Bordism (fun _ : Unit => R.slice (pictures v)) fun _ : Unit => R.slice (pictures w),
    Z.IsSurface R.ground (between (M := ConeManifold (R.equations.surface X.isSaddleCube m))
      (Homeomorph.refl (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (R.graph v) (R.graph w))
      (fun _ => R.neck v) (fun _ => R.neck w) ∧ Z.IsMap g

/-- The slice of a link of the small cube. -/
abbrev vertex (R : X.Realization 5) (v : Fin N → Fin 3) : FloerSlice := R.slice (pictures (embed v))

end SaddleCube.Realization

/-- The pictures of a link of the small cube. -/
theorem pictures_embed (v : Fin N → Fin 3) : pictures (embed v) = v :=
  funext fun i => Fin.cast_val_eq_self (v i)

end FurtherProofs.SingularCube

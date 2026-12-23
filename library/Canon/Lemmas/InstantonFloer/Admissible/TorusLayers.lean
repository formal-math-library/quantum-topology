/-
Parallel coordinate tori in the flat three-torus.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.Lemmas.InstantonFloer.Admissible.TorusValues
import Canon.Lemmas.Manifold.TorusDuality

/-!
# Coordinate tori in the three-torus

The tori in the flat three-torus on which an integral multiple of a coordinate is an integer are the
fibre over `1` of a character.  The dual one-form is that multiple of the differential of the
coordinate.

## Main definition

* `InstantonFloer.Admissible.TorusModel.layers`: the surface which consists of these tori.

## Main result

* `InstantonFloer.Admissible.TorusModel.dualForm_layers`: its dual form.
-/

open scoped Manifold ContDiff
open Manifold.FlatTorus (proj torusPhase)

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- The angular form of a character of one coordinate. -/
theorem angularForm_torusPhase_single (l : Fin 3) (k : ℤ) :
    Manifold.angularForm (𝓡 3) (torusPhase (Pi.single l k)) = coordForm l k := by
  refine Manifold.FlatTorus.pullback_injective (funext fun z => ?_)
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext_alternating fun v _ => ?_)
  have hv : (fun i => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (v i)) =
      ![EuclideanSpace.single (v 0) (1 : ℝ)] := funext fun i => by
    rw [Subsingleton.elim i 0]
    simp
  rw [hv]
  refine (Manifold.FlatTorus.angularForm_torusPhase_apply_single _ z (v 0)).trans ?_
  show _ = (k : ℝ) * (EuclideanSpace.single (v 0) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) l
  simp [Pi.single_apply, eq_comm]

/-- The tori on which `k` times the coordinate `l` is an integer; they are oriented by the sign of
`k`. -/
def layers (l : Fin 3) (k : ℤ) (hk : k ≠ 0) : FibreSurface (𝓡 3) Torus :=
  .ofMap (θ := torusPhase (Pi.single l k))
    (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _ |>.2
      (Manifold.FlatTorus.contDiff_torusPhase _))
    (Manifold.FlatTorus.norm_torusPhase _) fun p _ h => hk (by
      rw [angularForm_torusPhase_single] at h
      have h1 : (k : ℝ) * (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) l = 0 :=
        congrArg (fun η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ =>
          η fun _ => EuclideanSpace.single l 1) h
      simpa using h1)

/-- Their dual form. -/
theorem dualForm_layers (l : Fin 3) (k : ℤ) (hk : k ≠ 0) :
    (layers l k hk).dualForm = coordForm l k :=
  angularForm_torusPhase_single l k

end InstantonFloer.Admissible.TorusModel

/-
The dimension of the space of the sphere with three points on a meridian.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Surfaces
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Surfaces

/-!
# The sphere with three points on a meridian

The space of the sphere marked at its poles and at one point of a meridian.

## Main result

* `LevelVacua.finrank_meridianLabeled`: its dimension.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Manifold
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

namespace LevelVacua

variable {Λ : Type}

/-- The label of the north pole. -/
theorem meridianLabeled_north (M : Finset ℝ) (x : Λ) (f : ℝ → Λ) (y : Λ) :
    (meridianLabeled M x f y).label (northPoint 0 _ _) = x := by
  classical exact if_pos rfl

/-- The label of the south pole. -/
theorem meridianLabeled_south (M : Finset ℝ) (x : Λ) (f : ℝ → Λ) (y : Λ) :
    (meridianLabeled M x f y).label (southPoint 0 _ _) = y := by
  classical exact (if_neg fun h => north_ne_south (congrArg Subtype.val h).symm).trans (if_pos rfl)

/-- The label of the other points when it is one. -/
theorem meridianLabeled_of_ne (M : Finset ℝ) (x a y : Λ) {p : (meridianSphere M).points}
    (h : p ≠ northPoint 0 _ _) (h' : p ≠ southPoint 0 _ _) :
    (meridianLabeled M x (fun _ => a) y).label p = a := by
  classical exact (if_neg h).trans (if_neg h')

variable [LabelSet Λ] [Fintype Λ] (V : BordismB.ModularFunctor Λ)

/-- **The dimension of the space of the sphere with three points.** -/
theorem finrank_meridianLabeled (x a y : Λ) :
    Module.finrank ℂ (V.obj (meridianLabeled {1 / 2} x (fun _ => a) y)) =
      sphereRank V ![x, y, a] := by
  classical
  have hS : Surface.IsOfType (meridianSphere {1 / 2}).surface.carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  have hc : (circleTorus {1 / 2}).points.card = 1 :=
    (congrArg Finset.card (Finset.image_singleton
      (fun t : ℝ => FlatTorus.proj !₂[t, 1 / 2]) _)).trans (Finset.card_singleton _)
  obtain ⟨e, h0, h1, -⟩ := exists_numbering_of_glueing
    (circleGlueing {1 / 2} fun t ht => by rw [Finset.mem_singleton.1 ht]; norm_num)
    ((circleTorus {1 / 2}).points.equivFinOfCardEq hc).symm
  refine (finrank_obj_of_isOfType V hS e (meridianLabeled {1 / 2} x (fun _ => a) y).label).trans ?_
  rw [pow_zero, one_mul, ← sphereRank_eq_prod]
  refine congrArg (sphereRank V) (funext fun j => ?_)
  fin_cases j
  · exact (congrArg _ h0).trans (meridianLabeled_north _ x (fun _ => a) y)
  · exact (congrArg _ h1).trans (meridianLabeled_south _ x (fun _ => a) y)
  · refine meridianLabeled_of_ne _ x a y (fun h => ?_) fun h => ?_
    · exact absurd (e.injective (h.trans h0.symm)) (by decide)
    · exact absurd (e.injective (h.trans h1.symm)) (by decide)

end LevelVacua

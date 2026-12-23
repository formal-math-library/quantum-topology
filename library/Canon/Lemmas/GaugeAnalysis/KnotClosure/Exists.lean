/-
Every knot of the 3-sphere has a closure of genus one with a capped Seifert surface.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Capping
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Exterior
import Canon.Manifold.Orientation.Sphere
import Canon.Sutured.KnotClosure

/-!
# Closures of knot exteriors exist

The closure of the exterior of an oriented tube by an annulus caps the Seifert surface of a
Seifert map.

## Main results

* `GaugeAnalysis.KnotClosure.exists_knotClosure`: a knot closure of genus one of every knot, in which
  the two edges of each meridional annulus go to one curve.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- **Every knot of the 3-sphere has a closure of its exterior with a capped Seifert surface,
with an annulus as auxiliary surface, of genus one, in which the two edges of each meridional
annulus go to one curve.** -/
theorem exists_knotClosure
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C : Sutured.KnotClosure K,
      C.closure.genus = 1 ∧ C.closure.genusT = 0 ∧
        ∀ i z, C.closure.inclM (C.sutures.collar i (z, 1)) =
          C.closure.inclM (C.sutures.collar i (z, -1)) := by
  obtain ⟨F, T, δ, θ, hT, hF, hδ, hδ1, hθ, hθn, hθF, hθd, hθT⟩ := exists_seifertMap K
  obtain ⟨oY, hY⟩ := exists_orientation T (Manifold.sphereOrientation 3)
  refine ⟨{ M := Shell T
            orientationM := shellOrientation T (Manifold.sphereOrientation 3)
            sutures := meridianSutures T (Manifold.sphereOrientation 3) hT
            inclusion := Shell.val
            Y := Closed T
            orientation := oY
            closure := annulusClosure hT hY
            seifertSurface := F
            cappedDual := cappedFun T θ (collapse δ)
            isKnotExterior := isKnotExterior_meridianSutures hT
            genus_pos := by rw [genus_annulusClosure]; exact one_pos
            hasNonseparatingCurve := hasNonseparatingCurve_annulusClosure hT hY
            isSeifertCapping :=
              isSeifertCapping_cappedFun hT hY hF hδ hδ1 hθ hθn hθF hθd hθT },
          genus_annulusClosure hT hY, rfl,
          fun i z => ((inclT_edge i z ⟨1, by norm_num⟩).symm.trans ?_).trans
            (inclT_edge i z ⟨-1, by norm_num⟩)⟩
  exact congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint _ _)
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)))

end GaugeAnalysis.KnotClosure

end

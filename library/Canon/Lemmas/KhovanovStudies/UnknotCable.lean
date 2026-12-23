/-
The framed cables of the exponential tube of the round unknot and their plane diagrams.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.BarNatan.PlaneRecord
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.FoamCategories.Kirby.UnknotTube

/-!
# The cables of the round unknot

The parallels of the exponential tube of the round unknot at real disc coordinates are concentric
round circles of the horizontal plane, and the vector `I` of the disc is carried to the vertical
unit vector.  So a framed cable along this tube is the vertically framed mirror image of a link
whose vertical projection consists of disjoint circles, and is shown by a record without
crossings.

## Main results

* `FoamCat.KirbyColour.HandledUnknot.isVerticalMirror_framedCable`.
* `FoamCat.KirbyColour.HandledUnknot.exists_isPlaneRecord_framedCable`.
-/

open scoped Manifold ContDiff
open BarNatan Knot
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour.HandledUnknot

variable (m : Fin 1 → ℕ)

/-- The parallels of the exponential tube lie in the horizontal plane. -/
theorem alternatingCable_apply_two (i : Fin (Fintype.card (Parallel m))) (t : ℝ) :
    alternatingCable unknotTube m i t 2 = 0 := by
  simp [alternatingCable, parallelCurve, unknotTube, ExpTube.tubeFun]

/-- The mirror fixes the cables of the exponential tube. -/
theorem mirror_alternatingCable :
    (alternatingCable unknotTube m).mirror = alternatingCable unknotTube m := by
  refine Link.ext fun i t => ?_
  show mirrorMap (alternatingCable unknotTube m i t) = _
  rw [mirrorMap_apply]
  have h := alternatingCable_apply_two m i t
  ext j
  fin_cases j <;> simp_all

/-- The disc vector `I` along a parallel of the tube, carried to the sphere, is the image of the
vertical unit vector. -/
theorem parallelField_toSphere_unknotTube (r : ℝ) (a : Fin 1) (t : ℝ) :
    unknotTube.toSphere.parallelField (r : ℂ) Complex.I a t =
      tangentMap (𝓡 3) (𝓡 3) stereoInv
        ⟨unknotTube a (t, (r : ℂ)), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := by
  show tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (stereoInv ∘ unknotTube a)
    ⟨(t, (r : ℂ)), ((0 : ℝ), Complex.I)⟩ = _
  rw [tangentMap_comp_at _ (contMDiff_stereoInv.mdifferentiableAt (by simp))
    (((unknotTube.contMDiff a).mdifferentiable (by simp)) _)]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ExpTube.tubeFun (t, (r : ℂ))
    ((0 : ℝ), Complex.I) = _
  rw [Tube.mfderiv_eq_fderiv_of_euclidean]
  show fderiv ℝ ExpTube.tubeFun (t, (r : ℂ)) ((0 : ℝ), Complex.I) =
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  rw [ExpTube.fderiv_tubeFun_apply]
  ext j
  fin_cases j <;> simp

/-- **The framed cables of the round unknot.**  The framed cable along the exponential tube is the
mirror image, framed vertically, of the cable of concentric circles in the horizontal plane. -/
theorem isVerticalMirror_framedCable :
    Lasagna.IsVerticalMirror (framedCable unknotTube m) (alternatingCable unknotTube m) := by
  have hf : ∀ i t, unknotTube.toSphere.parallelField
      (copyRadius ((Fintype.equivFin (Parallel m)).symm i).2) Complex.I
      ((Fintype.equivFin (Parallel m)).symm i).1
      (parallelSign ((Fintype.equivFin (Parallel m)).symm i).2 * t) =
      tangentMap (𝓡 3) (𝓡 3) stereoInv ⟨alternatingCable unknotTube m i t,
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ := fun i t => by
    rw [parallelField_toSphere_unknotTube]
    rfl
  rw [Lasagna.IsVerticalMirror, mirror_alternatingCable]
  refine ⟨rfl, ?_⟩
  simp only [framedCable, hf]

/-- Given some record `X` without crossings with as many loops as there are parallels, the framed
cable along the exponential tube is the vertically framed mirror image of the link of a frame shown
by such a record. -/
theorem exists_isPlaneRecord_framedCable (X : OrientedTangleDiagram [])
    (hn : X.numCrossings = 0) (hl : X.arcs.loops = Fintype.card (Parallel m)) :
    ∃ (D : OrientedTangleDiagram []) (F : Frame D.toCode),
      D.numCrossings = 0 ∧ D.arcs.loops = Fintype.card (Parallel m) ∧ D.IsPlaneRecord F ∧
        Lasagna.IsVerticalMirror (framedCable unknotTube m) F.link := by
  have h2 := alternatingCable_apply_two m
  let P := Diagram.PlaneDiagram.ofLinkInjective (alternatingCable unknotTube m)
    (Knot.vertProj_deriv_ne_zero_of_flat _ h2) (Knot.sameParam_of_vertProj_eq_of_flat _ h2)
  obtain ⟨c, p, hm⟩ := Diagram.PD.presents_of_numCrossings_eq_zero X.toCode.1 X.toCode.2
    P hn hl (Diagram.PlaneDiagram.crossings_ofLinkInjective _ _ _)
  let F : Frame X.toCode := ⟨_, alternatingCable unknotTube m, P,
    Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _ _ _, c, p, hm,
    (finCongr hm.2.2.2.2.2.2).trans (Finite.equivFin _).symm⟩
  exact ⟨X.ofFrame F, X.frameOfFrame F, hn, hl, OrientedTangleDiagram.isPlaneRecord_ofFrame _ _,
    isVerticalMirror_framedCable m⟩

end FoamCat.KirbyColour.HandledUnknot

end

/-
Flat connections on the product of the plane without two points and a double torus are trivial.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.LabelCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PlaneCover

/-!
# Flat connections on the product of a pair of pants and a surface

The covering of the product of the plane without two points and a surface is covered by the product
of the coverings of the factors.  So a twisted connection which is flat before some time is trivial
there as a connection of rotations.

## Main results

* `FurtherProofs.PropertyP.exists_isTrivialisation_pants`
* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_isTrivialisation`
-/

open scoped ContDiff Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ} {u : Fin 3 → (x : R) → TangentSpace 𝓘(ℝ, ℂ) x}
  {A : Fin 4 → (pantsRoots α).Cover → ℍ[ℝ]} {r : ℝ}

/-- **Flat connections are trivial** as connections of rotations before any time, if the covering of
the surface is connected. -/
theorem exists_isTrivialisation_pants [PathConnectedSpace (circleRoots α).Cover]
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hflat : ∀ x, pantsTime ((pantsRoots α).proj x).proj.1 < r → ∀ i j, curvature
      (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_pantsProductFrame hn))
        A i j x = 0) :
    ∃ T, IsTrivialisation (𝓡 4)
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist A
        {x | pantsTime ((pantsRoots α).proj x).proj.1 < r} T := by
  rcases lt_or_ge (-1) r with hr | hr
  · have := pathConnectedSpace_planeRoots hr
    have hF : IsProductCover (Fin 2 → ℤˣ) _
        {x : (pantsRoots α).Cover | pantsTime ((pantsRoots α).proj x).proj.1 < r} :=
      RootData.isProductCover_restrictMap (W := pants) (V := R) (a := pantsRoots α)
        (b := planeRoots) (c := circleRoots α) (fun i w => rfl)
        (isOpen_lt contMDiff_pantsTime.continuous (continuous_const (y := r)))
    exact hF.exists_isTrivialisation (RootData.isTwist _ _) hA hflat (a := ![1, -1]) (b := ![-1, 1])
      (by simp [pairTwist, unitJ_mul_unitI])
  · have h : ∀ x, ¬ pantsTime ((pantsRoots α).proj x).proj.1 < r := fun x =>
      (hr.trans (neg_one_le_pantsTime _)).not_gt
    exact ⟨0, fun x hx => (h x hx).elim, fun x hx => (h x hx).elim, fun _ x hx => (h x hx).elim,
      fun _ x hx => (h x hx).elim⟩

variable {up low : ℂ → R}

/-- **Flat connections over a double torus are trivial** as connections of rotations before any
time. -/
theorem IsFramedDoubleTorus.exists_isTrivialisation (h : IsFramedDoubleTorus up low α n u)
    (hA : IsConnection (𝓡 4) pairTwist A)
    (hflat : ∀ x, pantsTime ((pantsRoots α).proj x).proj.1 < r → ∀ i j, curvature
      (RootData.isLocalFrameOn_liftFrame
        (isLocalFrameOn_pantsProductFrame h.isStableFrame)) A i j x = 0) :
    ∃ T, IsTrivialisation (𝓡 4)
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist A
        {x | pantsTime ((pantsRoots α).proj x).proj.1 < r} T :=
  have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
  exists_isTrivialisation_pants h.isStableFrame hA hflat

end FurtherProofs.PropertyP

/-
The orientation of a thickened circle is decided by that of its boundary.
-/
import Canon.Bordism.Domain
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Bordism.StableInvariance.Domain
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.OrientedBoundaryReverse
import Canon.Lemmas.Manifold.OutwardMap

/-!
# The orientation of `D³ × S¹`

The orientation of `S² × S¹` as the boundary of `D³ × S¹`, outward normal first, is the product
of the orientations of the two spheres when `D³ × S¹` has the product orientation.  So the
opposite orientation of `D³ × S¹` is that of no bordism to `S² × S¹` so oriented: the convention
of `IsThickenedCircle` is not a free choice.

## Main results

* `HandleCalculus.false_of_isDomain_neg_thickenedCircle`
-/

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff
open BordismB (ClosedOrientedManifold IsDomain)

noncomputable section

namespace HandleCalculus

variable {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
  {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle}

/-- No bordism to `S² × S¹`, oriented as the product, is `D³ × S¹` with the orientation opposite
to the product. -/
theorem false_of_isDomain_neg_thickenedCircle
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    (hι : IsDomain (I := (𝓡 3).prod (𝓡 1))
      (-(Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) W ι)
    (hr : range ι = Metric.closedBall 0 1 ×ˢ univ)
    (hout : ∀ y, ι (W.outEnd y) = (((e y).1 : EuclideanSpace ℝ (Fin 3)), (e y).2)) : False := by
  obtain ⟨V, κ, hki, hks, hku, hko, hkr, hkout⟩ := BordismB.exists_thickenedCircle
  obtain ⟨hi, hs, -, ho⟩ := hι
  let e₀ := BordismB.SphereCircle.prod
  let d : Y.carrier → BordismB.SphereCircle.manifold.carrier := e₀.symm ∘ e
  have hd : ContMDiff (𝓡 3) (𝓡 3) ∞ d := e₀.symm.contMDiff.comp e.contMDiff
  choose g hg using fun w : W.carrier =>
    ((hr.trans hkr.symm) ▸ mem_range_self w : ι w ∈ range κ)
  have hgs : ContMDiff (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ g := fun w =>
    hku (𝓡∂ (3 + 1)) g w (by rw [show κ ∘ g = ι from funext hg]; exact hs w)
  have hκ := Manifold.Orientation.preserves_iff_forall_preservesAt.1 hko
  have hgo : W.orientation.Preserves (-V.orientation) g :=
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun w => by
      refine Manifold.Orientation.PreservesAt.of_comp_left (hκ (g w)).neg_neg ?_
        (hks.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))
      rw [show κ ∘ g = ι from funext hg]
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.1 ho w
  have hcomm : g ∘ W.outEnd = V.outEnd ∘ d := funext fun y => hki ((hg _).trans ((hout y).trans
    ((hkout (d y)).trans (by simp [d, e₀])).symm))
  have : IsEmpty (𝟙_ (ClosedOrientedManifold 3)).carrier :=
    ⟨fun x => isEmptyElim (show (ClosedOrientedManifold.empty 3).carrier from x)⟩
  have hdo : Y.orientation.Preserves (-BordismB.SphereCircle.manifold.orientation) d :=
    W.isBoundary_outEnd.preserves_of_comp V.isBoundary_outEnd.reverse
      (hgs.mdifferentiable (by simp)) hgo (hd.mdifferentiable (by simp)) hcomm
  let y : Y.carrier := e.symm (⟨EuclideanSpace.single 0 1, by simp⟩, 1)
  have h₁ := Manifold.Orientation.preserves_iff_forall_preservesAt.1 he y
  have h₂ := ((Manifold.Orientation.preserves_iff_forall_preservesAt.1
    BordismB.SphereCircle.preserves_prod (d y)).neg_neg).comp
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hdo y)
      (e₀.contMDiff.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))
  rw [show e₀ ∘ d = e from funext fun y => e₀.apply_symm_apply (e y)] at h₂
  exact h₁.not_neg h₂

end HandleCalculus

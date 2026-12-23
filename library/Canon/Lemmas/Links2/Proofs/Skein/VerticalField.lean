/-
Vertically framed links of space and the blackboard framing.
-/
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# Vertically framed links and the blackboard framing

A framed link of `ℝ³` may be given by curves of period one in the tangent bundle of the manifold
`ℝ³`, or by curves of period `2π` in the vector space `ℝ³` with a vector field along them.  The two
descriptions are equivalent by the change of parameter `t ↦ 2πt`, and the framing of a link is
vertical at all its points in the one if and only if it is the blackboard framing in the other.

## Main results

* `Published2.Links.Skein.spaceLinkEquiv`: the equivalence of the two kinds of framed links.
* `Published2.Links.Skein.isVertical_iff_isBlackboard`: the two conditions on the framing agree.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Skein

open Canon.Skein.WritheForm

/-- Framed links of the manifold `ℝ³`, of period one, are the framed links of the vector space `ℝ³`
of period `2π` with any number of components, by the change of parameter `t ↦ 2πt`. -/
def spaceLinkEquiv : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ≃
    Σ n, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n where
  toFun L := ⟨L.numComponents, Knot.FramedLink.ofPeriodOneFramed (toSpatial L) (Equiv.refl _)⟩
  invFun K := K.2.toPeriodOneFramed.toFramedLink
  left_inv L := by
    have h (i t) : ((Knot.FramedLink.ofPeriodOneFramed (toSpatial L)
        (Equiv.refl _)).toPeriodOneFramed.toFramedLink).band i t = L.band i t := by
      show L.band i ((2 * π)⁻¹ * (2 * π * t)) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
    obtain ⟨n, b, hb⟩ := L
    exact (Canon.FramedLink.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun i => funext (h i))⟩
  right_inv := fun ⟨n, K⟩ =>
    congrArg (Sigma.mk n) K.ofPeriodOneFramed_toPeriodOneFramed

/-- **The framing of a link of space is vertical if and only if it is the blackboard framing.** -/
theorem isVertical_iff_isBlackboard (L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Canon.Skein.Closure.IsVertical L ↔ (spaceLinkEquiv L).2.IsBlackboard := by
  have key (i t) : L.band i t = Canon.Skein.Closure.lift (L.band i t).proj ↔
      ((L.band i t).2 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 :=
    ⟨fun h => congrArg (fun p : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
      (p.2 : EuclideanSpace ℝ (Fin 3))) h, fun h => Bundle.TotalSpace.ext rfl (heq_of_eq h)⟩
  refine forall_congr' fun i => ⟨fun h t => (key i _).1 (h ((2 * π)⁻¹ * t)), fun h t => ?_⟩
  have e : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
  have h' := h (2 * π * t)
  exact (key i t).2 (e ▸ h')

end Published2.Links.Skein

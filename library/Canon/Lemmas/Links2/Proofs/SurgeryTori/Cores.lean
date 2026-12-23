import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Links2.Proofs.Knot.OpenTubeFamily
import Canon.Lemmas.Links2.SurgeryTori.Tube
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreLink
import Canon.Published2.SurgeryTori.Meridian
import Canon.Published2.TubeFraming

/-!
# The cores of surgery tori

A surgery, as the proofs on skein algebras at roots of unity use it, contains disjoint solid tori in
Euclidean space. Their cores are the official core link, framed by the official framing of a tube,
and the circles around them are the official meridians. The proofs run the curves in unit time, the
official ones have period `2π`.

## Main results

* `Published2.Links.SurgeryTori.coreLink_eq`, `framedCoreLink_eq`: the links of the cores.
* `Published2.Links.SurgeryTori.meridianPath_apply`: the meridians of the cores.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurgeryTori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Canon.ManifoldOrientation (𝓡 3) M} (S : Canon.Skein.SurgeryCores o)

/-- The solid tori in space that belong to a surgery, with the angle as parameter of the core. -/
def tori (i : Fin S.n) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  S.T i (Circle.exp p.1, p.2)

/-- In unit time the parameter of the core is the angle divided by `2π`. -/
theorem coverTube_eq (i : Fin S.n) (t : ℝ) (w : ℂ) :
    S.coverTube i ((2 * π)⁻¹ * t, w) = tori S i (t, w) := by
  rw [S.coverTube_apply, mul_inv_cancel_left₀ (by positivity)]
  rfl

/-- The maps parametrize disjoint solid tori. -/
theorem isSolidTori : SurgeryTori.IsSolidTori (tori S) :=
  ⟨_, (OpenTubeFamily.tubeEquiv S.coreLink (Equiv.refl _)).symm ⟨_, S.isOpenTubeFamily⟩,
    funext₂ fun i p => coverTube_eq S i p.1 p.2⟩

/-- **The links of the cores agree**, for every surgery. -/
theorem coreLink_eq :
    Knot.Link.ofPeriodOne (n := S.n) S.coreLink (Equiv.refl _) =
      SurgeryTori.coreLink (isSolidTori S) :=
  Knot.Link.ext fun i t => coverTube_eq S i t 0

/-- **The framed links of the cores agree**, for every surgery. -/
theorem framedCoreLink_eq :
    Knot.FramedLink.ofPeriodOneFramed (n := S.n) S.framedCoreLink (Equiv.refl _) =
      TubeFraming.framedLink (SurgeryTori.tube (isSolidTori S)) := by
  refine Knot.FramedLink.ext' (fun i t => coverTube_eq S i t 0) fun i t => ?_
  have h : HasFDerivAt (tori S i) ((fderiv ℝ (S.coverTube i) ((2 * π)⁻¹ * t, 0)).comp
      (((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)))
      (t, 0) := by
    rw [show tori S i = fun p => S.coverTube i ((2 * π)⁻¹ * p.1, p.2) from
      funext fun p => (coverTube_eq S i p.1 p.2).symm]
    exact ((S.contDiff_coverTube i).differentiable (by simp) _).hasFDerivAt.comp (t, (0 : ℂ))
      ((hasFDerivAt_fst.const_mul _).prodMk hasFDerivAt_snd)
  change fderiv ℝ (S.coverTube i) ((2 * π)⁻¹ * t, 0) (0, 1) = fderiv ℝ (tori S i) (t, 0) (0, 1)
  rw [h.fderiv]
  simp

/-- **The meridians of the cores agree**, for every surgery: they run through the same points of
space. -/
theorem meridianPath_apply (i : Fin S.n) (s : unitInterval) :
    (S.meridianPath i s : EuclideanSpace ℝ (Fin 3)) =
      SurgeryTori.meridianPath (isSolidTori S) i s := by
  change S.coverTube i (0, Canon.unitPoint s) = tori S i (0, Complex.exp (2 * π * s * Complex.I))
  rw [← coverTube_eq, mul_zero, Canon.unitPoint, Circle.coe_exp]
  push_cast
  rfl

end Published2.Links.SurgeryTori

/-
The lasagna machine over a commutative ring: glue value (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.GlueValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Order
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.SphereCongr

/-!
# Over a commutative ring: glue value

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Reading.GlueValue`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.relabel_class`: parametrisations of one level that are seen alike have the same
  class of a class of the sphere.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- Parametrisations of one level that are seen alike have the same class of a class of the
sphere. -/
theorem SphereTheory.relabel_class {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q}
    (hq : W.IsRegular q) {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (e : g = g')
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    {L M : SpaceLink} (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g' M.round K) (n : ℤ)
    (x : B.space K n) :
    A.relabel hq hL hM n (B.chart L n ((B.transport g hg L.round K iL n).symm x)) =
      B.chart M n ((B.transport g' hg' M.round K iM n).symm x) := by
  refine (B.chart M n).symm.injective ((B.transport g' hg' M.round K iM n).injective ?_)
  refine (B.transport_relabel_congr hq hg hg' (e ▸ AgreeRound.refl_level g hq) hL hM iL iM
    n _).trans ?_
  simp

end KhovanovStudies.RingMachine

end

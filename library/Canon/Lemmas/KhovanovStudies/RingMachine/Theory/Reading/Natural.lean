/-
The lasagna machine over a commutative ring: natural (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Natural
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.AgreeAt
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.Order
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.SphereValue

/-!
# Over a commutative ring: natural

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Reading.Natural`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.transport_relabel`: one diffeomorphism gives one class for all parametrisations of
  a level link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [CommRing k] {A : SpaceTheory k}

/-- One diffeomorphism gives one class for all parametrisations of a level link. -/
theorem SphereTheory.transport_relabel (B : SphereTheory A) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q} (hq : W.IsRegular q)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L M : SpaceLink} (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g M.round K) (n : ℤ)
    (y : A.space L n) :
    B.transport g hg M.round K iM n ((B.chart M n).symm (A.relabel hq hL hM n y)) =
      B.transport g hg L.round K iL n ((B.chart L n).symm y) :=
  B.transport_pathMap hq.isTransversal_const (φ := fun _ => g)
    (g.symm.contMDiff.comp contMDiff_snd) (K := K) (fun _ => ⟨L, hL, iL⟩) hL hM rfl rfl hg hg iL iM
    n y

end KhovanovStudies.RingMachine

end

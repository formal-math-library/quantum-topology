/-
The lasagna machine over a commutative ring: base (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Base
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Straighten

/-!
# Over a commutative ring: base

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.Base`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {L K L' K' : SpaceLink}

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

theorem act_refl (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞))
    (hL : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) L.round L.round) (n : ℤ)
    (x : A.space L n) : B.act _ hg L L hL n x = x := by
  simp [act, B.transport_refl']

end SphereTheory

end KhovanovStudies.RingMachine

end

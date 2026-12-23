/-
The copies of the twists along open annular bands as official Dehn twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.Band

/-!
# Twists along bands in the namespace `Port`

`Port.Band.shear` and `Port.Band.twist` are the twists along open annular bands used in the proofs
on three-manifolds.  They are official Dehn twists, with the angle function
`Published2.Links.DehnTwist.stepProfile`.

## Main results

* `Published2.Links.DehnTwist.annulusTwist_exp_port`: the model twists agree.
* `Published2.Links.DehnTwist.port_twist_eq`, `Published2.Links.DehnTwist.port_twist_openBand`: the
  twists along bands agree.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

/-- The official twist of the annulus `S¹ × [0, 1]` by `n` turns is, in the coordinates
`(x, s) ↦ (exp (2πi x), 1/2 + s/3)`, the model twist `Port.Band.shear n` of the strip. -/
theorem annulusTwist_exp_port (n : ℤ) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    stepProfile.annulusTwist n (Circle.exp (2 * Real.pi * x), t) =
      (Circle.exp (2 * Real.pi * (Port.Band.shear n (x, 3 * ((t : ℝ) - 1 / 2))).1), t) :=
  annulusTwist_exp n x t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The two notions of an open annular band agree. -/
theorem port_isAnnularBand_iff {e : ℝ × ℝ → S} :
    Port.IsAnnularBand I e ↔ Canon.IsAnnularBand I e :=
  ⟨fun h => ⟨h.contMDiff, h.periodic, h.injective_mod, h.bijective_mfderiv⟩,
    fun h => ⟨h.contMDiff, h.periodic, h.injective_mod, h.bijective_mfderiv⟩⟩

variable [IsManifold I ∞ S] [T2Space S]

/-- The twist `Port.Band.twist e n` along an open band is the official Dehn twist by `n` turns along
its closed part `ℝ / ℤ × [-3/2, 3/2]`. -/
theorem port_twist_eq {e : ℝ × ℝ → S} (he : Port.IsAnnularBand I e) (n : ℤ) :
    Port.Band.twist e n = (middleBand (port_isAnnularBand_iff.1 he)).twist stepProfile n :=
  twist_eq (port_isAnnularBand_iff.1 he) n

/-- The official Dehn twist by `n` turns along an annular band is the twist `Port.Band.twist` along
the open band inside it. -/
theorem port_twist_openBand (b : AnnularBand I S) (n : ℤ) :
    Port.Band.twist (openBand b) n = b.twist stepProfile n :=
  twist_openBand b n

end Published2.Links.DehnTwist

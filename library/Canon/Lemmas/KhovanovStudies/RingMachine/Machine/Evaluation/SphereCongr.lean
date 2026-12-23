/-
The lasagna machine over a commutative ring: sphere congr (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereCongr
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Congr
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.SphereValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.SphereCongr

/-!
# Over a commutative ring: sphere congr

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereCongr`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.SphereEnds.sphereValue_congr`: **Systems that agree, with ends that agree round
  the links, have one value between links of the sphere.**
-/

open Set
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace CappedSystem.SphereEnds

open Lasagna.GlTwo.CappedSystem
open Lasagna.GlTwo.CappedSystem.SphereEnds

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι] {X : CappedSystem P ι} {Y : CappedSystem P' ι}
  {τ : ℝ} {K : ι → RoundLink} {R : RoundLink} (E : X.SphereEnds τ K R) (E' : Y.SphereEnds τ K R)
  {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) {p : P} {p' : P'}

variable (Bp : BallProduct A) [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']

/-- **Systems that agree, with ends that agree round the links, have one value between links of
the sphere.** -/
theorem sphereValue_congr (h : X.AgreeAt Y p p') {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom)
    (hin : ∀ i, AgreeRound (E.input i (p, a i)) (E'.input i (p', a i))
      (Knot.stereoInv '' {x | ((p', a i), x) ∈ (Y.sect i).carrier}))
    (hout : AgreeRound (E.output p) (E'.output p')
      (Knot.stereoInv '' {x | ((p', τ), x) ∈ (Y.family ∅).carrier}))
    {d : ι → ℤ} {r : ι → ℕ} {m : ℤ} (hr : Function.Injective r) (e : ∑ i, d i = m) :
    CappedSystem.SphereEnds.sphereValue E' B Bp p' r e = CappedSystem.SphereEnds.sphereValue E B Bp
        p r e := by
  ext v
  rw [CappedSystem.SphereEnds.sphereValue_eq E' B Bp hr e hb,
      CappedSystem.SphereEnds.sphereValue_eq E B Bp hr e ha,
    ← (CappedSystem.SphereEnds.topClass_linkMap E) E' B h hout, ← CappedSystem.AgreeAt.value_congr h
        Bp ha hb _ _ hr e]
  simp only [CappedSystem.SphereEnds.sectMap_sectClass E E' B h (ha _) (hb _) (hin _)]

end CappedSystem.SphereEnds

end KhovanovStudies.RingMachine

end

/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, SphereCongr).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Congr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereValue
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.SphereEnds.sphereValue_congr`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace AgreeRound

open Lasagna.GlTwo.AgreeRound

variable {g g' : S3 → S3} {S S' : Set S3}

end AgreeRound

namespace CappedSystem.SphereEnds

open Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.SphereEnds

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι] {X : CappedSystem P ι} {Y : CappedSystem P' ι}
  {τ : ℝ} {K : ι → RoundLink} {R : RoundLink} (E : X.SphereEnds τ K R) (E' : Y.SphereEnds τ K R)
  {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) {p : P} {p' : P'}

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
    ← E.topClass_linkMap E' B h hout, ← CappedSystem.AgreeAt.value_congr h Bp ha hb _ _ hr e]
  simp only [E.sectMap_sectClass E' B h (ha _) (hb _) (hin _)]

end CappedSystem.SphereEnds

end FloerLinks.LasagnaMachine

end

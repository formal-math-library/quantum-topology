/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Untwisted).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Agree
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Untwisted

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Untwisted`,
whose other lemmas are used as they are.

## Main definitions and results

* `ConeSetup.sphereValue_untwisted`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

namespace Untwisting

open Lasagna.GlTwo.Untwisting

variable {T : Twist ℝ} {C : ℝ → Set S3} (U : Untwisting T C)

end Untwisting

namespace ConeSetup

open Lasagna.GlTwo.ConeSetup

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {F : BallFrame ℝ D} {Tw : ι → Twist ℝ} (X : ConeSetup F Tw)
  (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
  (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)
  (U : ∀ i, Untwisting (Tw i) fun u => F.coneDir i u ⁻¹' (L i).carrier)

variable {X hfit hpole U}

variable (X hfit hpole U)

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ}

/-- **The joining reading has the value of the reading of the setup.** -/
theorem sphereValue_untwisted (e : ∑ i, d i = m) :
    Reading.sphereValue (X.untwisted hfit hpole U) B Bp 0 e =
      Reading.sphereValue (X.toReading hfit hpole) B Bp 0 e := by
  set S := X.untwistStages hfit hpole U
  have hfix : ∀ z, S.move ((0 : ℝ), z) = (0, z) := fun z => by
    by_cases h : ∃ i, S.IsNear i ((0 : ℝ), z)
    · obtain ⟨i, hi⟩ := h
      rw [S.move_of_near hi, Reading.Stages.turned, sphereWise_of_eq_id _ fun ξ => ?_,
        Reading.centre_add_fromCentre]
      set τ := spinTime (X.radius i) ((0 : ℝ), ‖(X.toReading hfit hpole).fromCentre i (0, z)‖)
      show (Tw i).toDiffeo 0 τ (((U i).path 0 τ).symm ξ) = ξ
      rw [← (U i).path_of_le' 0 τ _ le_rfl, Diffeomorph.apply_symm_apply]
    · exact S.move_of_not_near (not_exists.1 h)
  refine Reading.sphereValue_congr (Ψ := X.toReading hfit hpole)
    (Ψ' := X.untwisted hfit hpole U) B Bp (fun _ => rfl) (fun z => ?_) (fun z hz _ => ?_)
    (fun i => ?_) (.refl_preimage_carrier ((X.toReading hfit hpole).output 0) T) e
  · show IsOff F _ ∧ X.coneMap _ ∈ _ ↔
      (IsOff F (S.move _) ∧ IsOff F _) ∧ X.coneMap (S.move _) ∈ _
    rw [hfix, and_self_iff]
  · exact Eventually.of_forall fun w => congrArg X.coneMap (hfix w)
  · have e' : (X.untwisted hfit hpole U).input i 0 = (X.toReading hfit hpole).input i 0 := by
      refine Diffeomorph.ext fun x => ?_
      show F.coneDir i 0 (((U i).path 0 1).symm (upLift _ ((U i).bound_pos 0) x)) =
        F.coneDir i 0 (((Tw i).gamma 0).symm x)
      congr 1
      refine ((U i).path 0 1).injective ?_
      show (U i).path 0 1 (((U i).path 0 1).symm (upLift ((U i).bound 0) ((U i).bound_pos 0) x)) =
        (U i).path 0 1 (((Tw i).gamma 0).symm x)
      rw [Diffeomorph.apply_symm_apply, (U i).path_of_le' 0 1 _ le_rfl,
        upLift_of_eq_one ((U i).bound_pos 0) ((U i).bound_of_le' 0 le_rfl)]
      show _ = squeeze 1 ((Tw i).view 0 1 (((Tw i).gamma 0).symm x))
      rw [← Twist.gamma, Diffeomorph.apply_symm_apply]
    rw [e']
    exact .refl_preimage_carrier ((X.toReading hfit hpole).input i 0) (L i)

end ConeSetup

end FloerLinks.LasagnaMachine

end

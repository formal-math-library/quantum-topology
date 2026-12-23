/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Standard).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereCongr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.FrameValue
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Standard

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Standard`,
whose other lemmas are used as they are.

## Main definitions and results

* `BallFrame.frameValue_eq_of_sameAt`
* `frameValue_frameOf`
* `frameValue_standardFrame`
* `standardValue`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
  {D : Lasagna.Diagram L T}

namespace BallFrame

open Lasagna.GlTwo.BallFrame

end BallFrame

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)

/-- **Frames that are the same have one value.** -/
theorem BallFrame.frameValue_eq_of_sameAt {F : BallFrame P D} {F' : BallFrame P' D} {p : P}
    {p' : P'} (h : F.SameAt F' p p') (hp : F.view.output p Pole.pole ∉ T.carrier)
    (hp' : F'.view.output p' Pole.pole ∉ T.carrier) :
    BallFrame.frameValue (F := F') B Bp e p' hp' = BallFrame.frameValue (F := F) B Bp e p hp := by
  refine BallFrame.frameValue_eq_of_agreesAt B Bp e h.agreesAt (fun i => ?_) ?_ hp hp'
  · rw [h.sphereCoord_eq i]
    exact .refl_preimage_carrier (F.sphereCoord i p) (L i)
  · rw [h.output_eq]
    exact .refl_preimage_carrier (F.view.output p) T

variable (D)

/-- **The standard value of a diagram.** -/
def standardValue :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  BallFrame.frameValue (F := (standardFrame D (γ := fun _ : ℝ => standardPoint (T := T))
      contMDiff_const)) B Bp e
    (0 : ℝ) (pole_standardFrame_notMem D standardPoint_notMem)

/-- **Every standard frame off the output link has the standard value.** -/
theorem frameValue_standardFrame {q : S3} (hq : q ∉ T.carrier) :
    BallFrame.frameValue (F := (standardFrame D (γ := fun _ : ℝ => q) contMDiff_const)) B Bp e (0 :
        ℝ)
      (pole_standardFrame_notMem D hq) = standardValue D B Bp e := by
  obtain ⟨Γ, ho, h₀, h₁⟩ := exists_standardFrame_path D hq (standardPoint_notMem (T := T))
  rw [standardValue, ← BallFrame.frameValue_eq_of_sameAt B Bp e h₀ _ (ho 0),
    ← BallFrame.frameValue_eq_of_sameAt B Bp e h₁ _ (ho 1)]
  exact (BallFrame.frameValue_path B Bp e ho).symm

/-- **Every frame of changes of the ball has the standard value.** -/
theorem frameValue_frameOf (A : BallChange P) (c : ι → BallChange P) (p : P)
    (hp : (frameOf D A c).view.output p Pole.pole ∉ T.carrier) :
    BallFrame.frameValue (F := (frameOf D A c)) B Bp e p hp = standardValue D B Bp e := by
  have hq : A.sphereDiffeo p Pole.pole ∉ T.carrier := hp
  obtain ⟨Γ, h0, ho, hag, hrc, hro⟩ := exists_path_standardFrame D A c p
  have hoff : ∀ s, Γ.view.output s Pole.pole ∉ T.carrier := fun s => by rw [ho s]; exact hq
  rw [← frameValue_standardFrame D B Bp e hq,
    BallFrame.frameValue_eq_of_agreesAt B Bp e hag hrc hro (hoff 1),
    ← BallFrame.frameValue_eq_of_sameAt B Bp e h0 hp (hoff 0)]
  exact (BallFrame.frameValue_path B Bp e hoff).symm

end FloerLinks.LasagnaMachine

end

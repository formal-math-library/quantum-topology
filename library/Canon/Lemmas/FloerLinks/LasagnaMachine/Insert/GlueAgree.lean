/-
The lasagna machine without quantum degrees: values of insertions
(Insert, GlueAgree).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Insert.Readings
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.GlueValue
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Insert.GlueAgree

/-!
# Without quantum degrees: values of insertions

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Insert.GlueAgree`,
whose other lemmas are used as they are.

## Main definitions and results

* `InsertPlan.Model.sphereValue_pushed_eq_glue`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ}

namespace InsertPlan

open Lasagna.GlTwo.InsertPlan

namespace Model

open Lasagna.GlTwo.InsertPlan Lasagna.GlTwo.InsertPlan.Model

variable (M : S.Model ρ ε) (hS : S.IsGood ρ ε) (hε : ε ≤ 1)
  (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
include hS hε h

variable {G : GlueSize ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)
    (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const)}
  (hsize : G.size = fun _ => M.size) (hratio : G.ratio = fun _ => 1 / 4)
  (hb : 16 * M.size ≤ (hS.outerReading hε).eta 1)
include hsize hratio hb

/-- **The pushed reading of the whole has the value of the glued one.** -/
theorem sphereValue_pushed_eq_glue [LinearOrder (ι₁ ⊕ ι₂)] {k : Type} [Field k]
    {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A) {d : ι₁ ⊕ ι₂ → ℤ} {m : ℤ}
    (e : ∑ i, d i = m)
    (hio : ∀ p, (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).output p =
      ((hS.outerReading hε).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).input none p) :
    Reading.sphereValue (M.pushed hS h) B Bp 1 e = Reading.sphereValue (G.glue hio h) B Bp 0 e := by
  have key := fun z : R3 × ℝ =>
    (lt_or_ge (G.fromCentre (0, z)) ((hS.outerReading hε).eta 1 / 2)).elim
      (M.mem_iff_of_lt hS hε h hsize hratio) (M.mem_iff_of_ge hS hε h hb)
  refine Reading.sphereValue_congr (Ψ := G.glue hio h) (Ψ' := M.pushed hS h) B Bp ?_
    (fun z => (key z).1) (fun z h₁ h₂ => (key z).2 ⟨h₁, h₂⟩) ?_ ?_ e
  · rintro (j | i)
    · show glueMap (S.outerFrame.place none 0) (G.size 0) (G.ratio 0) (S.innerFrame.place j 1) =
        (S.wholeFrame M.view).place (.inl j) 1
      rw [hsize, hratio, (M.isSimilarOn hS 1).place_eq j,
        M.origin_add_smul (by linarith [((M.isSimilarOn hS 1).place_mem j).1])]
    · exact (M.isWholeView.place_inr hS 1 i).symm
  · rintro (j | i)
    · show AgreeRound (((S.innerTwists j).gamma 1).symm.trans (S.innerFrame.coneDir j 1))
        (((S.innerTwists j).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inl j) 1))
        ((((S.innerTwists j).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inl j) 1)) ⁻¹'
          (L₁ j).carrier)
      rw [(M.isSimilarOn hS 1).coneDir_eq j]
      exact .refl_preimage_carrier _ (L₁ j)
    · show AgreeRound (((S.outerTwists (some i)).gamma 1).symm.trans
          (S.outerFrame.coneDir (some i) 1))
        (((S.outerTwists (some i)).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inr i) 1))
        ((((S.outerTwists (some i)).gamma 1).symm.trans ((S.wholeFrame M.view).coneDir (.inr i) 1))
          ⁻¹' (L₂ i).carrier)
      rw [M.isWholeView.coneDir_inr hS 1 i]
      exact .refl_preimage_carrier _ (L₂ i)
  · show AgreeRound (S.view.sphereDiffeo 0) (M.view.sphereDiffeo 0)
      (M.view.sphereDiffeo 0 ⁻¹' T.carrier)
    rw [M.isWholeView.sphereDiffeo_eq hS]
    exact .refl_preimage_carrier _ T

end Model

end InsertPlan

end FloerLinks.LasagnaMachine

end

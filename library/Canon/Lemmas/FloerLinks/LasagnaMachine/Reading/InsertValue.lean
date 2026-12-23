/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, InsertValue).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Insert.GlueAgree
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.FrameValue
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.InsertValue

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.InsertValue`,
whose other lemmas are used as they are.

## Main definitions and results

* `standardValue_insertion`
-/

open scoped Manifold ContDiff
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

variable [LinearOrder ι₁] [LinearOrder ι₂] {k : Type} [Field k] {A : SpaceTheory k}
  (B : SphereTheory A) (Bp : BallProduct A)

/-- **The standard value is multiplicative under insertion.** -/
theorem standardValue_insertion (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (h₁ : ι₁ → ℤ) (h₂ : ι₂ → ℤ) {m₁ m : ℤ} (e₁ : ∑ i, h₁ i = m₁)
    (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m) (e : ∑ i, Sum.elim h₁ h₂ i = m)
    (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i))
    (v₂ : ∀ i, B.space (mirrorRound (L₂ i)) (h₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    standardValue D B Bp e (fun i => match i with
        | .inl j => v₁ j
        | .inr j => v₂ j) =
      standardValue D₂ B Bp e₂ fun i : Option ι₂ => match i with
        | none => standardValue D₁ B Bp e₁ v₁
        | some j => v₂ j := by
  let := sumOrder ι₁ ι₂
  let := optionOrder ι₂
  obtain ⟨ρ, ε, hρ, hρ1, hε, hε1, hM⟩ :=
    InsertPlan.exists_model (D₁ := D₁) (D₂ := D₂) (D := D)
  obtain ⟨S, hS⟩ := exists_insertPlan h hρ hρ1 hε
  have hR := (hS.outer_radius none).pos 0
  set η := (hS.outerReading hε1).eta 1
  have hη : 0 < η := (hS.outerReading hε1).eta_pos' 1
  have hηR : 4 * η ≤ S.outerRadius none := ((hS.outerSetup.ballRadius_spec 1).2 none).1
  obtain ⟨M₀, -⟩ := hM S hS (S.outerRadius none / 16) (by linarith) (by linarith)
  obtain ⟨b₀, hb₀, hglue⟩ := exists_glueSize_bound (hS.outerReading hε1) hS.innerPushed (1 : ℝ)
    (1 : ℝ) (δ := 1 / 4) (by norm_num) (by norm_num) (fun z _ hz => hS.time_pos M₀ hz)
    (fun j => by
      have hc := hS.inner_core j 0 (by simpa using ((hS.inner_radius j).pos 0).le)
      rw [map_zero, add_zero] at hc
      linarith [(M₀.core _ hc.le).1,
        show (hS.innerPushed.centre j 1).2 = (S.innerFrame.place j 0).2 from rfl])
  set b := min b₀ (η / 16)
  have hb : 0 < b := lt_min hb₀ (by linarith)
  have hb16 : 16 * b ≤ η := by linarith [min_le_right b₀ (η / 16)]
  obtain ⟨M, hMb⟩ := hM S hS b hb (by linarith)
  obtain ⟨G, hsize, hratio⟩ := hglue b hb (min_le_left _ _)
  have hio : ∀ p, (hS.innerPushed.comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).output p =
      ((hS.outerReading hε1).comap (φ := fun _ : ℝ => (1 : ℝ)) contDiff_const).input none p :=
    fun _ => hS.output_eq_input hε1 1
  rw [← InsertPlan.Model.sphereValue_pushed (M := M) B Bp hS h e 1,
    InsertPlan.Model.sphereValue_pushed_eq_glue M hS hε1 h
        (by rw [hsize, hMb]) hratio (by rw [hMb]; exact hb16)
      B Bp e hio]
  refine (GlueSize.sphereValue_glue G hio h B Bp e₁ e₂ e v₁ v₂ 0).trans ?_
  simp only [Reading.sphereValue_comap, InsertPlan.IsGood.sphereValue_outerReading (hS := hS)]
  refine congrArg _ (funext fun i => ?_)
  rcases i with _ | j
  · exact congrArg (fun f => f v₁) (InsertPlan.IsGood.sphereValue_innerPushed (hS := hS) B Bp e₁ 1)
  · rfl

end FloerLinks.LasagnaMachine

end

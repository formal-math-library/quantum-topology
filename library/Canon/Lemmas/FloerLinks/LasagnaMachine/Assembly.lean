/-
The lasagna machine without quantum degrees: the structures and their evaluation
(Assembly).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Independence
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.SphereValue
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Step
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Assembly

/-!
# Without quantum degrees: the structures and their evaluation

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Assembly`,
whose other lemmas are used as they are.

## Main definitions and results

* `standardValue_isotopic`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **Diagrams isotopic rel boundary have one standard value.** -/
theorem standardValue_isotopic {D D' : Lasagna.Diagram L T} (hD : D.IsIsotopicRel D') {h : ι → ℤ}
    {m : ℤ} (e : ∑ i, h i = m) (v : ∀ i, B.space (mirrorRound (L i)) (h i)) :
    standardValue D' B Bp e v = standardValue D B Bp e v := by
  obtain ⟨f, hf⟩ := exists_carries_of_isIsotopicRel hD
  have hr : mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞) = Diffeomorph.refl (𝓡 3) S3 ∞ :=
    Diffeomorph.ext fun x => mirrorSphere_mirrorSphere x
  have hi : ∀ K : SphereLink, RoundLink.IsImage (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
      (mirrorRound K) (mirrorRound K) := fun K =>
    RoundLink.isImage_refl (fun x => by rw [hr]; rfl) _
  have ht : ∀ K n (x : B.space (mirrorRound K) n),
      B.transport (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
        (preserves_mirrorConj (Manifold.Orientation.preserves_diffeomorph_refl _)) _ _ (hi K) n x
        = x := fun K n x => by
    simp only [hr]
    exact B.transport_refl' _ _ _ _ _
  rw [standardValue_carries B Bp hf (fun i => hi (L i)) (hi T) e e v v fun i => (ht _ _ _).symm,
    ht]
  simp only [koszulSign_refl, Units.val_one, one_smul]
  rfl

end FloerLinks.LasagnaMachine

end

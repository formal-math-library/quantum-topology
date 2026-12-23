/-
The lasagna machine over a commutative ring: assembly (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Assembly
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.StandardCarry

/-!
# Over a commutative ring: assembly

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Assembly`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `standardValue_isotopic`: **Diagrams isotopic rel boundary have one standard value.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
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

end KhovanovStudies.RingMachine

end

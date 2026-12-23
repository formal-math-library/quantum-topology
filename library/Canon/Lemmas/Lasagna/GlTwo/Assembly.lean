/-
The evaluation of diagrams in a link homology of the sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ValuePart
import Canon.Lemmas.Lasagna.GlTwo.DiagramTheory
import Canon.Lemmas.Lasagna.GlTwo.Framing.Number
import Canon.Lemmas.Lasagna.GlTwo.Reading.StandardCarry

/-!
# The evaluation of diagrams by standard values

A link homology of the sphere with a product for balls evaluates every lasagna diagram by the value
of its standard frame, read on the mirrors of the links.  These values add quantum degrees, are
natural and do not change under isotopies rel boundary; with the framing number they form an
evaluation of diagrams once framing numbers add over diagrams, radial diagrams give the identity
and insertions give composites.

## Main definitions and results

* `Lasagna.GlTwo.standardTheory`: the evaluation.
* `Lasagna.GlTwo.standardValue_mem_part`, `Lasagna.GlTwo.standardValue_isotopic`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The standard value adds quantum degrees, moved by the Euler characteristic.** -/
theorem standardValue_mem_part (D : Lasagna.Diagram L T) {d j : ι → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (v : ∀ i, B.space (mirrorRound (L i)) (d i))
    (hv : ∀ i, v i ∈ B.part (mirrorRound (L i)) (d i) (j i)) :
    standardValue D B Bp e v ∈ B.part (mirrorRound T) m
      ((∑ i, j i) + AlgebraicTopology.eulerCharacteristic D.surface.carrier) := by
  set F := standardFrame D (γ := fun _ : ℝ => standardPoint (T := T)) contMDiff_const
  have hp : F.view.output 0 Pole.pole ∉ T.carrier :=
    pole_standardFrame_notMem D standardPoint_notMem
  obtain ⟨X⟩ := exists_coneSetup (F.still 0) (F.fitTwist 0)
  have h := X.sphereValue_mem_part (fun i u => F.fits_fitTwist 0 i u) (fun _ => hp) B Bp (0 : ℝ)
    e v hv
  rwa [BallFrame.sphereValue_toReading B Bp e X (fun i u => F.fits_fitTwist 0 i u) (fun _ => hp) 0,
    BallFrame.frameValue_comap B Bp e contDiff_const (0 : ℝ) hp] at h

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

/-- **The evaluation of diagrams by standard values**, from the additivity of framing numbers, the
values of radial diagrams and those of insertions. -/
def standardTheory
    (hadd : ∀ {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}
      (_ : Lasagna.Diagram L T), framingNumber T = ∑ i, framingNumber (L i))
    (hrad : ∀ {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K), D.IsRadial →
      ∀ (h : ℤ) (x : B.space (mirrorRound K) h),
        standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x)
    (hcomp : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
      {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K T : SphereLink}
      (D₁ : Lasagna.Diagram L₁ K) (D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T)
      (D : Lasagna.Diagram (Sum.elim L₁ L₂) T),
      IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface → ∀ (h₁ : ι₁ → ℤ) (h₂ : ι₂ → ℤ)
        {m₁ m : ℤ} (e₁ : ∑ i, h₁ i = m₁) (e₂ : ∑ i : Option ι₂, i.elim m₁ h₂ = m)
        (e : ∑ i, Sum.elim h₁ h₂ i = m) (v₁ : ∀ i, B.space (mirrorRound (L₁ i)) (h₁ i))
        (v₂ : ∀ i, B.space (mirrorRound (L₂ i)) (h₂ i)),
      letI := sumOrder ι₁ ι₂
      letI := optionOrder ι₂
      standardValue D B Bp e (fun i => match i with
          | .inl j => v₁ j
          | .inr j => v₂ j) =
        standardValue D₂ B Bp e₂ fun i : Option ι₂ => match i with
          | none => standardValue D₁ B Bp e₁ v₁
          | some j => v₂ j) :
    DiagramTheory B where
  round := mirrorRound
  seen := mirrorConj
  seen_preserves' _ hg := preserves_mirrorConj hg
  seen_refl' x := mirrorSphere_mirrorSphere x
  seen_trans' g g' x := by simp [mirrorSphere_mirrorSphere]
  seen_image' _ _ _ h := isImage_mirrorRound h
  framing := framingNumber
  framing_mapped' g K K' hg hK := framingNumber_mapped hg hK
  framing_diagram' := hadd
  value D _ _ e := standardValue D B Bp e
  value_part' D _ _ e _ v hv := standardValue_mem_part B Bp D e v hv
  value_isotopic' D D' hD _ _ e v := standardValue_isotopic B Bp hD e v
  value_natural' D D' f e g g₀ hG hf hB h₀ hg₀ hT h' _ hm hm' v v' hv :=
    standardValue_carries B Bp (Carries.of_isCarriedTo hG hf hB h₀ hg₀ hT)
      (fun i => isImage_mirrorRound (hG.2.2.2.2.2.2 i)) (isImage_mirrorRound hT) hm hm' v v' hv
  value_radial' := hrad
  value_comp' := hcomp

end Lasagna.GlTwo

end

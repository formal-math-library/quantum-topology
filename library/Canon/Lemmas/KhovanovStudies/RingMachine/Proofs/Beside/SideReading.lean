/-
The lasagna algebra over a commutative ring: the standard value of a split diagram.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SideReading
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Beside.Ends
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Standard

/-!
# Over a commutative ring: the standard value of a split diagram

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SideReading`
that involve coefficients, for coefficients in a commutative ring.

Route: the proofs given there for a field.

## Main results

* `exists_standardValue_eq`: the standard value of a split diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Value

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}
  {k : Type} [CommRing k] {A : SpaceTheory k}

open CappedSystem.SphereEnds in
/-- **The standard value of a split diagram is the product of the classes of its sides.** -/
theorem exists_standardValue_eq
    (hball : ∀ b, ∀ q ∈ closedBall (0 : E4) 1,
      (E.ball b).toFun q = splitCentre b + (1 / 4 : ℝ) • q)
    (hsplit : ∀ x ∈ E.surface.carrier, ∃ b, InSplitHemisphere b x)
    (hT : Pole.pole ∉ T.carrier) (hL : ∀ b, Pole.pole ∉ (L b).carrier)
    (B : SphereTheory A) (S : SplitProduct A) {Bp : BallProduct A}
    (hP : RefinesSplit Bp S)
    (hone : ∀ (M : SpaceLink) (hM : M.1 = 0), Bp.one M hM = S.one M hM)
    (hside : ∀ b, ∃ D : Lasagna.Diagram (fun _ : Unit => L b) (L b), D.ball () = E.ball b ∧
      D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x} ∧
      D.surface.frames ⊆ E.surface.frames ∧
      ∀ (h : ℤ) (x : B.space (mirrorRound (L b)) h),
        standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x)
    {d : Bool → ℤ} {m : ℤ} (e : ∑ b, d b = m) (e' : d false + d true = m)
    (v : ∀ b, B.space (mirrorRound (L b)) (d b)) {M₀ M₁ MT : SpaceLink}
    (hr₁ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞))
    (i₀ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound (L false)) M₀.round)
    (i₁ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound (L true)) M₁.round)
    (iT : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound T) MT.round) :
    ∃ (hs : IsSeparated M₀ M₁) (C : Knot.LinkCobordism (M₀.join M₁ hs).2 MT.2),
      IsUnionOf (L := M₀) (L' := M₀) (K := M₁) (K' := M₁) C
          (Knot.LinkCobordism.cylinder M₀.2) (Knot.LinkCobordism.cylinder M₁.2) ∧
        B.chart MT m (B.transport _ hr₁ _ _ iT m
            (standardValue E B Bp e v)) =
          A.map C m (S.mul hs e' (B.chart M₀ _ (B.transport _ hr₁ _ _ i₀ _ (v false)))
            (B.chart M₁ _ (B.transport _ hr₁ _ _ i₁ _ (v true)))) := by
  choose D hDb hDc hDf hDv using hside
  set F := centredFrame E id hball with hF
  have hfit : ∀ b p, (F.fitTwist 0 b).Fits p (F.coneDir b p ⁻¹' (L b).carrier) := fun b p =>
    F.fits_fitTwist 0 b p
  have hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier := fun p => by
    rwa [centredFrame_output]
  obtain ⟨X⟩ := exists_coneSetup F fun b => F.fitTwist 0 b
  have hfit' : ∀ b u p, (F.fitTwist 0 b).Fits p ((centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).coneDir u p ⁻¹' (L b).carrier) := fun b u p => by
    rw [(sameBall_side hball (hDb b)).coneDir_eq]
    exact hfit b p
  have hpole' : ∀ b p, (centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).view.output p Pole.pole ∉ (L b).carrier := fun b p => by
    rw [centredFrame_output]
    exact hL b
  set Ψ := X.toReading hfit hpole
  set Φ := fun b => (sideSetup hball (hDb b) X).toReading (hfit' b) (hpole' b)
  have hsv : standardValue E B Bp e = Reading.sphereValue Ψ B Bp 0 e :=
    ((BallFrame.sphereValue_toReading B Bp e X hfit hpole 0).trans
      (frameValue_frameOf E B Bp e _ _ 0 (hpole 0))).symm
  have hval : ∀ b, Reading.sphereValue (Φ b) B Bp 0
      (Fintype.sum_unique fun _ : Unit => d b) (fun _ => v b) = v b := fun b =>
    (DFunLike.congr_fun ((BallFrame.sphereValue_toReading B Bp
      (Fintype.sum_unique fun _ : Unit => d b) (sideSetup hball (hDb b) X) (hfit' b) (hpole' b)
      0).trans (frameValue_frameOf (D b) B Bp
        (Fintype.sum_unique fun _ : Unit => d b) _ _ 0 (hpole' b 0))) fun _ => v b).trans
      (hDv b (d b) (v b))
  have hid : ∀ z, Ψ.ends.output 0 z = z := fun z => by
    show mirrorSphere (F.view.output 0 (mirrorSphere z)) = z
    rw [centredFrame_output, mirrorSphere_mirrorSphere]
  have hid' : ∀ b z, (Φ b).ends.output 0 z = z := fun b z => by
    show mirrorSphere ((centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).view.output 0 (mirrorSphere z)) = z
    rw [centredFrame_output, mirrorSphere_mirrorSphere]
  rw [hsv]
  exact IsParted.exists_sphereValue_eq (isParted_toConed hball X hfit hpole hsplit) S B hP hone
    Ψ.ends (centredFrame_place_snd E id hball false true 0) (fun b => (Φ b).ends)
    (fun b => agreeAt_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b)
      (isParted_toConed hball X hfit hpole hsplit) (hDc b) (hDf b) 0)
    (fun b _ ht => mem_sect_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b) ht)
    (fun b t z => inputView_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b) 0 t z)
    hid hid' (orderRank_lt_orderRank.2 (by decide)) e e' v hval hr₁ i₀ i₁ iT

end Value

end KhovanovStudies.RingMachine

end

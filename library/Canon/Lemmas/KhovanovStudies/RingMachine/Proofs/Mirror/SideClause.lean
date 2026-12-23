/-
Straight split diagrams over a principal ideal domain multiply classes side by side.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Beside.OffCentre
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Beside.SideReading
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.DrawnUnion
import Canon.Lemmas.KhovanovStudies.RingMachine.Proofs.Mirror.SplitProductInstance

/-!
# The side clause over a principal ideal domain

A straight split diagram over two drawn links side by side parts into the diagrams of its sides,
so over a principal ideal domain its value is the split product of classes of diagrams, and foam
homology is a lasagna algebra.

Route: the proof given over a field in
`Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.SideClause`, with the machine of a commutative
ring, unfolded only in lemmas over variable maps.

## Main results

* `KhovanovStudies.RingMachine.drawnEquiv_evaluate_split`: **the side clause.**
* `KhovanovStudies.RingMachine.exists_isFoamKhRAlgebra_of_linkMaps`: the algebra of foam homology,
  over the properties of the maps of link cobordisms.
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball Set
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  (hM : HasLinkMaps N k) (hone : HasOneMovieMap N k)
  (hD : HasMovieDegree N k) (hμ : IsMovieNatural (diagramMul N k))

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

-- `@hμ` keeps the elaborator from eta-expanding the naturality of products, which the kernel
-- checks slowly.
include hμ hone hD in
/-- In any homology of the sphere, the value of a straight split diagram read at the drawn links is
the split product of the readings of its sides. -/
theorem chart_standardValue_split (B : SphereTheory (mirrorTheory hM hN hblind hturn))
    {Bp : BallProduct (mirrorTheory hM hN hblind hturn)}
    (hBp : Bp = SphereTheory.ballProduct B (mirrorSplitProduct hone hD hM hμ hN hblind hturn))
    {X Y Z : DrawnLink} {L : Bool → SphereLink} {T : SphereLink}
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) {E : Lasagna.Diagram L T} (hU : IsSplitUnion X Y Z)
    (hE : IsStraightSplit E) (a : Bool → ℤ) (m : ℤ) (e : ∑ b, a b = m)
    (v : ∀ b, B.space (mirrorRound (L b)) (a b))
    (z : KhR N k Z.diagram)
    (hz : IsSplitProduct N k
      (LinkKhR.eval (drawnPicture X) (classMap hM hN hblind hturn
        ⟨X.numComponents, X.link.mirror⟩ _ (B.chart ⟨X.numComponents, X.link.mirror⟩ _
          (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _
            (isImage_drawn hX) _ (v false)))))
      (LinkKhR.eval (drawnPicture Y) (classMap hM hN hblind hturn
        ⟨Y.numComponents, Y.link.mirror⟩ _ (B.chart ⟨Y.numComponents, Y.link.mirror⟩ _
          (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _
            (isImage_drawn hY) _ (v true))))) z) :
    LinkKhR.eval (drawnPicture Z) (classMap hM hN hblind hturn
      ⟨Z.numComponents, Z.link.mirror⟩ m (B.chart ⟨Z.numComponents, Z.link.mirror⟩ m
        (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _
          (isImage_drawn hZ) m (standardValue E B Bp e v)))) = z := by
  subst hBp
  set P := mirrorSplitProduct hone hD hM hμ hN hblind hturn
  have hhemi : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p := fun b p hp => by
    have h := LasagnaOne.apply_zero_of_splitUnion hX hY hU b hp
    cases b <;>
      simp [InSplitHemisphere, splitCentre, EuclideanSpace.inner_single_left] at h ⊢ <;> linarith
  have hsplit : ∀ x ∈ E.surface.carrier, ∃ b, InSplitHemisphere b x := fun x hx => by
    rw [hE.2] at hx
    obtain ⟨b, p, hp, hx⟩ := hx
    refine ⟨b, (convex_halfSpace_gt (innerₛₗ ℝ (splitCentre b)).isLinear 0).segment_subset
      (inSplitHemisphere_add_smul (hhemi b p hp) (by norm_num)) (hhemi b p hp) hx⟩
  have hpole : ∀ {W : DrawnLink} {K : SphereLink}, IsVerticalLink K W.link →
      Pole.pole ∉ K.carrier := fun {W} {K} hK h => by
    rw [carrier_of_isVerticalLink hK] at h
    obtain ⟨x, -, e⟩ := h
    exact Knot.stereoInv_ne_spherePole x e
  have hside : ∀ b, ∃ D : Lasagna.Diagram (fun _ : Unit => L b) (L b), D.ball () = E.ball b ∧
      D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x} ∧
      D.surface.frames ⊆ E.surface.frames ∧
      ∀ (h : ℤ) (x : B.space (mirrorRound (L b)) h),
        standardValue D B (SphereTheory.ballProduct B P)
          (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x := fun b => by
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_sideDiagram E hE.1 hhemi hE.2 b
    exact ⟨D, h1, h2, h3.le.trans (Set.sep_subset _ _), h4 B _ fun R hR =>
      standardValue_radial B _ R hR⟩
  have he : a false + a true = m := by
    rw [← e, Fintype.sum_bool, add_comm]
  obtain ⟨hs, C, hC, key⟩ := exists_standardValue_eq (E := E) hE.1 hsplit (hpole hZ)
    (fun b => by cases b <;> [exact hpole hX; exact hpole hY]) B P
    (Bp := SphereTheory.ballProduct B P)
    (fun hs h hneg ho _ _ _ hc x y =>
      SphereTheory.ballProd_eq_mul B P hs h hneg ho hc x y)
    (fun _ _ => rfl) hside e he v (Manifold.Orientation.preserves_diffeomorph_refl _)
    (isImage_drawn hX) (isImage_drawn hY) (isImage_drawn hZ)
  rw [key]
  exact (eval_drawnPicture_mirrorMul hone hD hM @hμ hN hblind hturn hU hs hC he _ _).trans
    (FurtherProofs.SplitProduct.splitMul_eq N k hU.2.2.2.1 X.uncoloured Y.uncoloured
      Z.uncoloured hz)

include hμ hone hD in
/-- The value of a straight split diagram, read at the drawn links, is the split product of the
readings of its sides. -/
theorem drawnRead_standardValue_split {Bp : BallProduct (mirrorTheory hM hN hblind hturn)}
    (hBp : Bp = SphereTheory.ballProduct (mirrorSphereTheory hM hN hblind hturn)
      (mirrorSplitProduct hone hD hM hμ hN hblind hturn))
    {X Y Z : DrawnLink} {L : Bool → SphereLink} {T : SphereLink}
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) {E : Lasagna.Diagram L T} (hU : IsSplitUnion X Y Z)
    (hE : IsStraightSplit E) (a : Bool → ℤ) (m : ℤ) (e : ∑ b, a b = m)
    (v : ∀ b, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound (L b)) (a b))
    (z : KhR N k Z.diagram)
    (hz : IsSplitProduct N k (drawnRead hM hN hblind hturn X hX _ (v false))
      (drawnRead hM hN hblind hturn Y hY _ (v true)) z) :
    drawnRead hM hN hblind hturn Z hZ m
      (standardValue E (mirrorSphereTheory hM hN hblind hturn) Bp e v) = z :=
  (drawnRead_apply hM hN hblind hturn Z hZ m _).trans
    (chart_standardValue_split hM hone hD @hμ hN hblind hturn
      (mirrorSphereTheory hM hN hblind hturn) hBp hX hY hZ hU hE a m e v z
      (Eq.mp (congrArg₂ (fun a b => IsSplitProduct N k a b z)
        (drawnRead_apply hM hN hblind hturn X hX _ _)
        (drawnRead_apply hM hN hblind hturn Y hY _ _)) hz))

omit [IsDomain k] [IsPrincipalIdealRing k] in
/-- Identifications that are readings of classes send straight split diagrams to split products
when the readings do. -/
theorem evaluate_split_of_read {Bp : BallProduct (mirrorTheory hM hN hblind hturn)}
    (hBp : (mirrorGrading hM hN hblind hturn).AddsDegrees Bp)
    {X Y Z : DrawnLink} {L : Bool → SphereLink} {T : SphereLink}
    (eX : ∀ p : ℤ × ℤ, (foamAlgebra hM hN hblind hturn hBp).space (L false) p ≃ₗ[k]
      KhR.part N k X.diagram (framedDegree N X p))
    (eY : ∀ p : ℤ × ℤ, (foamAlgebra hM hN hblind hturn hBp).space (L true) p ≃ₗ[k]
      KhR.part N k Y.diagram (framedDegree N Y p))
    (eZ : ∀ p : ℤ × ℤ, (foamAlgebra hM hN hblind hturn hBp).space T p ≃ₗ[k]
      KhR.part N k Z.diagram (framedDegree N Z p))
    (DX : ∀ h : ℤ, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound (L false)) h →ₗ[k]
      KhR N k X.diagram)
    (DY : ∀ h : ℤ, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound (L true)) h →ₗ[k]
      KhR N k Y.diagram)
    (DZ : ∀ h : ℤ, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound T) h →ₗ[k]
      KhR N k Z.diagram)
    (heX : ∀ (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart (L false) p),
      (eX p x).1 = DX p.1 x.1)
    (heY : ∀ (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart (L true) p),
      (eY p x).1 = DY p.1 x.1)
    (heZ : ∀ (p : ℤ × ℤ) (x : (mirrorGrading hM hN hblind hturn).bidegreePart T p),
      (eZ p x).1 = DZ p.1 x.1)
    (E : Lasagna.Diagram L T)
    (hD : ∀ (a : Bool → ℤ) (m : ℤ) (e : ∑ b, a b = m)
      (w : ∀ b, (mirrorSphereTheory hM hN hblind hturn).space (mirrorRound (L b)) (a b))
      (z : KhR N k Z.diagram), IsSplitProduct N k (DX _ (w false)) (DY _ (w true)) z →
        DZ m (standardValue E (mirrorSphereTheory hM hN hblind hturn) Bp e w) = z)
    (d : Bool → ℤ × ℤ) (v : ∀ b, (foamAlgebra hM hN hblind hturn hBp).space (L b) (d b))
    (z : KhR N k Z.diagram)
    (hz : IsSplitProduct N k (eX _ (v false)).1 (eY _ (v true)).1 z) :
    (eZ _ ((foamAlgebra hM hN hblind hturn hBp).evaluate E d v)).1 = z :=
  (heZ _ _).trans (hD (fun b => (d b).1) _ (Grading.sum_fst E d) _ z
    (Eq.mp (congrArg₂ (fun a b => IsSplitProduct N k a b z)
      (heX (d false) (v false)) (heY (d true) (v true))) hz))

/-- **Straight split diagrams send two classes to their split product.** -/
theorem drawnEquiv_evaluate_split (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T) (hU : IsSplitUnion X Y Z)
    (hE : IsStraightSplit E) (d : Bool → ℤ × ℤ)
    (v : ∀ b, (foamAlgebra hM hN hblind hturn
      ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct
        (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn))).space (L b) (d b))
    (z : KhR N k Z.diagram)
    (hz : IsSplitProduct N k (foamEquiv hM hN hblind hturn hone hD
        ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct
          (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn)) X _ hX _
          (v false)).1
      (foamEquiv hM hN hblind hturn hone hD
        ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct
          (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn)) Y _ hY _
          (v true)).1 z) :
    (foamEquiv hM hN hblind hturn hone hD
      ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct
        (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn)) Z T hZ _
      ((foamAlgebra hM hN hblind hturn
        ((mirrorGrading hM hN hblind hturn).addsDegrees_ballProduct
          (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn))).evaluate
            E d v)).1 = z :=
  evaluate_split_of_read hM hN hblind hturn _
    (foamEquiv hM hN hblind hturn hone hD _ X (L false) hX)
    (foamEquiv hM hN hblind hturn hone hD _ Y (L true) hY)
    (foamEquiv hM hN hblind hturn hone hD _ Z T hZ)
    (drawnRead hM hN hblind hturn X hX) (drawnRead hM hN hblind hturn Y hY)
    (drawnRead hM hN hblind hturn Z hZ)
    (fun p x => drawnEquiv_val hM hN hblind hturn hone hD X hX p x)
    (fun p x => drawnEquiv_val hM hN hblind hturn hone hD Y hY p x)
    (fun p x => drawnEquiv_val hM hN hblind hturn hone hD Z hZ p x) E
    (drawnRead_standardValue_split hM hone hD @hμ hN hblind hturn
      (Bp := SphereTheory.ballProduct (Grading.sphereTheory (mirrorTheory hM hN hblind hturn))
        (mirrorSplitProduct hone hD hM hμ hN hblind hturn)) rfl hX hY hZ hU hE) d v z hz

include hM hone hD hμ hN hblind hturn in
/-- **The lasagna algebra of foam homology over a principal ideal domain**, over the properties
of the maps of link cobordisms. -/
theorem exists_isFoamKhRAlgebra_of_linkMaps :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  exists_isFoamKhRAlgebra_of_splitProduct hM hN hblind hturn hone hD
    (mirrorSplitProduct hone hD hM hμ hN hblind hturn)
    (addsSplitDegrees_mirrorSplitProduct hone hD hM @hμ hN hblind hturn)
    (drawnEquiv_evaluate_split hM hone hD @hμ hN hblind hturn)

end KhovanovStudies.RingMachine

end

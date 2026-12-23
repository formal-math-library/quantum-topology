/-
Straight split diagrams multiply classes of foam homology side by side.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Existence
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.DrawnUnion
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.Proofs.SplitProductInstance
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.OffCentre
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SideReading

/-!
# The side clause of the lasagna algebra

A straight split diagram over two drawn links side by side parts into the diagrams of its sides,
whose values are identities.  So its value is the product of the mirrored theory followed by the
map of a union of cylinders, which, read at the drawn links, is the split product of
classes of diagrams.

* `KhovanovStudies.LasagnaAlgebra.readAt_standardValue_split`: **the side clause.**
* `KhovanovStudies.LasagnaAlgebra.exists_isFoamKhRAlgebra_of_linkMaps`: the algebra of foam homology,
  over the properties of the maps of link cobordisms.
-/

open Knot FoamCat Lasagna Lasagna.GlTwo FloerLinks FloerLinks.Ball Set
open FurtherProofs.LasagnaAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [Field k] (hM : HasLinkMaps N k) (hone : HasOneMovieMap N k)
  (hD : HasMovieDegree N k) (hμ : IsMovieNatural (diagramMul N k))

variable (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
  (hturn : ∀ n, ForgetsTurns (linkFunctor hM n))

/-- **Straight split diagrams send two classes to their split product**, as read at the drawn
links in any homology of the sphere over the mirrored theory. -/
theorem readAt_standardValue_split (B : SphereTheory (mirrorTheory hM hN hblind hturn))
    {Bp : LasagnaMachine.BallProduct (mirrorTheory hM hN hblind hturn)}
    (hBp : Bp = LasagnaMachine.SphereTheory.ballProduct B
      (mirrorSplitProduct hone hD hM hμ hN hblind hturn))
    (X Y Z : DrawnLink) (L : Bool → SphereLink) (T : SphereLink)
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) (E : Lasagna.Diagram L T) (hU : IsSplitUnion X Y Z)
    (hE : IsStraightSplit E) {a : Bool → ℤ} {m : ℤ} (e : ∑ b, a b = m)
    (v : ∀ b, B.space (mirrorRound (L b)) (a b)) (z : KhR N k Z.diagram)
    (hz : IsSplitProduct N k (readAt hM hN hblind hturn B X hX _ (v false))
      (readAt hM hN hblind hturn B Y hY _ (v true)) z) :
    readAt hM hN hblind hturn B Z hZ m
      (LasagnaMachine.standardValue E B Bp e v) = z := by
  subst hBp
  rw [readAt_apply, readAt_apply] at hz
  rw [readAt_apply]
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
        LasagnaMachine.standardValue D B (LasagnaMachine.SphereTheory.ballProduct B P)
          (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x := fun b => by
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_sideDiagram E hE.1 hhemi hE.2 b
    exact ⟨D, h1, h2, h3.le.trans (Set.sep_subset _ _), h4 B _ fun R hR =>
      standardValue_radial B _ R hR⟩
  have he : a false + a true = m := by
    rw [← e, Fintype.sum_bool, add_comm]
  obtain ⟨hs, C, hC, key⟩ := exists_standardValue_eq (E := E) hE.1 hsplit (hpole hZ)
    (fun b => by cases b <;> [exact hpole hX; exact hpole hY]) B P
    (Bp := LasagnaMachine.SphereTheory.ballProduct B P)
    (fun hs h hneg ho _ _ _ hc x y =>
      LasagnaMachine.SphereTheory.ballProd_eq_mul B P hs h hneg ho hc x y)
    (fun _ _ => rfl) hside e he v
    (Manifold.Orientation.preserves_diffeomorph_refl _)
    (isImage_drawn hX) (isImage_drawn hY) (isImage_drawn hZ)
  rw [key]
  exact (eval_drawnPicture_mirrorMul hone hD hM hμ hN hblind hturn hU hs hC he _ _).trans
    (FurtherProofs.SplitProduct.splitMul_eq N k hU.2.2.2.1 X.uncoloured Y.uncoloured
      Z.uncoloured hz)

include hM hone hD hμ hN hblind hturn in
/-- **The lasagna algebra of foam homology**, over the properties of the maps of link
cobordisms. -/
theorem exists_isFoamKhRAlgebra_of_linkMaps :
    ∃ A : Lasagna.Theory.{0} k N, IsFoamKhRAlgebra A :=
  exists_isFoamKhRAlgebra_of_splitProduct hM hN hblind hturn hone hD
    (mirrorSplitProduct hone hD hM hμ hN hblind hturn)
    (addsSplitDegrees_mirrorSplitProduct hone hD hM hμ hN hblind hturn)
    (readAt_standardValue_split hM hone hD hμ hN hblind hturn
      (Grading.sphereTheory (mirrorTheory hM hN hblind hturn)) rfl)

end KhovanovStudies.LasagnaAlgebra

end

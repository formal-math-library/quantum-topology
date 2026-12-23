/-
Lemmas only: relations of stages at circle steps, from isotopies and slides on one surface.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StageCarrying
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageSystems
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.StageTuples
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageChain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.Isotopy

/-!
# Circle steps between admitted stages

At a circle step the biholomorphism of the surfaces carries the circles of the first stage to a
pair of systems on the surface of the second, admitted as the first is.  So the two stages are
related as soon as admitted pairs on one surface are, when both systems are isotopic off the
basepoint and when one of them slides while the other keeps its circles (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorems 7.3 and 9.5).

## Main results

* `FloerTheory.exists_isSystemPair_carried`: the pair of the carried circles.
* `FloerTheory.rel_of_isCircleStep`: the stages of a circle step.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy
open scoped Manifold ContDiff
open FloerAnalysis.FlavourLevels HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory

variable {M : Canon.ClosedOrientedManifold 3} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A B : Stage M}

/-- **The carried pair.**  The circles of an admitted stage, carried by a biholomorphism over the
manifold, make an admitted pair on the second surface. -/
theorem exists_isSystemPair_carried
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hside : B.side = A.side) (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface)
    (hmap : B.map ∘ e = A.map) (hw : e '' range A.diagram.w = range B.diagram.w)
    (hd : A.diagram.d = B.diagram.d) :
    ∃ g : B.IsSystemPair (carried e hd A.diagram.lower) (carried e hd A.diagram.upper),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s ∧
        A.diagram.IsPointedDiffeomorphism g.stage.diagram (realDiffeomorph e) := by
  have hla := isDiagramFamily_carried e hw hd (isDiagramFamily_lower A.diagram)
  have hua := isDiagramFamily_carried e hw hd (isDiagramFamily_upper A.diagram)
  have hl : B.BoundsDiscs (closure B.side) (carried e hd A.diagram.lower) := fun i => by
    obtain ⟨F, hF, hFc⟩ := A.placed.lower_null (Fin.cast hd.symm i)
    exact ⟨F, hside ▸ hF, fun ζ u h => (hFc ζ u h).trans (congrFun hmap _).symm⟩
  have hu : B.BoundsDiscs B.sideᶜ (carried e hd A.diagram.upper) := fun i => by
    obtain ⟨F, hF, hFc⟩ := A.placed.upper_null (Fin.cast hd.symm i)
    exact ⟨F, hside ▸ hF, fun ζ u h => (hFc ζ u h).trans (congrFun hmap _).symm⟩
  set W := B.withFamilies hla hua (crosses_carried e hd) hl hu
  have gW := W.isSystemPair_self
  have g : B.IsSystemPair (carried e hd A.diagram.lower) (carried e hd A.diagram.upper) :=
    ⟨rfl, gW.lower, gW.upper, gW.crosses, gW.lower_bounds, gW.upper_bounds⟩
  have he := isPointedDiffeomorphism_of_biholomorph (B := g.stage) e
    (range_carried e hd A.diagram.lower) (range_carried e hd A.diagram.upper) hw
  exact ⟨g, Stage.IsCarried.isAdmissibleFor (A := A) ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞,
    realDiffeomorph e, .refl, he, show id '' A.side = B.side by rw [image_id, hside], hmap⟩ hA, he⟩

/-- **A relation of admitted stages holds at circle steps** when it is symmetric and transitive and
holds of stages that a biholomorphism over the manifold carries to each other, of pairs of systems
on one surface that are isotopic, and of those of which one system slides. -/
theorem rel_of_isCircleStep {R : Stage M → Stage M → Prop} (hsymm : ∀ {A B}, R A B → R B A)
    (htrans : ∀ {A B C : Stage M}, IsSide A.side → IsSide C.side → R A B → R B C → R A C)
    (hover : ∀ {A B : Stage M},
      A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      B.side = A.side → ∀ e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface,
      B.map ∘ e = A.map → A.diagram.IsPointedDiffeomorphism B.diagram (realDiffeomorph e) → R A B)
    (hiso : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      IsSmoothCircleIsotopy (range C.diagram.w) a a' →
      IsSmoothCircleIsotopy (range C.diagram.w) b b' → R g.stage g'.stage)
    (hupper : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ a) = range (range ∘ a') →
      IsSmoothHandleslide (range C.diagram.w) b b' → R g.stage g'.stage)
    (hlower : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ b) = range (range ∘ b') →
      IsSmoothHandleslide (range C.diagram.w) a a' → R g.stage g'.stage)
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (h : Stage.IsCircleStep A B) : R A B := by
  obtain ⟨hside, e, hmap, hw, hmove⟩ := h
  have hd := d_eq_of_equiv e.toHomeomorph hw
  obtain ⟨g, hg, hAg⟩ := exists_isSystemPair_carried hA hside e hmap hw hd
  set g' := B.isSystemPair_self with hg'
  set o := _root_.Manifold.Orientation.ofOther M.orientation
  have he := isPointedDiffeomorphism_of_biholomorph (B := g'.stage)
    (Diffeomorph.refl 𝓘(ℂ) B.diagram.Surface ∞) rfl rfl (image_id _)
  have hBg' : g'.stage.IsAdmissibleFor o f s :=
    Stage.IsCarried.isAdmissibleFor (A := B) ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞,
      realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) _ ∞), .refl, he, image_id _, rfl⟩ hB
  suffices h : R g.stage g'.stage from htrans hA.1 hB.1 (hover hA hg hside e hmap hAg)
    (htrans hg.1 hB.1 h (hsymm (hover hB hBg' rfl (Diffeomorph.refl 𝓘(ℂ) _ ∞) rfl he)))
  have hslide : ∀ {n : ℕ} {γ : Fin n → Circle → B.diagram.Surface}
      {γ' : Fin B.diagram.d → Circle → B.diagram.Surface} (hn : B.diagram.d = n),
      IsSmoothHandleslide (range B.diagram.w) γ γ' →
        IsSmoothHandleslide (range B.diagram.w) (fun i => γ (Fin.cast hn i)) γ' := by
    rintro _ _ _ rfl h
    exact h
  rcases hmove with ⟨Hl, Hu⟩ | ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact hiso B _ _ _ _ g g' hg hBg'
      (FurtherProofs.DInvariant.FarFloer.Signs.isSmoothCircleIsotopy_cast_left Hl hd.symm)
      (FurtherProofs.DInvariant.FarFloer.Signs.isSmoothCircleIsotopy_cast_left Hu hd.symm)
  · exact hupper B _ _ _ _ g g' hg hBg' ((range_carried e hd A.diagram.lower).symm.trans hl)
      (hslide hd.symm hu)
  · exact hlower B _ _ _ _ g g' hg hBg' ((range_carried e hd A.diagram.upper).symm.trans hu)
      (hslide hd.symm hl)

end FloerTheory

end

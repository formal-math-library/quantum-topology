import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinIsotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.StageCarrying

/-!
# Circle steps between admitted stages

At a circle step the biholomorphism of the surfaces carries the circles of the first stage to a
pair of systems on the surface of the second, admitted as the first is.  So the two stages are
matched as soon as admitted pairs on one surface are, when both systems are isotopic off the
basepoint and when one of them slides while the other keeps its circles (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorems 7.3 and 9.5).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.exists_isSystemPair_carried`: the pair of the carried
  circles.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_isCircleStep`: the stages of a circle step.
  -/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV FloerAnalysis.Isotopy

open scoped Manifold ContDiff

open FloerAnalysis.FlavourLevels HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A B : Stage M}

/-- **The carried pair.**  The circles of an admitted stage, carried by a biholomorphism over the
manifold, make an admitted pair on the second surface, and its stage is matched with the first. -/
theorem exists_isSystemPair_carried
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hside : B.side = A.side) (e : A.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B.diagram.Surface)
    (hmap : B.map ∘ e = A.map) (hw : e '' range A.diagram.w = range B.diagram.w)
    (hd : A.diagram.d = B.diagram.d) :
    ∃ g : B.IsSystemPair (carried e hd A.diagram.lower) (carried e hd A.diagram.upper),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s ∧
        StageMatched f s A g.stage := by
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
  have hel := range_carried e hd A.diagram.lower
  have heu := range_carried e hd A.diagram.upper
  have hwg : e '' range A.diagram.w = range g.stage.diagram.w := hw
  have hadm : g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s :=
    Stage.IsCarried.isAdmissibleFor (A := A)
      ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, realDiffeomorph e, .refl,
        isPointedDiffeomorphism_of_biholomorph (B := g.stage) e hel heu hwg,
        show id '' A.side = B.side by rw [image_id, hside], hmap⟩ hA
  exact ⟨g, hadm, stageMatched_of_biholomorph hA hadm hside e hmap hel heu hwg⟩

/-- **The stages of a circle step are matched**, from isotopies of both systems and from slides
of one of them on one surface. -/
theorem stageMatched_of_isCircleStep
    (hiso : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      IsSmoothCircleIsotopy (range C.diagram.w) a a' →
      IsSmoothCircleIsotopy (range C.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hupper : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ a) = range (range ∘ a') →
      IsSmoothHandleslide (range C.diagram.w) b b' → StageMatched f s g.stage g'.stage)
    (hlower : ∀ (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
      (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'),
      g.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      g'.stage.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s →
      range (range ∘ b) = range (range ∘ b') →
      IsSmoothHandleslide (range C.diagram.w) a a' → StageMatched f s g.stage g'.stage)
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
    (h : Stage.IsCircleStep A B) : StageMatched f s A B := by
  obtain ⟨hside, e, hmap, hw, hmove⟩ := h
  have hd := d_eq_of_equiv e.toHomeomorph hw
  obtain ⟨g, hg, hAg⟩ := exists_isSystemPair_carried hA hside e hmap hw hd
  set g' := B.isSystemPair_self with hg'
  set o := _root_.Manifold.Orientation.ofOther M.orientation
  have hBg' : g'.stage.IsAdmissibleFor o f s :=
    Stage.IsCarried.isAdmissibleFor (A := B)
      ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) _ ∞), .refl,
        isPointedDiffeomorphism_of_biholomorph (B := g'.stage)
          (Diffeomorph.refl 𝓘(ℂ) B.diagram.Surface ∞) rfl rfl (image_id _),
        image_id _, rfl⟩ hB
  have hBend : StageMatched f s B g'.stage :=
    stageMatched_of_biholomorph hB hBg' rfl (Diffeomorph.refl 𝓘(ℂ) B.diagram.Surface ∞) rfl rfl
      rfl (image_id _)
  suffices h : StageMatched f s g.stage g'.stage from
    hAg.trans hA.1 hB.1 (h.trans hg.1 hB.1 hBend.symm)
  have hslide : ∀ {n : ℕ} {γ : Fin n → Circle → B.diagram.Surface}
      {γ' : Fin B.diagram.d → Circle → B.diagram.Surface} (hn : B.diagram.d = n),
      IsSmoothHandleslide (range B.diagram.w) γ γ' →
        IsSmoothHandleslide (range B.diagram.w) (fun i => γ (Fin.cast hn i)) γ' := by
    rintro _ _ _ rfl h
    exact h
  rcases hmove with ⟨Hl, Hu⟩ | ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact hiso B _ _ _ _ g g' hg hBg'
      (FarFloer.Signs.isSmoothCircleIsotopy_cast_left Hl hd.symm)
      (FarFloer.Signs.isSmoothCircleIsotopy_cast_left Hu hd.symm)
  · exact hupper B _ _ _ _ g g' hg hBg' ((range_carried e hd A.diagram.lower).symm.trans hl)
      (hslide hd.symm hu)
  · exact hlower B _ _ _ _ g g' hg hBg' ((range_carried e hd A.diagram.upper).symm.trans hu)
      (hslide hd.symm hl)

end FurtherProofs.DInvariant.FloerTheory

end

import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.GuardedTranslate
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.StageDiffeotopy

/-!
# Isotopies match stages

Two admitted pairs on the surface of a stage with isotopic systems give matched stages, once
diffeotopies and guarded fingers do (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 7.3).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_isotopic_of_fingers`: the reduction.
* `FurtherProofs.DInvariant.FloerTheory.stageMatched_of_isotopic_of_guardedFingers`: from guarded
  fingers alone, since placed diagrams along a pointed diffeomorphism are matched in every flavour
  both admit. -/

open Set Function Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- **Admitted pairs of isotopic systems give matched stages**, once diffeotopies and guarded
fingers do. -/
theorem stageMatched_of_isotopic_of_fingers [ConnectedSpace M.carrier]
    (hdiff : ∀ (a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface)
      (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
      (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Φ →
      Carries (Φ 1) a a' → Carries (Φ 1) b b' → StageMatched f s g.stage g'.stage)
    (hfi : IsGuardedFingerInvariant o f s A fun a b a' b' =>
      ∀ (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'), StageMatched f s g.stage g'.stage)
    {a₀ b₀ a₁ b₁ : Fin A.diagram.d → Circle → A.diagram.Surface}
    (g₀ : A.IsSystemPair a₀ b₀) (g₁ : A.IsSystemPair a₁ b₁)
    (hg₀ : g₀.stage.IsAdmissibleFor o f s) (hg₁ : g₁.stage.IsAdmissibleFor o f s)
    (Ha : IsSmoothCircleIsotopy (range A.diagram.w) a₀ a₁)
    (Hb : IsSmoothCircleIsotopy (range A.diagram.w) b₀ b₁) :
    StageMatched f s g₀.stage g₁.stage :=
  (isIsotopyRelation_of_fingers (o := o) (f := f) (s := s)
    (R := fun a b a' b' => ∀ (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b'),
      StageMatched f s g.stage g'.stage) hg₀.1
    (fun _ _ _ _ h g' g => (h g g').symm)
    (fun _ _ _ _ _ _ _ g₂ _ h₁ _ h₃ h h' g g'' =>
      StageMatched.trans h₁.1 h₃.1 (h g g₂) (h' g₂ g''))
    (fun a b a' b' g g' Φ hg hg' hΦ ha hb _ _ => hdiff a b a' b' g g' Φ hg hg' hΦ ha hb)
    hfi).of_isotopic g₀ g₁ hg₀ hg₁ Ha Hb g₀ g₁

/-- **Isotopies match stages**, given matchings across guarded fingers. -/
theorem stageMatched_of_isotopic_of_guardedFingers [ConnectedSpace M.carrier]
    (hfinger : ∀ C : Stage M, IsSide C.side → IsGuardedFingerInvariant o f s C fun a b a' b' =>
      ∀ (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b'), StageMatched f s g.stage g'.stage)
    (C : Stage M) (a b a' b' : Fin C.diagram.d → Circle → C.diagram.Surface)
    (g : C.IsSystemPair a b) (g' : C.IsSystemPair a' b') (hg : g.stage.IsAdmissibleFor o f s)
    (hg' : g'.stage.IsAdmissibleFor o f s)
    (Ha : IsSmoothCircleIsotopy (range C.diagram.w) a a')
    (Hb : IsSmoothCircleIsotopy (range C.diagram.w) b b') :
    StageMatched f s g.stage g'.stage :=
  stageMatched_of_isotopic_of_fingers
    (fun _ _ _ _ h h' _ hh hh' hΦ ha hb =>
      stageMatched_of_isBasedDiffeotopy h h' hh hh' hΦ ha hb)
    (hfinger C hg.1) g g' hg hg' Ha Hb

end FurtherProofs.DInvariant.FloerTheory

end

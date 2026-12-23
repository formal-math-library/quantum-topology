/-
Naturality maps and conjugation involutions carried along a based diffeomorphism.
-/
import Canon.Lemmas.FloerTheory.InvolutiveInvariance.ChainPush
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.StatementNotions.ChainNaturality

/-!
# Naturality maps carried along a based diffeomorphism

A based diffeomorphism carries every move between vertices to a move of the same kind between the
carried vertices, with the same counts.  So it carries naturality maps to naturality maps, and
conjugation involutions to conjugation involutions.

## Main results

* `FurtherProofs.FloerNaturality.areJoinedByRegularChoices_push`: regular choices.
* `FurtherProofs.FloerNaturality.isNaturalityMap_push`: naturality maps.
* `FurtherProofs.FloerNaturality.isConjugationInvolution_push`: conjugation involutions.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FloerVertex StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X X' : BasedThreeManifold} {d : BasedDiffeomorphism X X'} {f : Flavour}
  {s : X.SpinClass} {s' : X'.SpinClass} {n n' : FloerVertex X f s}

/-- The identity of an embedded diagram is that of the carried diagram. -/
theorem isImageDiagram_refl_push {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X'.carrier ∞) (carriedDiagram d D) (carriedDiagram d D')
      h := by
  have e : (d.comp ((BasedDiffeomorphism.id X).comp d.inv)).toDiffeomorph =
      Diffeomorph.refl (𝓡 3) X'.carrier ∞ := Diffeomorph.ext fun p => d.apply_inv_apply p
  exact e ▸ IsImageDiagram.conj (φ := BasedDiffeomorphism.id X) hh

variable (hs : d.PushesForward s s')
include hs

/-- **Choices that are joined by regular ones** are carried to such choices. -/
theorem areJoinedByRegularChoices_push {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {J' : D'.StructurePath} (H : AreJoinedByRegularChoices s D J D' J') :
    AreJoinedByRegularChoices s' (carriedDiagram d D) J (carriedDiagram d D') J' := by
  obtain ⟨hadm, E, K, h, F, h0, h1, hK, hL, hj, hJ⟩ := H
  let c : ((C : AnalyticDiagram X.orientation) × C.StructurePath) →
      (C : AnalyticDiagram X'.orientation) × C.StructurePath := fun P =>
    ⟨carriedDiagram d P.1, P.2⟩
  refine ⟨isAdmissibleFor_pushforwardDiagram hadm d.toDiffeomorph d.preserves hs,
    fun t => carriedDiagram d (E t), K, h, F, congrArg c h0, congrArg c h1, fun t ht => ?_, hL, hj,
    hJ⟩
  obtain ⟨⟨himg, hrest⟩, hn, hreg⟩ := hK t ht
  exact ⟨⟨isImageDiagram_refl_push himg, hrest⟩, hn,
    (spinGenerators_pushforwardDiagram (E t) d.toDiffeomorph d.preserves hs).symm ▸ hreg⟩

/-- **Naturality maps are carried to naturality maps.** -/
theorem isNaturalityMap_push {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsNaturalityMap n n' φ) :
    IsNaturalityMap (n.push d hs) (n'.push d hs) (pushHom hs φ) := by
  induction h with
  | refl n =>
    rw [pushHom_id]
    exact .refl _
  | lower σ φ hφ =>
    refine .lower (σ.push hs) _ ?_
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | upper σ φ hφ =>
    refine .upper (σ.push hs) _ ?_
    obtain ⟨G, hG, hG', hGm⟩ := hφ
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      AreHomotopic.push_levelMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | @stabilisation n n' K hsa hK ε J' stretched long φ hφ =>
    exact .stabilisation (n := n.push d hs) (n' := n'.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hK.push hs) ε J'
      stretched.push (long.push hs) _ (IsStabilisationChainMap.push hs hφ)
  | @diffeomorphism n n' ψ hψ h hh φ hφ =>
    exact .diffeomorphism (n := n.push d hs) (n' := n'.push d hs) (d.comp (ψ.comp d.inv))
      (hψ.conj d) h ⟨hh.1.conj, hh.2⟩ _ (AreHomotopic.push_levelMap hs hφ _ fun _ _ _ => rfl)
  | @continuation n J hJ φ hφ =>
    obtain ⟨U, hU, T, K, hK, hreg, hom⟩ := hφ
    rw [continuationChainMap_eq_levelMap] at hom
    refine .continuation (n := n.push d hs) (J := J) (hJ := hJ) _ ⟨U, hU, T, K, hK, hreg, ?_⟩
    rw [continuationChainMap_eq_levelMap (n.push d hs).diagram f s' K]
    exact AreHomotopic.push_levelMap hs hom _ fun _ _ _ => rfl
  | @perturbation n n' hp h hh φ hφ =>
    exact .perturbation (n := n.push d hs) (n' := n'.push d hs)
      (areJoinedByRegularChoices_push hs hp) h (isImageDiagram_refl_push hh) _
      (AreHomotopic.push_levelMap hs hφ _ fun _ _ _ => rfl)
  | symm _ ψ hψ ih => exact ih.symm _ (IsHomotopyInverse.push hs hψ)
  | @trans n n' n'' φ φ' _ _ ih ih' =>
    rw [pushHom_comp (n' := n')]
    exact ih.trans ih'

/-- **Conjugation involutions are carried to conjugation involutions.** -/
theorem isConjugationInvolution_push {ι : n.Chains →ₗ[ZMod 2] n.Chains}
    (hι : IsConjugationInvolution n n ι) :
    IsConjugationInvolution (n.push d hs) (n.push d hs) (pushHom hs ι) := by
  obtain ⟨hconj, -, m, h, Φ, hc, hΦ, hom⟩ := hι
  refine ⟨IsCarriedBy.conj_eq (Φ := d.toDiffeomorph) hs hconj, rfl, m.push d hs, h, pushHom hs Φ,
    IsConjugate.push hs hc, isNaturalityMap_push hs hΦ, ?_⟩
  have h' := AreHomotopic.push hs hom
  rw [pushHom_comp (n' := m), pushHom_conjugationIso hs hconj hc] at h'
  exact h'

end FurtherProofs.FloerNaturality

end

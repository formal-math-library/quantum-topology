/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherProofs.PushForward.FixedOrigin
import Canon.Lemmas.FurtherProofs.PushForward.LinearActions
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Surface
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableMultiple
import Canon.Lemmas.FurtherProofs.PushForward.TubePush

/-!
# From the thickened outgoing circles to the circles

The push-forward of the product of a class of functions near the units of the outgoing circles with
a Thom class is the Thom image of the push-forward of the class.  So if it is zero at an element `t`
of a connected commutative group, then the class on the circles is.

## Main results

* `KTheory.ConjugationTwisting.isZeroAlong_of_isPush_outgoingTube`
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection continuousSMul_tube
  continuousSMul_incomingTube continuousSMul_circles continuousSMul_connection
  continuousSMul_source continuousSMul_target

/-- **From the thickened outgoing circles to the circles**: a class that is a push-forward from the
units of the outgoing circles is zero at `t` if its Thom image is. -/
theorem isZeroAlong_of_isPush_outgoingTube {A n : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CompactSpace A] [ConnectedSpace A] [IsMulCommutative A] [Fintype n]
    [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {g p m d : ℕ}
    {K P Q₀ Q' : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace Q₀] [MulAction (Fin (m + 1) → G) Q₀]
    [TopologicalSpace Q'] [MulAction (Fin (m + 1) → G) Q']
    {τ : CompactOperatorBundle G (Conjugation G) K P} {T : PowerSystem τ d} {ε : ℝ}
    (hε : IsOpenEmbedding (circlesTube G d ε (m + 1)).1)
    (hchar : ∀ χ : (Fin (m + 1) → G) →* Circle, Continuous χ → χ = 1)
    {u₁ : ScalarK (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)}
    (hu₁ : u₁ ∈ (trivialTwisting (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d) ℂ).twistedK)
    {E : T.CirclesK (m + 1)} (hE : (T.twisting (m + 1)).IsStablePush hε u₁ E.val)
    {σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
      (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) K Q₀}
    {τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) K Q'}
    (ν : Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : (Fin (m + 1) → G) →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    (S : SpinorModule (Fin (m + 1) → G) (TargetNormal G g p m d) targetForm)
    {u' : ScalarK (Fin (m + 1) → G) ((Fin (m + 1) → ThomSpace G d) × TargetNormal G g p m d)}
    (hu' : (trivialPairing (Fin (m + 1) → G) (Fin (m + 1) → ThomSpace G d)
      (TargetNormal G g p m d)).IsProduct u₁ S.thomClass u')
    (hJ' : IsOpenEmbedding (outgoingTube G g p m d ε).1)
    (D' : (τ'.pullback (compFst (V := TargetNormal G g p m d)
      (circlesId G d (m + 1)))).PointFrames (outgoingTube G g p m d ε)) {z : _}
    (hz : D'.IsPush hJ' u' z) {φ : A →ₜ* (Fin (m + 1) → G)} {t : A}
    {f : equivariantK0 (1 : A →* (ℂ →ₐ[ℂ] ℂ))}
    (h : (τ'.pullback (compFst (V := TargetNormal G g p m d)
      (circlesId G d (m + 1)))).IsZeroAlong φ t f z) :
    (T.twisting (m + 1)).IsZeroAlong φ t f E.val := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction (Fin (m + 1) → G) Z],
      IsHomeomorph (EquivariantMap.fst : EquivariantMap (Fin (m + 1) → G)
        (Z × WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  have h₀ := hc₀.augmentation_eq_zero
  obtain ⟨E', hE'⟩ := (ν.existsUnique_isProduct hfst E.2 h₀).exists
  have hE₁ := hE'.augmentation_product
  -- a multiple in which the class on the circles is a push-forward, and its Thom image
  obtain ⟨Q₁, _, _, σ₁, c₁, R, _, _, ρ, α, D, E₁, hc₁, hE₁', hD⟩ := hE.mul hu₁ ν hc₀ hE'
  have h₁ := hc₁.augmentation_eq_zero
  obtain ⟨Z, hZ⟩ := ((ρ.scalarPairing (circlesId G d (m + 1))).existsUnique_isProduct
    IsHomeomorph.id (pullbackK0_mem_twistedK _ _ isProperMap_id hE₁'.augmentation_product)
      S.augmentation_thomClass_eq_zero).exists
  obtain ⟨hJ, D₂, hD₂⟩ := exists_isPush_outgoingTube hD hZ hu'
  -- the same multiple of the given class
  have hu₂ := hu'.augmentation_product
  obtain ⟨w, hw, hwz⟩ := id hz
  have hz₀ : (τ'.pullback (compFst (V := TargetNormal G g p m d)
      (circlesId G d (m + 1)))).augmentation z = 0 := hwz ▸
    D'.isBundleMap.push_mem_twistedK _ hw.augmentation_product
  obtain ⟨z', hz'⟩ := ((α.comap (compFst (V := TargetNormal G g p m d)
    (circlesId G d (m + 1)))).existsUnique_isProduct hfst hz₀ h₁).exists
  obtain ⟨D₃, hD₃⟩ := D'.exists_mul hJ' hc₁ (α.comap _)
  have hZz : Z = z' := hD₂.eq_of_frames (fun g r v => Prod.ext
    (funext fun i => smul_comm (g i) r (v.1 i)) (smul_comm g r v.2)) hchar rfl hu₂
    (hD₃ hu₂ hz hz')
  have h₂ := (isZeroAlong_iff_of_isProduct hc₁ _ hz₀ hz').2 h
  have h₃ : (ρ.pullback (circlesId G d (m + 1))).IsZeroAlong φ t f
      (ρ.pullbackK0 (circlesId G d (m + 1)) isProperMap_id E₁) := .of_isThomImage hZ (hZz ▸ h₂)
  exact (isZeroAlong_iff_of_isProduct hc₀ ν E.2 hE').1 ((isZeroAlong_iff_of_isProduct hc₁ α hE₁
    hE₁').1 (isZeroAlong_of_pullbackK0_id (fun _ => rfl) isProperMap_id h₃))

end KTheory.ConjugationTwisting

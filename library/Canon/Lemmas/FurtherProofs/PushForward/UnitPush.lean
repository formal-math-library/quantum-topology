/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedOrigin
import Canon.Lemmas.FurtherProofs.PushForward.StableCompare
import Canon.Lemmas.FurtherProofs.PushForward.UnitClass

/-!
# Push-forwards from the unit element in multiples of a twisting

The push-forward of the Thom class along the tube around the unit element exists only in a multiple
of the twisting.  There is a multiple with a section of frames near the unit element, in which it
becomes the push-forward of the trivial representation from the unit element.

## Main results

* `FurtherProofs.PushForward.eq_of_isStablePush_unitTube`: there is one such push-forward.
* `FurtherProofs.PushForward.exists_isPushforwardOfSplitClass_of_isStablePush`: the multiple.
-/

noncomputable section

open Topology KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ} {S : SpinOrientation G d} {ε : ℝ}
  {hε : IsOpenEmbedding (unitTube G d ε).1}

/-- **There is one push-forward of the Thom class** along the tube around the unit element. -/
theorem eq_of_isStablePush_unitTube (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    {x y : τ.TwistedKDegree d} (hx : (τ.suspension d).IsStablePush hε S.lie.thomClass x.val)
    (hy : (τ.suspension d).IsStablePush hε S.lie.thomClass y.val) : x = y := by
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
  have hlin : ∀ (g : G) (t : ℝ) (v : ThomSpace G d), g • (t • v) = t • (g • v) := fun g t v =>
    Prod.ext (adjoint_smul_comm t g v.1).symm rfl
  have hu := S.lie.augmentation_thomClass_eq_zero
  have h := hx.eq_smul (ε := 1) hu hu (fun P _ _ τ D D' z z' h h' =>
    (h.eq_of_frames hlin hchar rfl hu h').trans (one_smul ℤ z').symm) hy
  exact Subtype.ext (h.trans (one_smul ℤ y.val))

/-- **In a multiple of the twisting with a section of frames near the unit element** the
push-forward of the Thom class along the tube is the push-forward of the trivial representation. -/
theorem exists_isPushforwardOfSplitClass_of_isStablePush [SimplyConnectedSpace G]
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) (hK : ¬ FiniteDimensional ℂ K) (hε₀ : 0 < ε)
    {x : τ.TwistedKDegree d} (hx : (τ.suspension d).IsStablePush hε S.lie.thomClass x.val) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (τ' : CompactOperatorBundle G (Conjugation G) K Q)
      (ν : Pairing τ σ₀ τ' EquivariantMap.fst) (p : Q) (π : G →* unitary (K →L[ℂ] K))
      (s : lieSubmodule G → Q) (w : τ'.TwistedKDegree d),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      (∀ v, Continuous fun g => (π g : K →L[ℂ] K) v) ∧ IsFrameSection τ' ε p π s ∧
      IsPushforwardOfSplitClass τ' S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) w ∧
      (ν.comap (EquivariantMap.fst : EquivariantMap G
        (Suspended G (Conjugation G) d) (Conjugation G))).IsProduct x.val c₀ w.val := by
  have hst := exists_stableFrameSection hK τ ε hε₀
  obtain ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, p, π, s, hc₀, hπ, hs⟩ := hst
  have hz := exists_isPush_unitTube hs hε₀ hπ hchar S hε
  obtain ⟨z, D, hz, hD⟩ := hz
  have hM : ∃ M : τ.TwistedKDegree d ≃+ τ'.TwistedKDegree d, ∀ x z,
      M x = z ↔ (ν.comap (EquivariantMap.fst : EquivariantMap G
        (Suspended G (Conjugation G) d) (Conjugation G))).IsProduct x.val c₀ z.val :=
    Pairing.exists_addEquiv _ hc₀
  obtain ⟨M, hM⟩ := hM
  have hy := (hM (M.symm z) z).1 (M.apply_symm_apply z)
  have hxy : x = M.symm z := eq_of_isStablePush_unitTube hchar hx
    ⟨Q₀, _, _, σ₀, c₀, _, _, _, τ'.suspension _, ν.comap _, D, z.val, hc₀, hy, hD⟩
  exact ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, p, π, s, z, hc₀, hπ, hs, hz, hxy ▸ hy⟩

end FurtherProofs.PushForward

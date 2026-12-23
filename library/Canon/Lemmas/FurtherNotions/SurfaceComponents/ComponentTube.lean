/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceMap
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SpinorTube
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubePush
import Canon.Lemmas.FurtherProofs.PushForward.PushPullExists
import Canon.Lemmas.FurtherProofs.PushForward.TubeActions

/-!
# The tube of a connected surface

## Main results

* `FurtherNotions.SurfaceComponents.exists_componentTube`: **classes on the incoming circles of a
  connected surface have images** along its tube.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieAlgebra.IsKilling
  FurtherProofs.PushForward Topology
open scoped Matrix.Norms.L2Operator

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance] isTopologicalAddGroup_sourceNormal continuousSMul_sourceNormal
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction circlesSMul connectionSMul sourceSMul targetSMul
  continuousSMul_circles continuousSMul_connection continuousSMul_source continuousSMul_target

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

variable {g p m d : ℕ} {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
  {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
    (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- All classes on the incoming circles have images along the tube of a connected surface, which are
values of pull-back and push-forward. -/
theorem exists_componentImage (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (hK : ¬ FiniteDimensional ℂ K)
    {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)
    (O : NormalSpinors G g p m d) {δ : ℝ} (hδ : 0 < δ) (hs : IsSurfaceTube π j hj)
    (hjδ : ∀ y, ((j.1 y).1 0).1.out =
      y.1.1.headHolonomy * expGroup (squeeze δ (liePoint y.2.out.2.1))) (x : T.CirclesK p) :
    ∃ y : T.CirclesK (m + 1), IsTubePush T O x y ∧
      IsStableTubeImage (inSystem T) (T.twisting (m + 1)) hj O.source.thomClass O.target.thomClass
        (inPull T x.val) y.val := by
  classical
  have h₁ := LieStrata.exists_isCompactFrame hG
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := h₁
  have : SimplyConnectedSpace G := simplyConnectedSpace_group hG.simplyConnectedSpace
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_group
  have : SimplyConnectedSpace (Fin (m + 1) → G) :=
    QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi
  have h₂ := exists_tubeTwisting hK T hδ hs hjδ
  obtain ⟨Q₀, i₁, i₂, σ₀, Q', i₃, i₄, τ', ν', Q, i₅, i₆, σ, ν, ⟨μ⟩⟩ := h₂
  have hfst : ∀ {X : Type} [TopologicalSpace X],
      IsHomeomorph fun q : X × WithTrivialAction (Fin (m + 1) → G) PUnit.{1} => q.1 :=
    fun {X} _ => (Homeomorph.prodUnique X _).isHomeomorph
  have h₃ := σ₀.existsUnique_isSplitRepresentationClass
    (1 : (Fin (m + 1) → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨c₀, hc₀, -⟩ := h₃
  have hx : inPull T x.val ∈ (inSystem (g := g) (m := m) T).twistedK :=
    CompactOperatorBundle.pullbackK0_mem_twistedK _ _ _
      (CompactOperatorBundle.alongK0_mem_twistedK _ _ x.2)
  have h₄ := ν.existsUnique_isProduct hfst hx hc₀.augmentation_eq_zero
  obtain ⟨c, hc, -⟩ := h₄
  have h₅ := μ.existsUnique_isProduct IsHomeomorph.id hc.augmentation_product
    O.source.augmentation_thomClass_eq_zero
  obtain ⟨v, hv, -⟩ := h₅
  have h₆ := exists_isThomImage_isProduct ν' hc₀ (circlesId G d (m + 1))
    IsHomeomorph.id isProperMap_id (τ'.existsUnique_isThomImage_pi hF (circlesId G d (m + 1))
      O.target ⟨_, τ'.pushOpen_mem_twistedK _ (CompactOperatorBundle.compFst
        (V := TargetNormal G g p m d) (circlesId G d (m + 1))) j (fun _ => rfl) hj
          hv.augmentation_product⟩)
  obtain ⟨y, hy, y', hyy', hz⟩ := h₆
  exact ⟨⟨y, hy⟩, ⟨Q₀, i₁, i₂, σ₀, c₀, Q', i₃, i₄, τ', ν', y', Q, i₅, i₆, σ, ν, c, π, j, hj, _,
    hc₀, hyy', hc, hs, ⟨μ, v, hv, rfl⟩, hz⟩, Q₀, i₁, i₂, σ₀, c₀, Q, i₅, i₆, σ, ν, c, Q', i₃, i₄,
    τ', ν', y', hc₀, hc, hyy', isTubeImage_of_isTubularPushforward (fun _ => rfl) isProperMap_id
      ⟨μ, v, hv, rfl⟩ hz⟩

/-- **The tube of a connected surface** lies over the restriction to the outgoing circles, and all
classes on the incoming circles have images along it, which are values of pull-back and
push-forward. -/
theorem exists_componentTube (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (O : NormalSpinors G g p m d) :
    ∃ D : SpinorTube (Fin (m + 1) → G) (SuspendedConnection G g p m d) (CirclePower G d (m + 1)),
      (∀ y k, ((D.map.1 (y, 0)).1 k).1 = (SurfaceConnection.outMap G g p m).1 y.1 k) ∧
      ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
        [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
        (T : PowerSystem τ d), ¬ FiniteDimensional ℂ K → ∀ x : T.CirclesK p,
          ∃ y : T.CirclesK (m + 1), IsTubePush T O x y ∧
            D.IsImage (inSystem T) (T.twisting (m + 1)) (inPull T x.val) y.val := by
  have h := exists_squeezedEmbedding (G := G) (g := g) (p := p) (m := m) (d := d)
  obtain ⟨π, j, hj, δ, hδ, hs, hjδ⟩ := h
  refine ⟨⟨SourceNormal G g p m d, sourceForm, O.source, TargetNormal G g p m d, targetForm,
    O.target, j, hj⟩, fun y k => ?_, fun T hK x => exists_componentImage hG hK T O hδ hs hjδ x⟩
  have h := congrFun (hs.zero y.1 (WithTrivialAction.mk ((vectorBlocks d p).symm y.2.out))) k
  have hy : (connectionBlocks G g p m d).1
      (y.1, WithTrivialAction.mk ((vectorBlocks d p).symm y.2.out)) = y :=
    Prod.ext rfl ((vectorBlocks d p).apply_symm_apply y.2.out)
  rw [hy] at h
  refine Eq.trans ?_ h
  exact (congrArg (fun w : CirclePower G d (m + 1) => (w k).1)
    (((isHomeomorph_circlesMap G d (m + 1)).homeomorph _).apply_symm_apply (j.1 (y, 0)).1)).symm

end FurtherNotions.SurfaceComponents

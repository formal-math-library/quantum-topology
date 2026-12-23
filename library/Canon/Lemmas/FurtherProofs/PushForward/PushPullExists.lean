/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting
import Canon.Lemmas.FurtherProofs.PushForward.ThomImage
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.ConnectionTwisting

/-!
# Push-forwards along the correspondence of a surface exist

## Main results

* `FurtherProofs.PushForward.exists_isTubePush`
-/

noncomputable section

open Topology Set KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section general

open CompactOperatorBundle

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P)

/-- **The pull-back along a homeomorphism is surjective on the twisted groups.** -/
theorem exists_pullbackK0_eq (f : EquivariantMap G Y X) (hf : IsHomeomorph f.1)
    (hfp : IsProperMap f.1) {w : equivariantK0 (τ.pullback f).action}
    (hw : w ∈ (τ.pullback f).twistedK) :
    ∃ y ∈ τ.twistedK, τ.pullbackK0 f hfp y = w := by
  have hb := τ.isBundleMap_pullback f
  have hi := (hb.isOpenEmbedding hf.isOpenEmbedding).injective
  refine ⟨hb.push hf.isOpenEmbedding w, hb.push_mem_twistedK _ hw,
    (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun r => ?_) w).trans
      (k0_map_id _ w)⟩
  have h : ((τ.pullbackUnit f hfp).comp (sectionUnitMap (hb.extendSection hf.isOpenEmbedding))) =
      AlgHom.id ℂ _ := Unitization.algHom_ext'' fun s => by
    simpa [pullbackUnit, sectionUnitMap] using Subtype.ext (funext fun q => hi.extend_apply s.1 0 q)
  exact DFunLike.congr_fun h r

/-- A Thom isomorphism after multiplication with a twisting of a point. -/
theorem exists_isThomImage_isProduct {X Y V H₁ H₂ H P₁ P₂ P : Type*} [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [Unique Y] [MulAction G Y]
    [ContinuousSMul G Y] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
    [ContinuousSMul G V] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [Nontrivial H₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H₁ P₁}
    {σ₀ : CompactOperatorBundle G Y H₂ P₂} {τ' : CompactOperatorBundle G X H P}
    (ν : Pairing τ σ₀ τ' EquivariantMap.fst) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    (f : EquivariantMap G X X) (hf : IsHomeomorph f.1) (hfp : IsProperMap f.1) {q : V → ℝ}
    {S : SpinorModule G V q} {z : (τ'.pullback (compFst (V := V) f)).twistedK}
    (hz : ∃! y : (τ'.pullback f).twistedK, τ'.IsThomImage f S y z) :
    ∃ y ∈ τ.twistedK, ∃ y', ν.IsProduct y c₀ y' ∧
      τ'.IsThomImage f S (τ'.pullbackK0 f hfp y') z :=
  let ⟨w, hw, _⟩ := hz
  let ⟨y', hy', h⟩ := exists_pullbackK0_eq τ' f hf hfp w.2
  let ⟨y, hy, _⟩ := existsUnique_isProduct_point ν hc₀ hy'
  ⟨y, hy.1, y', hy.2, h ▸ hw⟩

end general

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {L : Type} [LieRing L] [LieAlgebra ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

/-- **A class on the incoming circles has a push-forward** to the outgoing circles. -/
theorem exists_isTubePush [CompactSpace G] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {K P : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] (hK : ¬ FiniteDimensional ℂ K)
    {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ} (T : PowerSystem τ d) {g p m : ℕ}
    (O : NormalSpinors G g p m d) (x : T.CirclesK p) :
    ∃ y : T.CirclesK (m + 1), IsTubePush T O x y := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := LieStrata.exists_isCompactFrame hG
  have : SimplyConnectedSpace G := simplyConnectedSpace_group hG.simplyConnectedSpace
  have : LocallyPathConnectedSpace G := locallyPathConnectedSpace_group
  obtain ⟨Q₀, i₁, i₂, σ₀, Q', i₃, i₄, τ', ν', Q, i₅, i₆, σ, ν, π, j, hj, hs, ⟨μ⟩⟩ :=
    exists_connectionTwisting hK T g p m
  have : SimplyConnectedSpace (Fin (m + 1) → G) :=
    QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi
  have hfst : ∀ {X : Type} [TopologicalSpace X],
      IsHomeomorph fun q : X × WithTrivialAction (Fin (m + 1) → G) PUnit.{1} => q.1 :=
    fun {X} _ => (Homeomorph.prodUnique X _).isHomeomorph
  obtain ⟨c₀, hc₀, -⟩ := σ₀.existsUnique_isSplitRepresentationClass
    (1 : (Fin (m + 1) → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  have hx : inPull T x.val ∈ (inSystem (g := g) (m := m) T).twistedK :=
    CompactOperatorBundle.pullbackK0_mem_twistedK _ _ _
      (CompactOperatorBundle.alongK0_mem_twistedK _ _ x.2)
  obtain ⟨c, hc, -⟩ := ν.existsUnique_isProduct hfst hx hc₀.augmentation_eq_zero
  obtain ⟨v, hv, -⟩ := μ.existsUnique_isProduct IsHomeomorph.id hc.augmentation_product
    O.source.augmentation_thomClass_eq_zero
  obtain ⟨y, hy, y', hyy', hz⟩ := exists_isThomImage_isProduct ν' hc₀ (circlesId G d (m + 1))
    IsHomeomorph.id isProperMap_id (τ'.existsUnique_isThomImage_pi hF (circlesId G d (m + 1))
      O.target ⟨_, τ'.pushOpen_mem_twistedK _ (CompactOperatorBundle.compFst
        (V := TargetNormal G g p m d) (circlesId G d (m + 1))) j (fun _ => rfl) hj
          hv.augmentation_product⟩)
  exact ⟨⟨y, hy⟩, Q₀, i₁, i₂, σ₀, c₀, Q', i₃, i₄, τ', ν', y', Q, i₅, i₆, σ, ν, c, π, j, hj, _, hc₀,
    hyy', hc, hs, ⟨μ, v, hv, rfl⟩, hz⟩

end FurtherProofs.PushForward

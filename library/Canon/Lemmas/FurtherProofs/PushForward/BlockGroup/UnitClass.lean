/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Trivialisation.FrameSection
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.Twisting
import Canon.Lemmas.FurtherProofs.PushForward.LinearActions
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull
import Canon.Lemmas.FurtherProofs.PushForward.StableCompare
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# The push-forward from the units of several circles

The push-forward of the Thom class from the units of `k` circles is, up to a sign, the push-forward
from the unit of the group of block diagonal matrices with `k` blocks.

## Main results

* `KTheory.SpinorModule.isFreeGenerator_thomClass_of_isSimplyConnected`: the Thom classes of a
  simply connected compact group are free generators.
* `KTheory.CompactOperatorBundle.IsStablePush.exists_pullClass_eq_units_smul`: push-forwards for
  two groups.
* `FurtherProofs.PushForward.exists_pullClass_eq`: **the push-forward from the units.**
-/

noncomputable section

open Topology LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

namespace KTheory

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

open CompactOperatorBundle LieAlgebra LieStrata in
/-- **The Thom class of a simply connected compact group** is a free generator. -/
theorem SpinorModule.isFreeGenerator_thomClass_of_isSimplyConnected
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {V : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
    (S : SpinorModule G V q) : IsFreeGenerator S.thomClass := by
  classical
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := exists_isCompactFrame hG
  obtain ⟨C, hC, hL⟩ := hF.exists_coherentStates
  have hS := S.isClosedEmbedding_clifford
  have := hS.isEmbedding.t2Space
  have := hS.isInducing.topologicalAddGroup S.clifford
  have := hS.isInducing.continuousSMul continuous_id fun {c v} => map_smul S.clifford c v
  have := S.finiteDimensional
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  refine S.isFreeGenerator_thomClass fun f z => existsUnique_isThomImage _ f S
    (SpinorModule.thomHom_bijective_of_range (m := 1) (T := hF.torusGroup)
      (ι := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype)
      (continuous_subtype_val.comp continuous_subtype_val) toMatrix_injective
      hF.isCompact_torusGroup.isClosed (isConnected_range hF.continuous_torusElement).isPreconnected
      (fun s hs t ht => hF.commute_of_mem_torusGroup hs ht) hC (fun g hg => ?_) Finset.univ
      (MonoidHom.pi fun _ => MonoidHom.id G) (continuous_pi fun _ => continuous_id)
      (fun _ _ h => congrFun h 0) (fun u => ?_) S _) z
  · obtain ⟨x, rfl⟩ := hL g hg
    exact hF.torusElement_mem x
  · exact iff_of_true ⟨u 0, funext fun i => congrArg u (Subsingleton.elim 0 i)⟩ (by simp)

namespace CompactOperatorBundle

/-- **Push-forwards of free generators from representations that meet at a fixed point** agree up
to a sign. -/
theorem IsStablePush.exists_eq_units_smul
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {V V' Z : Type} [TopologicalSpace V] [T2Space V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V] [MulAction G V]
    [ContinuousSMul G V] (hlin : ∀ g : G, IsLinearMap ℝ fun v : V => g • v)
    [TopologicalSpace V'] [T2Space V'] [AddCommGroup V'] [Module ℝ V'] [IsTopologicalAddGroup V']
    [ContinuousSMul ℝ V'] [FiniteDimensional ℝ V'] [MulAction G V'] [ContinuousSMul G V']
    (hlin' : ∀ g : G, IsLinearMap ℝ fun v : V' => g • v)
    [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
    {J : EquivariantMap G V Z} {hJ : IsOpenEmbedding J.1} {J' : EquivariantMap G V' Z}
    {hJ' : IsOpenEmbedding J'.1} (h0 : J.1 0 = J'.1 0) {u : ScalarK G V} {u' : ScalarK G V'}
    (hu : IsFreeGenerator u) (hu' : IsFreeGenerator u') {H P : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G Z H P} {z z' : equivariantK0 τ.action}
    (h : τ.IsStablePush hJ u z) (h' : τ.IsStablePush hJ' u' z') : ∃ η : ℤˣ, z = (η : ℤ) • z' := by
  have := hG.simplyConnectedSpace
  obtain ⟨η, hη⟩ := exists_isPush_eq_of_eqvGen (fun g => (hlin g).map_smul) hu.1 hJ' hlin'
    (exists_scalarPush_eq hG (fun g => (hlin' g).map_smul) hu'.1 hu.1
      (fun z hz => (hu.2 z hz).exists.imp fun _ => Eq.symm)
      (fun z hz => (hu'.2 z hz).exists.imp fun _ => Eq.symm)
      fun r hr => (hu'.2 0 (zero_mem _)).unique hr (by rw [map_zero, AddMonoidHom.zero_apply]))
    (fun χ hχ => QuantisationTheory.SurfaceCorrespondence.character_eq_one χ hχ) hu'.1
    (J := fun _ : Unit => J) (fun _ => hJ) (fun _ => ⟨0, h0.symm⟩) fun _ _ => .refl _
  exact ⟨η, h.eq_smul hu.1 hu'.1 (fun P _ _ τ D D' z z' => hη () H P τ D D' z z') h'⟩

/-- **Push-forwards for two groups.**  The pull-back of a push-forward from a fixed point is, up to
a sign, the push-forward from the same point. -/
theorem IsStablePush.exists_pullClass_eq_units_smul
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {Γ V V' X X' H P P' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [TopologicalSpace V] [T2Space V] [AddCommGroup V] [Module ℝ V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V] [MulAction Γ V]
    [ContinuousSMul Γ V] (hlin : ∀ γ : Γ, IsLinearMap ℝ fun v : V => γ • v)
    [TopologicalSpace V'] [T2Space V'] [AddCommGroup V'] [Module ℝ V'] [IsTopologicalAddGroup V']
    [ContinuousSMul ℝ V'] [FiniteDimensional ℝ V'] [MulAction G V'] [ContinuousSMul G V']
    (hlin' : ∀ g : G, IsLinearMap ℝ fun v : V' => g • v)
    [TopologicalSpace X] [T2Space X] [MulAction Γ X] [ContinuousSMul Γ X]
    [TopologicalSpace X'] [T2Space X'] [MulAction G X'] [ContinuousSMul G X']
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction Γ P] [TopologicalSpace P'] [MulAction G P']
    {τ : CompactOperatorBundle Γ X H P} {τ' : CompactOperatorBundle G X' H P'} {ψ : G →ₜ* Γ}
    {f : X' ≃ₜ X} {F : P' → P} (hb : IsBundleMapAlong ψ.toMonoidHom τ' τ f F)
    {J : EquivariantMap Γ V X} (hJ : IsOpenEmbedding J.1)
    {J' : EquivariantMap G V' X'} (hJ' : IsOpenEmbedding J'.1) (h0 : f (J'.1 0) = J.1 0)
    {u : ScalarK Γ V} (hu : IsFreeGenerator (scalarPull (W := Along ψ V) (v := Along.out)
      (map_continuous ψ) isProperMap_id (fun _ _ => rfl) u)) {u' : ScalarK G V'}
    (hu' : IsFreeGenerator u') {E : equivariantK0 τ.action} {x : equivariantK0 τ'.action}
    (hE : τ.IsStablePush hJ u E) (hx : τ'.IsStablePush hJ' u' x) :
    ∃ η : ℤˣ, hb.pullClass f.isClosedEmbedding.isProperMap (map_continuous ψ) E = (η : ℤ) • x := by
  have hfg (g : G) (x : X') : f (g • x) = ψ g • f x := by
    obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    rw [← τ'.proj_smul, ← hb.proj_map, hb.map_smul, τ.proj_smul, hb.proj_map]
    rfl
  let J₁ : EquivariantMap G (Along ψ V) X' := ⟨⟨fun v => f.symm (J.1 v.out),
    f.symm.continuous.comp J.1.continuous⟩, fun g v => f.symm_apply_eq.2
      ((J.2 (ψ g) v.out).trans ((congrArg (ψ g • ·) (f.apply_symm_apply _).symm).trans
        (hfg g _).symm))⟩
  have hJ₁ : IsOpenEmbedding J₁.1 := f.symm.isOpenEmbedding.comp hJ
  have h := hE.pull (map_continuous ψ) hb f.isClosedEmbedding.isProperMap (v := Along.out)
    (isProperMap_id (X := V)) (fun _ _ => rfl) hJ₁ (fun v => f.apply_symm_apply _)
    fun x ⟨v, hv⟩ => ⟨Along.mk ψ v, f.symm_apply_eq.2 hv⟩
  have : IsTopologicalAddGroup (Along ψ V) := ‹IsTopologicalAddGroup V›
  have : ContinuousSMul ℝ (Along ψ V) := ‹ContinuousSMul ℝ V›
  have : FiniteDimensional ℝ (Along ψ V) := ‹FiniteDimensional ℝ V›
  exact IsStablePush.exists_eq_units_smul hG (V := Along ψ V)
    (fun g => hlin (ψ g)) hlin' (f.symm_apply_eq.2 h0.symm) hu hu' h hx

end CompactOperatorBundle

end KTheory

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
open QuantisationTheory.SurfaceCorrespondence

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  tubeAction tubeSMul circlesSMul continuousSMul_tube continuousSMul_circles

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d k : ℕ}

/-- The group acts by linear maps on its Lie algebra times `ℝ^d`. -/
theorem isLinearMap_thom (g : G) : IsLinearMap ℝ fun v : ThomSpace G d => g • v :=
  ⟨fun v w => Prod.ext (smul_add g v.1 w.1) rfl, fun c v => Prod.ext (smul_comm g c v.1) rfl⟩

/-- So do its powers. -/
theorem isLinearMap_tube (g : Fin k → G) :
    IsLinearMap ℝ fun v : Fin k → ThomSpace G d => g • v :=
  ⟨fun v w => funext fun i => (isLinearMap_thom (g i)).map_add (v i) (w i),
    fun c v => funext fun i => (isLinearMap_thom (g i)).map_smul c (v i)⟩

variable [CompactSpace G]

/-- The units of the circles. -/
theorem blockCircles_unitTube_zero [CompactSpace (blockGroup G (Fin k))] (ε ε' : ℝ) :
    blockCircles G d k ((unitTube (blockGroup G (Fin k)) (k * d) ε').1 0) =
      (circlesTube G d ε k).1 0 := by
  have h (m : Type) [Fintype m] [DecidableEq m] (Γ : Subgroup (Matrix.unitaryGroup m ℂ))
      [CompactSpace Γ] (δ : ℝ) : expGroup (squeeze δ (0 : lieSubmodule Γ)) = 1 :=
    (congrArg expGroup (smul_zero _)).trans MultiplicationIso.expGroup_zero
  refine funext fun i => Prod.ext ?_ rfl
  exact (congrArg (fun g => (blockEquiv G (Fin k)).symm g i) (h _ (blockGroup G (Fin k)) ε')).trans
    ((congrFun (map_one (blockEquiv G (Fin k)).symm) i).trans (h n G ε).symm)

variable {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The push-forward from the units of `k` circles** is, up to a sign, the one from the unit of
the group of block diagonal matrices. -/
theorem exists_pullClass_eq {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
    [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {d k : ℕ} {T : PowerSystem τ d}
    {P' : Type} [TopologicalSpace P'] [MulAction (blockGroup G (Fin k)) P']
    {τ' : CompactOperatorBundle (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) K P'}
    {F : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap (blockGroup G (Fin k))
      (Suspended (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) (k * d)) _) →
        T.Frames k}
    (hb : IsBundleMapAlong (blockEquiv G (Fin k)).symm.toMonoidHom (τ'.suspension (k * d))
      (T.twisting k) (blockCircles G d k) F)
    {ε : ℝ} {hε : IsOpenEmbedding (circlesTube G d ε k).1}
    {S : SpinorModule (Fin k → G) (Fin k → ThomSpace G d) powerForm} {E : T.CirclesK k}
    (hE : (T.twisting k).IsStablePush hε S.thomClass E.val)
    [CompactSpace (blockGroup G (Fin k))] {S' : SpinOrientation (blockGroup G (Fin k)) (k * d)}
    {ε' : ℝ} {hε' : IsOpenEmbedding (unitTube (blockGroup G (Fin k)) (k * d) ε').1}
    {x : τ'.TwistedKDegree (k * d)}
    (hx : (τ'.suspension (k * d)).IsStablePush hε' S'.lie.thomClass x.val) :
    ∃ η : ℤˣ, hb.pullClass (blockCircles G d k).isProperMap continuous_blockEquiv_symm E.val =
      (η : ℤ) • x.val := by
  have hG' := isSimplyConnectedCompactForm_blockGroup (ι := Fin k) hG
  have : LieAlgebra.HasTrivialRadical ℂ (DirectSum (Fin k) fun _ => L) :=
    LieAlgebra.hasTrivialRadical_directSum (Fin k)
  have hS : IsFreeGenerator (S.along (blockParts G k)).thomClass :=
    SpinorModule.isFreeGenerator_thomClass_of_isSimplyConnected hG' _
  have hS' : IsFreeGenerator S'.lie.thomClass :=
    SpinorModule.isFreeGenerator_thomClass_of_isSimplyConnected hG' _
  exact hE.exists_pullClass_eq_units_smul (ψ := blockParts G k) hG' isLinearMap_tube
    isLinearMap_thom hb hε hε' (blockCircles_unitTube_zero ε ε')
    ((S.scalarPull_thomClass (blockParts G k)).symm ▸ hS) hS' hx

end FurtherProofs.PushForward

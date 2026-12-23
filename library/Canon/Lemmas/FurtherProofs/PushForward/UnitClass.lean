/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardFrames
import Canon.Lemmas.KTheory.FHT.WeightTrace
import Canon.Lemmas.FurtherProofs.PushForward.AdditiveTheorem
import Canon.Lemmas.FurtherProofs.PushForward.LevelPointExists
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Pullback
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpan
import Canon.Lemmas.FurtherProofs.PushForward.StableLevel
import Canon.Lemmas.FurtherProofs.PushForward.StablePush
import Canon.Lemmas.FurtherProofs.PushForward.StableSection

/-!
# The unit class of one circle

For every twisting of the level `k + h` there are an additive isomorphism of the Verlinde ring with
the twisted `K`-group of the group on itself and a class `x₁`, the push-forward of the trivial
representation from the unit element, such that the multiples of `x₁` by representations are all
classes and a multiple has the values of the character at the points of the level.  The twisting
has a section of frames near the unit after multiplication with a twisting of a point: the classes
are found there and brought back.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_addEquiv`: the product with the trivial
  representation at a point is an isomorphism.
* `FurtherProofs.PushForward.exists_character_eq`: an element of the Verlinde ring is a character.
* `FurtherProofs.PushForward.exists_isPush_unitTube`: the push-forward from the unit along frames
  of a point.
* `FurtherProofs.PushForward.exists_unitClass`: the unit class and its multiples.
-/

open Module Set LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex Topology
  KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

/-- **Multiplication with the class of the trivial representation at a point** is an isomorphism of
twisted groups. -/
theorem CompactOperatorBundle.Pairing.exists_addEquiv {G X Y H₁ H₂ H P₁ P₂ P : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H₁ P₁}
    {σ₀ : CompactOperatorBundle G Y H₂ P₂} {τ' : CompactOperatorBundle G X H P}
    (ν : Pairing τ σ₀ τ' EquivariantMap.fst) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀) :
    ∃ M : τ.twistedK ≃+ τ'.twistedK, ∀ x z, M x = z ↔ ν.IsProduct x.1 c₀ z.1 := by
  have hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1 :=
    (Homeomorph.prodUnique X Y).isHomeomorph
  have hc := hc₀.augmentation_eq_zero
  choose f hf' using fun x : τ.twistedK => (ν.existsUnique_isProduct hf x.2 hc).exists
  let F : τ.twistedK →+ τ'.twistedK := AddMonoidHom.mk'
    (fun x => ⟨f x, (hf' x).augmentation_product⟩)
    fun x y => Subtype.ext ((hf' (x + y)).unique ((hf' x).add_left (hf' y)))
  refine ⟨AddEquiv.ofBijective F ⟨fun x y hxy => ?_, fun z => ?_⟩, fun x z => ⟨?_, fun h => ?_⟩⟩
  · refine Subtype.ext ((existsUnique_isProduct_point ν hc₀ (F x).2).unique ⟨x.2, hf' x⟩ ⟨y.2, ?_⟩)
    rw [hxy]
    exact hf' y
  · obtain ⟨x, ⟨hx, hxz⟩, -⟩ := existsUnique_isProduct_point ν hc₀ z.2
    exact ⟨⟨x, hx⟩, Subtype.ext ((hf' ⟨x, hx⟩).unique hxz)⟩
  · rintro rfl
    exact hf' x
  · exact Subtype.ext ((hf' x).unique h)

end KTheory

namespace FurtherProofs.PushForward

section values

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
  {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support} {k : J → ℕ}

/-- **The elements of the Verlinde ring are characters**, for normalised symmetrizers. -/
theorem exists_character_eq_of_isSimple (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (hC : ∀ j, (C j).IsSimple)
    (g : Verlinde.productRing C k) :
    ∃ r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)), ∀ σ t,
      IsLevelPoint φ H C e k (fun j => (σ j).1) t → equivariantK0.character t r = g.1 σ := by
  have hg : g ∈ AddSubgroup.closure (range (Verlinde.levelClass C k)) :=
    Verlinde.closure_range_levelClass hC ▸ AddSubgroup.mem_top g
  induction hg using AddSubgroup.closure_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    have hx : ∀ j i, 0 ≤ (x j).1 i := fun j i => by
      have hx := (mem_levelWeights_iff_forall_wallValue_pos hC j _).1 (x j).2 (some i)
      simp only [wallValue, Pi.add_apply, CartanDatum.rho] at hx
      omega
    obtain ⟨m, V, hV, htr⟩ := h.exists_trace_eq_lift_tupleCharacter hG hx
    refine ⟨repClass V hV, fun σ t ⟨y, hy, hval⟩ => ?_⟩
    refine (equivariantK0.character_idemClass_one hV t).trans ((htr t y hy).trans ?_)
    rw [← Verlinde.productEval_eq_lift_torusWeight hval]
    exact productEval_tupleCharacter _ σ
  | zero => exact ⟨0, fun σ t _ => map_zero _⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨r, hr⟩ := hg
    obtain ⟨r', hr'⟩ := hg'
    exact ⟨r + r', fun σ t ht => by rw [map_add, hr σ t ht, hr' σ t ht]; rfl⟩
  | neg g _ hg =>
    obtain ⟨r, hr⟩ := hg
    exact ⟨-r, fun σ t ht => by rw [map_neg, hr σ t ht]; rfl⟩

/-- **The elements of the Verlinde ring are characters.** -/
theorem exists_character_eq (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (g : Verlinde.productRing C k) :
    ∃ r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)), ∀ σ t,
      IsLevelPoint φ H C e k (fun j => (σ j).1) t → equivariantK0.character t r = g.1 σ := by
  obtain ⟨C', m, hm, hC, h'⟩ := h.exists_isMultiple
  obtain ⟨Ψ, hΨ⟩ := Verlinde.exists_ringEquiv_of_isMultiple hm k
  obtain ⟨r, hr⟩ := exists_character_eq_of_isSimple h' hG hC (Ψ g)
  refine ⟨r, fun σ t ⟨y, hy, hval⟩ => ?_⟩
  have hσ' : ∀ j, (σ j).1 ∈ Verlinde.levelWeights (C' j) (k j) := fun j => by
    rw [(hm j).levelWeights_eq]
    exact (σ j).2
  rw [hr (fun j => ⟨(σ j).1, hσ' j⟩) t ⟨y, hy, fun μ => (hval μ).trans <|
    Finset.prod_congr rfl fun j _ => ((hm j).torusCharacter_eq _ _ _).symm⟩]
  exact Verlinde.ringEquiv_apply_of_isMultiple hm hΨ g σ _ fun _ => rfl

end values

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The exponential is injective on a ball that the tube around the unit fills. -/
theorem injOn_expGroup_of_unitTube {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {d : ℕ} {ε : ℝ}
    (hε : Function.Injective (unitTube G d ε).1) :
    InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 ε) := by
  have hs : ∀ X ∈ Metric.ball (0 : lieSubmodule G) ε, squeeze ε ((ε - ‖X‖)⁻¹ • X) = X :=
    fun X hX => by
      have h0 : 0 < ε - ‖X‖ := sub_pos.2 (mem_ball_zero_iff.1 hX)
      rw [squeeze, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, smul_smul]
      have h1 : ε / (1 + (ε - ‖X‖)⁻¹ * ‖X‖) * (ε - ‖X‖)⁻¹ = 1 := by
        have h2 : 1 + (ε - ‖X‖)⁻¹ * ‖X‖ = ε * (ε - ‖X‖)⁻¹ := by
          field_simp
          ring
        have h3 : ε ≠ 0 := by
          rintro rfl
          linarith [norm_nonneg X]
        rw [h2]
        field_simp
      rw [h1, one_smul]
  intro X hX Y hY h
  have h' := @hε (adjointPoint ((ε - ‖X‖)⁻¹ • X), 0) (adjointPoint ((ε - ‖Y‖)⁻¹ • Y), 0) ?_
  · have h2 := congrArg (fun v : ThomSpace G d => squeeze ε (liePoint v.1)) h'
    exact (hs X hX).symm.trans (h2.trans (hs Y hY))
  · refine Prod.ext (congrArg Conjugation.mk ?_) rfl
    exact (congrArg expGroup (hs X hX)).trans (h.trans (congrArg expGroup (hs Y hY)).symm)

/-- **The push-forward of the trivial representation from the unit** along frames of a point, for a
twisting with a section of frames near the unit. -/
theorem exists_isPush_unitTube {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {ε : ℝ} {p : P} {π : G →* unitary (K →L[ℂ] K)}
    {s : lieSubmodule G → P} (hs : IsFrameSection τ ε p π s) (hε₀ : 0 < ε)
    (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {d : ℕ} (S : SpinOrientation G d)
    (hε : IsOpenEmbedding (unitTube G d ε).1) :
    ∃ (x : τ.TwistedKDegree d) (D : (τ.suspension d).PointFrames (unitTube G d ε)),
      IsPushforwardOfSplitClass τ S (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) x ∧
        D.IsPush hε S.lie.thomClass x.val := by
  have hinj := injOn_expGroup_of_unitTube hε.injective
  have hV : Continuous (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) := continuous_const
  have h := hs.exists_isPushforwardOfSplitClass hε₀ hchar hπc hinj hε₀ le_rfl S _ hV
  obtain ⟨-, -, -, -, -, -, x, -, -, -, -, -, hx⟩ := h
  have h := hs.exists_push_eq_of_isPushforwardOfSplitClass hε₀ hπc hchar hinj hε₀ le_rfl S hV hx
  obtain ⟨je, hje, E, hE, p₀, e, T, w₀, hjeq, -, hπ, -, he, hT, hr, hTV, hw₀, hxe⟩ := h
  have hJ : ⇑je.1 = fun q => (unitTube G d ε).1 q.2 := funext hjeq
  let D : (τ.suspension d).PointFrames (unitTube G d ε) :=
    { Frames := τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))
      twisting := fibreTwisting τ
      unit := equivariantK0.of e
      isSplitRepresentationClass := ⟨p₀, π, e, T, hπc, hπ, he, rfl, hT,
        hr.trans (congrArg range (matrixOperator_idempotent e p₀ he).symm),
        fun g w i => (congrFun (hTV g w) i).trans (tensorAction_apply _ _ _ _ _)⟩
      frame := E
      isBundleMap := hJ ▸ hE }
  refine ⟨x, D, hx, w₀, hw₀, ?_⟩
  exact (IsBundleMap.push_congr _ _ hE hje (fun _ => rfl) w₀).trans hxe.symm

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {J : Type} [Fintype J] [DecidableEq J] {I : J → Type}
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {k : J → ℕ}

/-- **The unit class generates**, and a multiple of it by a representation has the values of the
character. -/
theorem exists_unitClass (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ fun j => (k j : ℤ) + (C j).dualCoxeterNumber)
    (hK : ¬ FiniteDimensional ℂ K) (S : SpinOrientation G (finrank ℂ L)) {ε : ℝ} (hε₀ : 0 < ε)
    (hε : IsOpenEmbedding (unitTube G (finrank ℂ L) ε).1) :
    ∃ (Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree (finrank ℂ L))
      (x₁ : τ.TwistedKDegree (finrank ℂ L)),
      (τ.suspension (finrank ℂ L)).IsStablePush hε S.lie.thomClass x₁.val ∧
      (∀ x : τ.TwistedKDegree (finrank ℂ L), ∃ r, x.val = repAct r x₁.val) ∧
      ∀ (x : τ.TwistedKDegree (finrank ℂ L)) r, x.val = repAct r x₁.val → ∀ σ t,
        IsLevelPoint φ H C e k (fun j => (σ j).1) t →
          (Φ.symm x).1 σ = equivariantK0.character t r := by
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1 := fun _ hχ => monoidHom_circle_eq_one hχ
  have hst := exists_stableFrameSection hK τ ε hε₀
  obtain ⟨Q₀, _, _, σ₀, c₀, Q, _, _, τ', ν, p, π, s, hc₀, hπ, hs⟩ := hst
  have hΦ := exists_addEquiv_of_isFrameSection h hG (hasLevel_of_pairing hG hτ ν) hs hε₀ hπ
    (injOn_expGroup_of_unitTube hε.injective) S
  obtain ⟨Φ, hΦ⟩ := hΦ
  have hz₁ := exists_isPush_unitTube hs hε₀ hπ hchar S hε
  obtain ⟨z₁, D, hz₁, hD⟩ := hz₁
  have hM : ∃ M : τ.TwistedKDegree (finrank ℂ L) ≃+ τ'.TwistedKDegree (finrank ℂ L), ∀ x z,
      M x = z ↔ (ν.comap (EquivariantMap.fst : EquivariantMap G
        (Suspended G (Conjugation G) (finrank ℂ L)) (Conjugation G))).IsProduct x.val c₀ z.val :=
    Pairing.exists_addEquiv _ hc₀
  obtain ⟨M, hM⟩ := hM
  let w (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) : τ'.TwistedKDegree (finrank ℂ L) :=
    ⟨repAct r z₁.val, repAct_mem_twistedK z₁.2 r⟩
  have hval : ∀ r σ t, IsLevelPoint φ H C e k (fun j => (σ j).1) t →
      (Φ.symm (w r)).1 σ = equivariantK0.character t r := fun r σ t ht => by
    obtain ⟨m, m', V, hV, V', hV', rfl⟩ := exists_eq_repClass_sub r
    have h1 := hΦ m V hV (w (repClass V hV)) (hz₁.repAct hV) σ t ht
    have h2 := hΦ m' V' hV' (w (repClass V' hV')) (hz₁.repAct hV') σ t ht
    have hw : w (repClass V hV - repClass V' hV') = w (repClass V hV) - w (repClass V' hV') :=
      Subtype.ext (DFunLike.congr_fun (map_sub repAct _ _) z₁.val)
    rw [hw, map_sub, map_sub]
    refine (congrArg₂ (· - ·) h1 h2).trans (congrArg₂ (· - ·) ?_ ?_)
    exacts [(equivariantK0.character_idemClass_one hV t).symm,
      (equivariantK0.character_idemClass_one hV' t).symm]
  have hgen : ∀ z : τ'.TwistedKDegree (finrank ℂ L), ∃ r, z = w r := fun z => by
    obtain ⟨r, hr⟩ := exists_character_eq h hG (Φ.symm z)
    refine ⟨r, Φ.symm.injective (Subtype.ext (funext fun σ => ?_))⟩
    obtain ⟨t, ht⟩ := exists_levelPoint (fun a ha => by
      simpa using h.coroot_mem (e.symm ⟨a, ha⟩)) C e k fun j => (σ j).1
    rw [hval r σ t ht, hr σ t ht]
  have hx₁ := (hM (M.symm z₁) z₁).1 (M.apply_symm_apply z₁)
  have hMw : ∀ r, M ⟨repAct r (M.symm z₁).val, repAct_mem_twistedK (M.symm z₁).2 r⟩ = w r :=
    fun r => (hM _ (w r)).2 (hx₁.repAct r)
  have hpush : (τ.suspension (finrank ℂ L)).IsStablePush hε S.lie.thomClass (M.symm z₁).val :=
    ⟨Q₀, _, _, σ₀, c₀, _, _, _, τ'.suspension _, ν.comap _, D, z₁.val, hc₀, hx₁, hD⟩
  refine ⟨Φ.trans M.symm, M.symm z₁, hpush, fun x => ?_, fun x r hx σ t ht => ?_⟩
  · exact (hgen (M x)).imp fun r hr =>
      congrArg TwistedKDegree.val (M.injective (hr.trans (hMw r).symm))
  · have hx' : M x = w r := (congrArg M (Subtype.ext hx)).trans (hMw r)
    exact (congrArg (fun z => (Φ.symm z).1 σ) hx').trans (hval r σ t ht)

end FurtherProofs.PushForward

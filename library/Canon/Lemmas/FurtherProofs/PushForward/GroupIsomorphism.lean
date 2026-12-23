/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples
import Canon.Lemmas.FurtherProofs.PushForward.TorusRestriction

/-!
# Twistings along isomorphisms of groups

A twisting of one group and a twisting of another one, with a map of the frames along an isomorphism
of the groups, have the same classes, and a class generates them over the representations of the one
group if it does so over those of the other.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.exists_addEquiv`: the classes correspond.
* `KTheory.repRestrict_surjective`: so do the classes of representations.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.exists_generator`: and the generators.
-/

noncomputable section

open Topology

namespace KTheory

/-- **Restriction along an isomorphism of groups** is surjective. -/
theorem repRestrict_surjective {G K : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] {ψ : K ≃* G} (hψ : Continuous ψ)
    (hψ' : Continuous ψ.symm) :
    Function.Surjective (repRestrict (φ := ψ.toMonoidHom) hψ) := fun r =>
  ⟨repRestrict (φ := ψ.symm.toMonoidHom) hψ' r, equivariantK0.eq_of_character_eq fun k =>
    ((character_repRestrict _ k _).trans (character_repRestrict _ _ r)).trans
      (congrArg (equivariantK0.character · r) (ψ.symm_apply_apply k))⟩

namespace CompactOperatorBundle.IsBundleMapAlong

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace X'] [MulAction K X']
  [ContinuousSMul K X'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}

/-- The pull-back along a map is inverse to that along its inverse. -/
theorem pullClass_pullClass_eq_self {ψ : K →* G} {χ : G →* K} {f : X' → X} {F : P' → P} {f' : X → X'}
    {F' : P → P'} (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f) (hψ : Continuous ψ)
    (hb' : IsBundleMapAlong χ τ τ' f' F') (hf' : IsProperMap f') (hχ : Continuous χ)
    (h₁ : ∀ g, ψ (χ g) = g) (h₂ : ∀ p, F (F' p) = p) (z : equivariantK0 τ.action) :
    hb'.pullClass hf' hχ (hb.pullClass hf hψ z) = z := by
  have hid : IsBundleMapAlong (MonoidHom.id G) τ τ id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine (hb.pullClass_pullClass hf hψ hb' hf' hχ hid isProperMap_id continuous_id
    (fun g => (h₁ g).symm) (fun p => (h₂ p).symm) z).trans ?_
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := hid.pullClass isProperMap_id continuous_id) (ψ := AddMonoidHom.id _) fun e => ?_) z
  rw [pullClass, restrictMap_of]
  refine congrArg equivariantK0.of ?_
  simp only [mapIdempotent]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  generalize e.matrix i j = a
  ext
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    rfl

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] {ψ : K ≃* G}
  (hψ : Continuous ψ) (hψ' : Continuous ψ.symm) {f : X' ≃ₜ X} {F : P' → P}
  (hb : IsBundleMapAlong ψ.toMonoidHom τ' τ f F)

include hψ' in
/-- **A twisting along an isomorphism of groups has the same classes.** -/
theorem exists_addEquiv :
    ∃ A : τ.twistedK ≃+ τ'.twistedK, ∀ z, (A z).1 = hb.pullClass f.isProperMap hψ z.1 := by
  let φ : K →ₜ* G := ⟨ψ.toMonoidHom, hψ⟩
  have hf : ∀ (k : K) (x : X'), f (k • x) = ψ k • f x := fun k x => by
    obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    rw [← τ'.proj_smul, ← hb.proj_map, hb.map_smul, τ.proj_smul, hb.proj_map]
    rfl
  -- the inverse map of the frames
  have hD := IsBundleMapAlong.exists_isBundleMap (ψ := φ) hb f.continuous
    (τ.isBundleMapAlong_along φ) (j := fun x : Along φ X => f.symm x.out) f.symm.continuous
    (fun k x => f.injective ((f.apply_symm_apply _).trans
      ((hf k _).trans (congrArg (ψ k • ·) (f.apply_symm_apply _))).symm))
    fun x => f.apply_symm_apply x.out
  obtain ⟨D, hD, hFD⟩ := hD
  have hb' : IsBundleMapAlong ψ.symm.toMonoidHom τ τ' f.symm fun p => D (Along.mk φ p) :=
    { continuous_map := hD.continuous_map
      proj_map := fun p => hD.proj_map _
      map_act := fun p u => hD.map_act _ u
      map_smul := fun g p => (congrArg D (congrArg (fun g : G => Along.mk φ (g • p))
        (ψ.apply_symm_apply g).symm)).trans (hD.map_smul (ψ.symm g) (Along.mk φ p)) }
  have h₁ : ∀ p, D (Along.mk φ (F p)) = p := fun p => hb.eq_of_proj_eq (ψ := φ)
    ((hD.proj_map _).trans ((congrArg f.symm (hb.proj_map p)).trans (f.symm_apply_apply _)))
    (hFD _)
  have e₁ (z) : hb'.pullClass f.symm.isProperMap hψ' (hb.pullClass f.isProperMap hψ z) = z :=
    hb.pullClass_pullClass_eq_self _ hψ hb' _ hψ' ψ.apply_symm_apply hFD z
  have e₂ (z) : hb.pullClass f.isProperMap hψ (hb'.pullClass f.symm.isProperMap hψ' z) = z :=
    hb'.pullClass_pullClass_eq_self _ hψ' hb _ hψ ψ.symm_apply_apply h₁ z
  exact ⟨{ toFun := fun z => ⟨hb.pullClass f.isProperMap hψ z.1, hb.augmentation_pullClass _ _ z.2⟩
           invFun := fun z => ⟨hb'.pullClass f.symm.isProperMap hψ' z.1,
             hb'.augmentation_pullClass _ _ z.2⟩
           left_inv := fun z => Subtype.ext (e₁ z.1)
           right_inv := fun z => Subtype.ext (e₂ z.1)
           map_add' := fun z z' => Subtype.ext (map_add (hb.pullClass _ _) z.1 z'.1) },
    fun _ => rfl⟩

include hψ' in
/-- **Generators correspond** along an isomorphism of groups. -/
theorem exists_generator {E : τ.twistedK} {x₁ : τ'.twistedK} {η : ℤˣ}
    (hη : hb.pullClass f.isProperMap hψ E.1 = (η : ℤ) • x₁.1)
    (hgen : ∀ x : τ'.twistedK, ∃ r, x.1 = repAct r x₁.1) :
    Nonempty (τ'.twistedK ≃+ τ.twistedK) ∧ (∀ x : τ.twistedK, ∃ r, x.1 = repAct r E.1) ∧
      ∀ r, repAct r E.1 = 0 → ∃ r', repAct r' x₁.1 = 0 ∧
        ∀ g, equivariantK0.character (ψ.symm g) r' = equivariantK0.character g r := by
  obtain ⟨A, hA⟩ := hb.exists_addEquiv hψ hψ'
  have hlin (r) (z : τ.twistedK) : (A ⟨repAct r z.1, repAct_mem_twistedK z.2 r⟩).1 =
      repAct (repRestrict (φ := ψ.toMonoidHom) hψ r) (A z).1 :=
    (hA _).trans ((restrictMap_repAct hψ _ r z.1).trans (congrArg _ (hA z).symm))
  have hE : (A E).1 = (η : ℤ) • x₁.1 := (hA E).trans hη
  have hx : x₁.1 = (η : ℤ) • (A E).1 := by
    rw [hE, smul_smul, Int.units_coe_mul_self, one_smul]
  refine ⟨⟨A.symm⟩, fun x => ?_, fun r hr => ?_⟩
  · obtain ⟨r', hr'⟩ := hgen (A x)
    obtain ⟨r, hr⟩ := repRestrict_surjective hψ hψ' ((η : ℤ) • r')
    refine ⟨r, congrArg Subtype.val (A.injective (Subtype.ext ?_ :
      A x = A ⟨repAct r E.1, repAct_mem_twistedK E.2 r⟩))⟩
    rw [hlin, hr, hr', hx, map_zsmul, map_zsmul]
    rfl
  · have h0 : (⟨repAct r E.1, repAct_mem_twistedK E.2 r⟩ : τ.twistedK) = 0 := Subtype.ext hr
    refine ⟨repRestrict (φ := ψ.toMonoidHom) hψ r, ?_, fun g => ?_⟩
    · rw [hx, map_zsmul, ← hlin, h0, map_zero]
      exact smul_zero _
    · exact (character_repRestrict _ _ r).trans
        (congrArg (equivariantK0.character · r) (ψ.apply_symm_apply g))

end CompactOperatorBundle.IsBundleMapAlong

end KTheory

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPoints
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Classes that are zero at an element, on the fixed points

A twisted class over a product with a representation is zero at an element if a class of
representations kills its restriction to the product of the fixed points with the fixed vectors.

## Main results

* `KTheory.CompactOperatorBundle.isZeroAlong_iff_fixedClass`: the classes that are zero at an
  element.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

/-- **Maps of twistings that have an inverse** are injective on classes. -/
theorem IsBundleMapAlong.map_injective {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace X']
    [MulAction G X'] [ContinuousSMul G X'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
    [MulAction G P'] {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
    {f : X' → X} {F : P' → P} (hb : IsBundleMapAlong (MonoidHom.id G) τ' τ f F)
    (hf : IsProperMap f) {f' : X → X'} {F' : P → P'}
    (hb' : IsBundleMapAlong (MonoidHom.id G) τ τ' f' F') (hf' : IsProperMap f')
    (h : ∀ p, F (F' p) = p) : Function.Injective
      (equivariantK0.map (sectionUnitMap (hb.pullSections hf))
        (sectionUnitMap_action _ (hb.pullSections_translate hf))) := by
  refine Function.LeftInverse.injective (g := equivariantK0.map (sectionUnitMap
    (hb'.pullSections hf')) (sectionUnitMap_action _ (hb'.pullSections_translate hf'))) fun x => ?_
  refine (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun r => ?_) x).trans
    (k0_map_id (fun _ _ => rfl) x)
  have h1 (a : τ.sectionAlgebra) : hb'.pullSections hf' (hb.pullSections hf a) = a :=
    Subtype.ext (funext fun p => congrArg a.1 (h p))
  ext
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl, h1]

/-- Pull-backs compose. -/
theorem IsBundleMapAlong.map_pullClass {G K X X₁ X₂ H P P₁ P₂ : Type*} [Group G]
    [TopologicalSpace G] [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] [TopologicalSpace X₁] [MulAction K X₁] [ContinuousSMul K X₁]
    [TopologicalSpace X₂] [MulAction K X₂] [ContinuousSMul K X₂] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace P₁] [MulAction K P₁] [TopologicalSpace P₂] [MulAction K P₂]
    {τ : CompactOperatorBundle G X H P} {τ₁ : CompactOperatorBundle K X₁ H P₁}
    {τ₂ : CompactOperatorBundle K X₂ H P₂} {ψ : K →* G} {f₁ : X₁ → X} {F₁ : P₁ → P}
    (hb₁ : IsBundleMapAlong ψ τ₁ τ f₁ F₁) (hf₁ : IsProperMap f₁) (hψ : Continuous ψ) {f : X₂ → X₁}
    {F : P₂ → P₁} (hb : IsBundleMapAlong (MonoidHom.id K) τ₂ τ₁ f F) (hf : IsProperMap f)
    {f₂ : X₂ → X} {F₂ : P₂ → P} (hb₂ : IsBundleMapAlong ψ τ₂ τ f₂ F₂) (hf₂ : IsProperMap f₂)
    (h : ∀ p, F₁ (F p) = F₂ p) (z : equivariantK0 τ.action) :
    equivariantK0.map (sectionUnitMap (hb.pullSections hf))
      (sectionUnitMap_action _ (hb.pullSections_translate hf)) (hb₁.pullClass hf₁ hψ z) =
        hb₂.pullClass hf₂ hψ z := by
  have h1 (a : τ.sectionAlgebra) :
      hb.pullSections hf (hb₁.pullSections hf₁ a) = hb₂.pullSections hf₂ a :=
    Subtype.ext (funext fun p => congrArg a.1 (h p))
  have h2 (k : K) (r : Unitization ℂ τ.sectionAlgebra) :
      (sectionUnitMap (hb.pullSections hf)).comp (sectionUnitMap (hb₁.pullSections hf₁))
        (τ.action (ψ k) r) = τ₂.action k ((sectionUnitMap (hb.pullSections hf)).comp
          (sectionUnitMap (hb₁.pullSections hf₁)) r) := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      sectionUnitMap_action_along _ (hb₁.pullSections_translate hf₁),
      sectionUnitMap_action _ (hb.pullSections_translate hf)]
  refine (map_restrictMap hψ _ _ _ h2 z).trans (restrictMap_congr hψ
    (AlgHom.ext fun r => Unitization.ext ?_ ?_) h2 _ z)
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simpa [sectionUnitMap, Unitization.algebraMap_eq_inl] using h1 r.snd

/-- Maps that are injective on classes keep the classes that representations kill. -/
theorem repAct_repAct_map_eq_zero_iff {G R S : Type*} [Group G] [TopologicalSpace G] [Semiring R]
    [Algebra ℂ R] [Semiring S] [Algebra ℂ S] {σ : G →* (R →ₐ[ℂ] R)} {σ' : G →* (S →ₐ[ℂ] S)}
    {q : R →ₐ[ℂ] S} {hq : ∀ g r, q (σ g r) = σ' g (q r)}
    (hi : Function.Injective (equivariantK0.map q hq))
    (e f : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 σ) :
    repAct e (repAct f (equivariantK0.map q hq z)) = 0 ↔ repAct e (repAct f z) = 0 := by
  rw [← map_repAct, ← map_repAct, map_eq_zero_iff _ hi]

variable {K G X V L H P : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [DistribMulAction G V]
  [SMulCommClass G ℝ V] [ContinuousSMul G V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P] [Group L]
  [TopologicalSpace L] (τ : CompactOperatorBundle G X H P) (t : K) (φ : L →ₜ* G) (χ : K →ₜ* L)

variable (V) in
/-- The twisting over the product with the representation. -/
abbrev spaceTwisting := (τ.pullback (compFst (V := V)
  (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X))).along φ

/-- **The restriction to the fixed points of the product** is that to the product of the fixed
points with the fixed vectors. -/
theorem exists_map_eq_fixedClass :
    ∃ (f : Unitization ℂ
          (((τ.spaceTwisting V φ).along χ).pullback (fixedInclusion t)).sectionAlgebra →ₐ[ℂ]
        Unitization ℂ ((τ.fixed (φ.comp χ) t).prodSpace
          (fixedVectors V (φ.comp χ).toMonoidHom t)).sectionAlgebra)
      (hf : ∀ g r, f ((((τ.spaceTwisting V φ).along χ).pullback (fixedInclusion t)).action g r) =
        ((τ.fixed (φ.comp χ) t).prodSpace
          (fixedVectors V (φ.comp χ).toMonoidHom t)).action g (f r)),
      Function.Injective (equivariantK0.map f hf) ∧ ∀ z, equivariantK0.map f hf
        (((τ.spaceTwisting V φ).along χ).pullbackK0 (fixedInclusion t)
          (isProperMap_fixedInclusion t) ((τ.spaceTwisting V φ).alongK0 χ z)) =
            τ.fixedClass t φ χ z := by
  have h₁ : Continuous fun q : fixedPart (Along χ (Along φ (X × V))) t => (q.1 : X × V) :=
    continuous_subtype_val
  have h₂ : Continuous fun q : fixedPart (Along (φ.comp χ) X) t => (q.1 : X) :=
    continuous_subtype_val
  let s : fixedPart (Along (φ.comp χ) X) t × fixedVectors V (φ.comp χ).toMonoidHom t ≃ₜ
      fixedPart (Along χ (Along φ (X × V))) t :=
    { toFun := fun q => ⟨(fixedVal q.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
      invFun := fun q => (⟨(Along.out (Along.out q.1)).1, congrArg Prod.fst q.2⟩,
        ⟨(Along.out (Along.out q.1)).2, congrArg Prod.snd q.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((h₂.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (h₁.fst.subtype_mk _).prodMk (h₁.snd.subtype_mk _) }
  have hb : IsBundleMapAlong (MonoidHom.id K)
      ((τ.fixed (φ.comp χ) t).prodSpace (fixedVectors V (φ.comp χ).toMonoidHom t))
      (((τ.spaceTwisting V φ).along χ).pullback (fixedInclusion t)) s
      fun q => ⟨(s ((τ.fixed (φ.comp χ) t).proj q.1, q.2), τ.fixedFrame (φ.comp χ) t q), rfl⟩ :=
    { continuous_map := ((s.continuous.comp (((τ.fixed (φ.comp χ) t).continuous_proj.comp
        continuous_fst).prodMk continuous_snd)).prodMk
          (τ.isBundleMapAlong_fixedFrame t φ χ).continuous_map).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext
        (congrArg (fun x => s (x, q.2)) ((τ.fixed (φ.comp χ) t).proj_act q.1 u))
        ((τ.isBundleMapAlong_fixedFrame t φ χ).map_act q u))
      map_smul := fun k q => Subtype.ext (Prod.ext
        (congrArg (fun x => s (x, k • q.2)) ((τ.fixed (φ.comp χ) t).proj_smul k q.1))
        ((τ.isBundleMapAlong_fixedFrame t φ χ).map_smul k q)) }
  -- the frames over a fixed point of the product
  have hq (q : ((τ.spaceTwisting V φ).along χ).PullbackFrames (fixedInclusion t)) :
      Along.out (Along.out q.1.1.1) = (Along.out (Along.out q.1.2)).1.1 := q.2
  have hp (q : ((τ.spaceTwisting V φ).along χ).PullbackFrames (fixedInclusion t)) :
      τ.proj (Along.out (Along.out q.1.2)).1.2 = fixedVal (s.symm q.1.1).1 :=
    (Along.out (Along.out q.1.2)).2.symm.trans (congrArg Prod.fst (hq q)).symm
  have hm (x : Along (φ.comp χ) X) (y : fixedPart (Along (φ.comp χ) X) t) (h : x = y.1) :
      x ∈ (fixedPart (Along (φ.comp χ) X) t : Set _) := h ▸ y.2
  have h₃ : Continuous fun q : ((τ.spaceTwisting V φ).along χ).PullbackFrames (fixedInclusion t) =>
      q.1 := continuous_subtype_val
  have h₄ : Continuous fun q : τ.PullbackFrames (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X)) => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hb' : IsBundleMapAlong (MonoidHom.id K)
      (((τ.spaceTwisting V φ).along χ).pullback (fixedInclusion t))
      ((τ.fixed (φ.comp χ) t).prodSpace (fixedVectors V (φ.comp χ).toMonoidHom t)) s.symm
      fun q => (⟨(Along.out (Along.out q.1.2)).1.2, hm _ _ (hp q)⟩, (s.symm q.1.1).2) :=
    { continuous_map := ((h₄.comp h₃.snd).subtype_mk _).prodMk (s.symm.continuous.comp h₃.fst).snd
      proj_map := fun q => Prod.ext (Subtype.ext (hp q)) rfl
      map_act := fun q u => rfl
      map_smul := fun k q => rfl }
  refine ⟨_, _, hb.map_injective s.isClosedEmbedding.isProperMap hb'
    s.symm.isClosedEmbedding.isProperMap fun q => ?_, fun z => ?_⟩
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (fun x => s (x, (s.symm q.1.1).2)) (Subtype.ext (hp q))).trans
        (s.apply_symm_apply q.1.1)
    · have hv := congrArg Prod.snd (hq q)
      exact Subtype.ext (Prod.ext (Prod.ext (Along.out (Along.out q.1.2)).2.symm hv) rfl)
  · have hi := isProperMap_fixedInclusion (X := Along χ (Along φ (X × V))) t
    have h := ((τ.spaceTwisting V φ).isBundleMapAlong_pullback χ (fixedInclusion t)).map_pullClass
      hi (map_continuous χ) hb s.isClosedEmbedding.isProperMap (τ.isBundleMapAlong_fixedFrame t φ χ)
        (isProperMap_fixed X t V φ χ) (fun _ => rfl) z
    have h' := (τ.spaceTwisting V φ).pullClass_eq_pullbackK0 χ (fixedInclusion t) hi z
    rw [h'] at h
    exact h

/-- **The classes that are zero at `t`**, on the product of the fixed points with the fixed
vectors. -/
theorem isZeroAlong_iff_fixedClass (f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)))
    (z : equivariantK0 ((τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X))).along φ).action) :
    ((τ.pullback (compFst (V := V)
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G X X))).along φ).IsZeroAlong χ t f z ↔
    ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
      repAct e (repAct f (τ.fixedClass t φ χ z)) = 0 := by
  have H := τ.exists_map_eq_fixedClass (V := V) t φ χ
  obtain ⟨q, hq, hi, h⟩ := H
  refine exists_congr fun e => and_congr_right fun _ => ?_
  have h1 := repAct_repAct_map_eq_zero_iff hi e f (((τ.spaceTwisting V φ).along χ).pullbackK0
    (fixedInclusion t) (isProperMap_fixedInclusion t) ((τ.spaceTwisting V φ).alongK0 χ z))
  have h2 := congrArg (fun y => repAct e (repAct f y) = 0) (h z)
  have h3 := congrArg (fun y => repAct e y = 0) (map_repAct
    (((τ.spaceTwisting V φ).along χ).pullbackUnit (fixedInclusion t) (isProperMap_fixedInclusion t))
    (((τ.spaceTwisting V φ).along χ).pullbackUnit_action (fixedInclusion t)
      (isProperMap_fixedInclusion t)) f ((τ.spaceTwisting V φ).alongK0 χ z))
  exact (iff_of_eq h3).trans (h1.symm.trans (iff_of_eq h2))

end KTheory.CompactOperatorBundle

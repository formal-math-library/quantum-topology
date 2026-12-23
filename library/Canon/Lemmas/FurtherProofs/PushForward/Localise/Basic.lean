/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPart
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Pull-backs of classes that are zero at an element of a commutative group

A twisted class that is zero at an element `t` of a commutative group is killed, by a class of
representations whose character does not vanish at `t`, on every space that maps to the base and on
which `t` acts trivially.  So its pull-backs are zero at `t`.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullClass_pullClass`: pull-backs compose.
* `KTheory.CompactOperatorBundle.IsZeroAlong.pullClass`: pull-backs along maps of twistings.
* `KTheory.CompactOperatorBundle.isZeroAlong_comp_iff`: the group may be changed in two steps.
* `KTheory.CompactOperatorBundle.IsZeroAlong.pullbackK0`: pull-backs for one group.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace IsBundleMapAlong

section comp

variable {G K L X X' X'' H P P' P'' : Type*} [Group G] [TopologicalSpace G] [Group K]
  [TopologicalSpace K] [Group L] [TopologicalSpace L]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace X''] [MulAction L X''] [ContinuousSMul L X'']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  [TopologicalSpace P''] [MulAction L P'']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'}
  {τ'' : CompactOperatorBundle L X'' H P''} {ψ : K →* G} {χ : L →* K} {ω : L →* G}
  {f : X' → X} {F : P' → P} {f' : X'' → X'} {F' : P'' → P'} {f'' : X'' → X} {F'' : P'' → P}

/-- **Pull-backs of classes compose.** -/
theorem pullClass_pullClass (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hψ : Continuous ψ) (hb' : IsBundleMapAlong χ τ'' τ' f' F') (hf' : IsProperMap f')
    (hχ : Continuous χ) (hb'' : IsBundleMapAlong ω τ'' τ f'' F'') (hf'' : IsProperMap f'')
    (hω : Continuous ω) (h₁ : ∀ l, ω l = ψ (χ l)) (h₂ : ∀ p, F'' p = F (F' p))
    (z : equivariantK0 τ.action) :
    hb'.pullClass hf' hχ (hb.pullClass hf hψ z) = hb''.pullClass hf'' hω z := by
  obtain rfl : ω = ψ.comp χ := MonoidHom.ext h₁
  obtain rfl : F'' = F ∘ F' := funext h₂
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (hb'.pullClass hf' hχ).comp (hb.pullClass hf hψ))
    (ψ := hb''.pullClass hf'' hω) fun e => ?_) z
  simp only [AddMonoidHom.comp_apply, pullClass, restrictMap_of]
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

end comp

variable {K X X' H P P' : Type*} [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle K X H P} {τ' : CompactOperatorBundle K X' H P'} {f : X' → X}
  {F : P' → P}

/-- Pull-backs for one group are linear over the representation ring. -/
theorem pullClass_repAct (hb : IsBundleMapAlong (MonoidHom.id K) τ' τ f F) (hf : IsProperMap f)
    (r : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (z : equivariantK0 τ.action) :
    hb.pullClass hf continuous_id (repAct r z) = repAct r (hb.pullClass hf continuous_id z) := by
  have h : ∀ z, hb.pullClass hf continuous_id z = equivariantK0.map
      (sectionUnitMap (hb.pullSections hf))
      (sectionUnitMap_action_along _ (hb.pullSections_translate hf)) z := fun z =>
    DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := hb.pullClass hf continuous_id)
      (ψ := equivariantK0.map _ _) fun e => by
        rw [pullClass, restrictMap_of, equivariantK0.map_of]
        rfl) z
  rw [h, h, map_repAct]

end IsBundleMapAlong

section maps

variable {G K Y Z H P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Z H P)

/-- A twisting read for another group maps to the twisting. -/
theorem isBundleMapAlong_along (φ : K →ₜ* G) :
    IsBundleMapAlong φ.toMonoidHom (τ.along φ) τ Along.out Along.out :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The restriction of classes to another group is the pull-back along this map. -/
theorem pullClass_along (φ : K →ₜ* G) (z : equivariantK0 τ.action) :
    (τ.isBundleMapAlong_along φ).pullClass isProperMap_id (map_continuous φ) z =
      τ.alongK0 φ z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (τ.isBundleMapAlong_along φ).pullClass isProperMap_id (map_continuous φ))
    (ψ := τ.alongK0 φ) fun e => ?_) z
  simp only [AddMonoidHom.comp_apply, alongK0, IsBundleMapAlong.pullClass,
    restrictMap_of, equivariantK0.restrict_of, equivariantK0.map_of]
  rfl

/-- The frames of a pull-back map to those of the twisting, for one group. -/
theorem isBundleMapAlong_pullback_id (a : EquivariantMap G Y Z) :
    IsBundleMapAlong (MonoidHom.id G) (τ.pullback a) τ a.1 fun q : τ.PullbackFrames a => q.1.2 :=
  ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The pull-back of classes is that along this map. -/
theorem pullClass_pullback {a : EquivariantMap G Y Z} (ha : IsProperMap a.1)
    (z : equivariantK0 τ.action) :
    (τ.isBundleMapAlong_pullback_id a).pullClass ha continuous_id z = τ.pullbackK0 a ha z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (τ.isBundleMapAlong_pullback_id a).pullClass ha continuous_id)
    (ψ := τ.pullbackK0 a ha) fun e => ?_) z
  simp only [pullbackK0, IsBundleMapAlong.pullClass, restrictMap_of, equivariantK0.map_of]
  rfl

end maps

section fixed

variable {K G W Z H P Q : Type*} [Group K] [IsMulCommutative K] [TopologicalSpace K] [Group G]
  [TopologicalSpace G] [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  {τ : CompactOperatorBundle G Z H P} {σ : CompactOperatorBundle K W H Q} {φ : K →ₜ* G} {t : K}
  {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {z : equivariantK0 τ.action}

/-- A class is zero at `t` if its pull-back to the points that `t` fixes is killed. -/
theorem isZeroAlong_iff : τ.IsZeroAlong φ t f z ↔
    ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
      repAct e (repAct f ((τ.isBundleMapAlong_pullback φ
        (fixedInclusion (X := Along φ Z) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ Z) t) (map_continuous φ) z)) = 0 := by
  refine exists_congr fun e => and_congr_right fun _ => ?_
  have h := (map_repAct _ (CompactOperatorBundle.pullbackUnit_action (τ.along φ)
    (fixedInclusion (X := Along φ Z) t) (isProperMap_fixedInclusion t)) f (τ.alongK0 φ z)).trans
      (congrArg (repAct f) (τ.pullClass_eq_pullbackK0 φ (fixedInclusion (X := Along φ Z) t)
        (isProperMap_fixedInclusion t) z).symm)
  exact (congrArg (fun y => repAct e y = 0) h).to_iff

/-- If a class is zero at `t`, then its pull-backs to spaces that `t` fixes are killed. -/
theorem IsZeroAlong.exists_repAct_pullClass_eq_zero (h : τ.IsZeroAlong φ t f z) {g : W → Z}
    {F : Q → P} (hb : IsBundleMapAlong φ.toMonoidHom σ τ g F) (hg : IsProperMap g)
    (ht : ∀ w : W, t • w = w) :
    ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
      repAct e (repAct f (hb.pullClass hg (map_continuous φ) z)) = 0 := by
  obtain ⟨e, he, h⟩ := isZeroAlong_iff.1 h
  have hfix (w : W) : Along.mk φ (g w) ∈ fixedPart (Along φ Z) t := by
    obtain ⟨p, rfl⟩ := σ.surjective_proj w
    calc φ t • g (σ.proj p) = φ t • τ.proj (F p) := by rw [hb.proj_map]
      _ = τ.proj (F (t • p)) := by rw [hb.map_smul, τ.proj_smul]; rfl
      _ = g (σ.proj p) := by rw [hb.proj_map, σ.proj_smul, ht]
  have hb' : IsBundleMapAlong (MonoidHom.id K) σ
      ((τ.along φ).pullback (fixedInclusion (X := Along φ Z) t))
      (fun w => (⟨Along.mk φ (g w), hfix w⟩ : fixedPart (Along φ Z) t))
      (fun p => ⟨(⟨Along.mk φ (g (σ.proj p)), hfix _⟩, Along.mk φ (F p)), (hb.proj_map p).symm⟩) :=
    { continuous_map := (((hg.continuous.comp σ.continuous_proj).subtype_mk _).prodMk
        hb.continuous_map).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext
        (Subtype.ext (congrArg g (σ.proj_act p u))) (hb.map_act p u))
      map_smul := fun k p => Subtype.ext (Prod.ext (Subtype.ext
        ((hb.proj_map (k • p)).symm.trans ((congrArg τ.proj (hb.map_smul k p)).trans
          ((τ.proj_smul (φ k) (F p)).trans (congrArg (φ k • ·) (hb.proj_map p))))))
            (hb.map_smul k p)) }
  have hg' : IsProperMap fun w => (⟨Along.mk φ (g w), hfix w⟩ : fixedPart (Along φ Z) t) :=
    isProperMap_of_comp_of_inj (hg.continuous.subtype_mk _) continuous_subtype_val hg
      Subtype.val_injective
  have h₁ := (τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ Z) t)).pullClass_pullClass
    (isProperMap_fixedInclusion (X := Along φ Z) t) (map_continuous φ) hb' hg' continuous_id hb hg
      (map_continuous φ) (fun _ => rfl) (fun _ => rfl) z
  refine ⟨e, he, ?_⟩
  rw [← h₁, ← hb'.pullClass_repAct, ← hb'.pullClass_repAct, h, map_zero]

variable {G' Y P' : Type*} [Group G'] [TopologicalSpace G'] [TopologicalSpace Y] [T2Space Y]
  [TopologicalSpace P']

/-- **Pull-backs of a class that is zero at `t`** are zero at `t`. -/
theorem IsZeroAlong.pullClass [MulAction G' Y] [ContinuousSMul G' Y] [MulAction G' P']
    {τ' : CompactOperatorBundle G' Y H P'} {ω : G' →* G} (h : τ.IsZeroAlong φ t f z) {g : Y → Z}
    {F : P' → P} (hb : IsBundleMapAlong ω τ' τ g F) (hg : IsProperMap g) (hω : Continuous ω)
    {φ' : K →ₜ* G'} (hφ : ∀ k, φ k = ω (φ' k)) : τ'.IsZeroAlong φ' t f (hb.pullClass hg hω z) := by
  have hi := isProperMap_fixedInclusion (X := Along φ' Y) t
  have hb₁ := τ'.isBundleMapAlong_pullback φ' (fixedInclusion (X := Along φ' Y) t)
  have hc := hb.comp hb₁
  have hb₂ : IsBundleMapAlong φ.toMonoidHom
      ((τ'.along φ').pullback (fixedInclusion (X := Along φ' Y) t)) τ _ _ :=
    ⟨hc.continuous_map, hc.proj_map, hc.map_act,
      fun k p => (hc.map_smul k p).trans (congrArg (· • _) (hφ k).symm)⟩
  obtain ⟨e, he, h⟩ := h.exists_repAct_pullClass_eq_zero hb₂ (hg.comp hi) fun w => Subtype.ext w.2
  have hz := hb.pullClass_pullClass hg hω hb₁ hi (map_continuous φ') hb₂ (hg.comp hi)
    (map_continuous φ) hφ (fun _ => rfl) z
  exact isZeroAlong_iff.2 ⟨e, he, (congrArg (fun y => repAct e (repAct f y)) hz).trans h⟩

/-- The group may be changed in two steps. -/
theorem isZeroAlong_comp_iff {φ' : K →ₜ* G'} {ψ : G' →ₜ* G} :
    τ.IsZeroAlong (ψ.comp φ') t f z ↔ (τ.along ψ).IsZeroAlong φ' t f (τ.alongK0 ψ z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← τ.pullClass_along]
    exact h.pullClass (τ.isBundleMapAlong_along ψ) isProperMap_id (map_continuous ψ) fun _ => rfl
  · have hi := isProperMap_fixedInclusion (X := Along (ψ.comp φ') Z) t
    have hb := τ.isBundleMapAlong_pullback (ψ.comp φ') (fixedInclusion (X := Along (ψ.comp φ') Z) t)
    have hb' : IsBundleMapAlong φ'.toMonoidHom ((τ.along (ψ.comp φ')).pullback
        (fixedInclusion (X := Along (ψ.comp φ') Z) t)) (τ.along ψ) (fun y => Along.mk ψ y.1.out)
        (fun q => Along.mk ψ q.1.2.out) :=
      ⟨hb.continuous_map, hb.proj_map, hb.map_act, hb.map_smul⟩
    have hi' : IsProperMap fun y : fixedPart (Along (ψ.comp φ') Z) t => Along.mk ψ y.1.out := hi
    obtain ⟨e, he, h⟩ := h.exists_repAct_pullClass_eq_zero hb' hi' fun w => Subtype.ext w.2
    have hz := (congrArg (hb'.pullClass hi' (map_continuous φ')) (τ.pullClass_along ψ z)).symm.trans
      ((τ.isBundleMapAlong_along ψ).pullClass_pullClass isProperMap_id (map_continuous ψ) hb' hi'
        (map_continuous φ') hb hi (map_continuous (ψ.comp φ')) (fun _ => rfl) (fun _ => rfl) z)
    exact isZeroAlong_iff.2 ⟨e, he, (congrArg (fun y => repAct e (repAct f y)) hz).symm.trans h⟩

/-- **Pull-backs for one group** of a class that is zero at `t` are zero at `t`. -/
theorem IsZeroAlong.pullbackK0 [MulAction G Y] [ContinuousSMul G Y]
    (h : τ.IsZeroAlong φ t f z) {a : EquivariantMap G Y Z} (ha : IsProperMap a.1) :
    (τ.pullback a).IsZeroAlong φ t f (τ.pullbackK0 a ha z) := by
  rw [← τ.pullClass_pullback ha]
  exact h.pullClass (τ.isBundleMapAlong_pullback_id a) ha continuous_id fun _ => rfl

end fixed

end KTheory.CompactOperatorBundle

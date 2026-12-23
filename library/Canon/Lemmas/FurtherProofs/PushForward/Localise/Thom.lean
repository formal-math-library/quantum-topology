/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPart
import Canon.Lemmas.FurtherProofs.PushForward.Localise.FixedLines
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples

/-!
# The Thom homomorphism at an element of a commutative group

A twisted class is zero at an element `t` of a connected commutative group if its image under a
Thom homomorphism is.  The vectors that `t` fixes are a sum of lines, over which the Thom class is
the class of a linear symbol times a class of representations whose character does not vanish at
`t`, and the exterior product with the class of a linear symbol is injective.

## Main results

* `KTheory.CompactOperatorBundle.IsZeroAlong.exists_repAct_pullClass`: pull-backs to fixed points.
* `KTheory.CompactOperatorBundle.isProduct_pullClass_compFst`: pull-backs of products.
* `KTheory.CompactOperatorBundle.IsZeroAlong.of_isThomImage`: the injectivity.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] pullbackFramesAction

variable {K G H : Type*} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {φ : K →ₜ* G}

section fixed

variable [IsMulCommutative K] {Z Z' Q Q' : Type*} [TopologicalSpace Z] [T2Space Z] [MulAction G Z]
  [ContinuousSMul G Z] [TopologicalSpace Z'] [MulAction K Z'] [ContinuousSMul K Z']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G Z H Q} {σ' : CompactOperatorBundle K Z' H Q'} {t : K}
  {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))}

/-- **Classes that are zero at `t`** are killed over spaces that map to the points fixed by `t`. -/
theorem IsZeroAlong.exists_repAct_pullClass {z : equivariantK0 σ.action}
    (h : σ.IsZeroAlong φ t f z) {g : Z' → Z} {F : Q' → Q}
    (hb : IsBundleMapAlong φ.toMonoidHom σ' σ g F) (hg : IsProperMap g)
    (hfix : ∀ y, φ t • g y = g y) :
    ∃ e : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)), equivariantK0.character t e ≠ 0 ∧
      repAct e (repAct f (hb.pullClass hg (map_continuous φ) z)) = 0 := by
  obtain ⟨e, he, h0⟩ := h
  refine ⟨e, he, ?_⟩
  let g' : Z' → fixedPart (Along φ Z) t := fun y => ⟨Along.mk φ (g y), hfix y⟩
  have hg' : IsProperMap g' := isProperMap_of_comp_of_inj (hg.continuous.subtype_mk _)
    continuous_subtype_val hg Subtype.val_injective
  let F' : Q' → (σ.along φ).PullbackFrames (fixedInclusion t) := fun p =>
    ⟨(g' (σ'.proj p), Along.mk φ (F p)), (hb.proj_map p).symm⟩
  have hb' : IsBundleMapAlong (MonoidHom.id K) σ' ((σ.along φ).pullback (fixedInclusion t)) g' F' :=
    { continuous_map := ((hg'.continuous.comp σ'.continuous_proj).prodMk
        hb.continuous_map).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext (congrArg g' (σ'.proj_act p u)) (hb.map_act p u))
      map_smul := fun k p => Subtype.ext (Prod.ext (Subtype.ext ((hb.proj_map (k • p)).symm.trans
        ((congrArg σ.proj (hb.map_smul k p)).trans ((σ.proj_smul (φ k) (F p)).trans
          (congrArg (φ k • ·) (hb.proj_map p)))))) (hb.map_smul k p)) }
  let s := hb'.pullSections hg'
  have hs := sectionUnitMap_action s (hb'.pullSections_translate hg')
  let w := (σ.along φ).pullbackK0 (fixedInclusion t) (isProperMap_fixedInclusion t)
    (σ.alongK0 φ z)
  have key : equivariantK0.map (sectionUnitMap s) hs w = hb.pullClass hg (map_continuous φ) z := by
    let j : EquivariantMap K (fixedPart (Along φ Z) t) (Along φ Z) := fixedInclusion t
    have hj : IsProperMap j.1 := isProperMap_fixedInclusion t
    have hi := (σ.isBundleMapAlong_pullback φ j).pullSections_translate hj
    refine (congrArg _ (σ.pullClass_eq_pullbackK0 φ j hj z).symm).trans ?_
    refine (map_restrictMap (map_continuous φ) (sectionUnitMap_action_along _ hi) _ hs
      (fun k r => ?_) z).trans (restrictMap_congr _ (AlgHom.ext fun r => Unitization.ext ?_ ?_) _
        (sectionUnitMap_action_along _ (hb.pullSections_translate hg)) z)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, sectionUnitMap_action_along _ hi, hs]
    · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
      rfl
  have h1 : repAct e (repAct f w) = 0 := (congrArg _ (map_repAct _ _ f _).symm).trans h0
  exact (congrArg (fun y => repAct e (repAct f y)) key.symm).trans ((congrArg _
    (map_repAct _ hs f w).symm).trans ((map_repAct _ hs e _).symm.trans
      ((congrArg _ h1).trans (map_zero _))))

end fixed

section pull

variable {X Y Y' P V W : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Y'] [MulAction K Y']
  [ContinuousSMul K Y'] [TopologicalSpace P] [MulAction G P] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  {τ : CompactOperatorBundle G X H P} (a : EquivariantMap G Y X)
  (i : EquivariantMap K Y' (Along φ Y)) {v : W → V}

/-- The frames over `Y' × W` as frames over `Y × V`. -/
theorem isBundleMapAlong_compFst (hv : Continuous v)
    (hvg : ∀ (k : K) w, v (k • w) = φ.toMonoidHom k • v w) :
    IsBundleMapAlong φ.toMonoidHom (((τ.pullback a).along φ).pullback (compFst (V := W) i))
      (τ.pullback (compFst (V := V) a)) (fun y => ((i.1 y.1).out, v y.2))
      (fun r => ⟨((r.1.2.out.1.1, v r.1.1.2), r.1.2.out.1.2), r.1.2.out.2⟩) where
  continuous_map := by
    have h : Continuous fun r : ((τ.pullback a).along φ).PullbackFrames (compFst (V := W) i) =>
        (r.1.2.out : τ.PullbackFrames a) := continuous_snd.comp continuous_subtype_val
    have h' := continuous_subtype_val.comp h
    exact (((continuous_fst.comp h').prodMk (hv.comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val)))).prodMk (continuous_snd.comp h')).subtype_mk _
  proj_map r := Prod.ext r.2.symm rfl
  map_act _ _ := rfl
  map_smul k r := Subtype.ext (Prod.ext (Prod.ext rfl (hvg k r.1.1.2)) rfl)

/-- **Pull-backs of products with functions** to other bases. -/
theorem isProduct_pullClass_compFst {x : equivariantK0 (τ.pullback a).action} {u : ScalarK G V}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (h : (τ.scalarPairing a).IsProduct x u z) (hi : IsProperMap i.1) (hv : IsProperMap v)
    (hvg : ∀ (k : K) w, v (k • w) = φ.toMonoidHom k • v w) :
    (((τ.pullback a).along φ).scalarPairing i (V := W)).IsProduct
      (((τ.pullback a).along φ).pullbackK0 i hi ((τ.pullback a).alongK0 φ x))
      (scalarPull (map_continuous φ) hv hvg u)
      ((isBundleMapAlong_compFst (τ := τ) a i hv.continuous hvg).pullClass (hi.prodMap hv)
        (map_continuous φ) z) := by
  rw [← pullClass_eq_pullbackK0]
  exact Pairing.IsProduct.restrict (map_continuous φ) (Pairing.isPairingMap_of_comp rfl rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl) IsHomeomorph.id
    (((τ.pullback a).isBundleMapAlong_pullback φ i).pullSections_translate hi)
    (scalarsComp_translate hv hvg) ((isBundleMapAlong_compFst (τ := τ) a i hv.continuous
      hvg).pullSections_translate (hi.prodMap hv)) h

end pull

section zero

variable [IsTopologicalGroup K] [CompactSpace K] {X Y P W : Type*} [TopologicalSpace X]
  [MulAction K X] [ContinuousSMul K X] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace W] [T2Space W] [MulAction K W]
  [ContinuousSMul K W]

/-- A product with a class of functions that is zero, in the normed algebra of sections. -/
theorem exteriorMul_eq_zero_of_isProduct (τ : CompactOperatorBundle K X H P)
    (f : EquivariantMap K Y X) {x : equivariantK0 (τ.pullback f).action} {u : ScalarK K W}
    {z : equivariantK0 (τ.pullback (compFst (V := W) f)).action}
    (h : (τ.scalarPairing f (V := W)).IsProduct x u z) (hz : z = 0) :
    exteriorMul W (τ.pullback f).sectionsAction.l1Action
      (τ.pullback f).sectionsAction.continuous_l1Action
      (equivariantK0.map (scalarValues K W) scalarValues_action u)
      (equivariantK0.map (τ.pullback f).toNormed (τ.pullback f).toNormed_action x) = 0 := by
  have h' : equivariantK0.cross (τ.scalarPairing f (V := W)).commutingMaps x u = 0 :=
    h.map_eq_cross.symm.trans ((congrArg _ hz).trans (map_zero _))
  refine (map_cross_eq_exteriorMul _ (τ.thomValues f W) (τ.thomValues_action f W)
    (τ.pullback f).toNormed (τ.pullback f).toNormed_action (scalarValues K W) scalarValues_action
    (τ.thomValues_left f W) (τ.thomValues_right f W) x u).symm.trans ?_
  rw [h', map_zero]

end zero

section thom

variable [IsTopologicalGroup K] [CompactSpace K] [IsMulCommutative K] {X Y P V : Type}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y]
  [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace P] [MulAction G P] [TopologicalSpace V]
  [T2Space V] [MulAction G V] [ContinuousSMul G V]
  {τ : CompactOperatorBundle G X H P} {t : K} {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))}

/-- Multiplication by a class of functions is injective at `t` if this holds for its restriction to
a space of fixed points. -/
theorem IsZeroAlong.of_isProduct_of_fixed {u : ScalarK G V} {W : Type} [TopologicalSpace W]
    [T2Space W] [MulAction K W] [ContinuousSMul K W] {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ (k : K) w, v (k • w) = φ.toMonoidHom k • v w) (hfix : ∀ w : W, t • w = w)
    {c : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} (hc : equivariantK0.character t c ≠ 0)
    (hinj : ∀ {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
      (σ : K →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (y : equivariantK0 σ),
      exteriorMul W σ hσ (equivariantK0.map (scalarValues K W) scalarValues_action
        (scalarPull (map_continuous φ) hv hvg u)) y = 0 → repAct c y = 0)
    {a : EquivariantMap G Y X} {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (h : (τ.scalarPairing a).IsProduct x u z)
    (hz : (τ.pullback (compFst (V := V) a)).IsZeroAlong φ t f z) :
    (τ.pullback a).IsZeroAlong φ t f x := by
  let i : EquivariantMap K (fixedPart (Along φ Y) t) (Along φ Y) := fixedInclusion t
  have hi : IsProperMap i.1 := isProperMap_fixedInclusion t
  have hfix' : ∀ y : fixedPart (Along φ Y) t × W,
      φ t • ((i.1 y.1).out, v y.2) = ((i.1 y.1).out, v y.2) := fun y =>
    Prod.ext y.1.2 ((hvg t y.2).symm.trans (congrArg v (hfix y.2)))
  obtain ⟨e, he, h0⟩ := hz.exists_repAct_pullClass
    (isBundleMapAlong_compFst (τ := τ) a i hv.continuous hvg) (hi.prodMap hv) hfix'
  have h2 := ((isProduct_pullClass_compFst a i h hi hv hvg).repAct f).repAct e
  have h3 := hinj _ _ _ (exteriorMul_eq_zero_of_isProduct _ _ h2 h0)
  have h4 := (injective_iff_map_eq_zero _).1
    (((τ.pullback a).along φ).pullback i).map_toNormed_injective _ ((map_repAct _ _ c _).trans h3)
  exact ⟨repAct c e, fun h' => mul_ne_zero hc he
    ((FurtherProofs.CoherentStates.character_k0Product _ t c e).symm.trans h'),
    (congrArg _ (map_repAct _ _ f _)).trans ((repAct_repAct c e _).symm.trans h4)⟩

variable [ConnectedSpace K] [AddCommGroup V] [Module ℝ V] {q : V → ℝ} {S : SpinorModule G V q}

/-- **The Thom homomorphism is injective at an element of a connected commutative group.** -/
theorem IsZeroAlong.of_isThomImage {a : EquivariantMap G Y X}
    {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action} (h : τ.IsThomImage a S x z)
    (hz : (τ.pullback (compFst (V := V) a)).IsZeroAlong φ t f z) :
    (τ.pullback a).IsZeroAlong φ t f x := by
  obtain ⟨m, χ, v, hv, hvg, c, hfix, hc, hinj⟩ := S.exists_fixedLines φ t
  exact hz.of_isProduct_of_fixed hv hvg hfix hc hinj h

end thom

end KTheory.CompactOperatorBundle

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedOrigin

/-!
# Pull-backs of frames that come from a point

Frames of a twisting that come from a twisting of a point are pulled back along a proper map, also
for another group, and so are the push-forwards along them.

## Main results

* `KTheory.CompactOperatorBundle.pullClass_eq_pullbackK0`: two descriptions of the pull-back.
* `KTheory.CompactOperatorBundle.IsSplitRepresentationClass.pullClass`: pull-backs of
  representations.
* `KTheory.CompactOperatorBundle.PointFrames.exists_pull`: pull-backs of frames and push-forwards.
* `KTheory.CompactOperatorBundle.PointFrames.IsPush.comp`: push-forwards in other coordinates.
* `KTheory.scalarPull_scalarPull`, `KTheory.isProduct_scalarPull`: pull-backs of functions.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

section along

variable {G K Y Z H P : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Z H P) (φ : K →ₜ* G)
  (f : EquivariantMap K Y (Along φ Z))

/-- The projection of the frames of a pull-back for another group is a map along the
homomorphism. -/
theorem isBundleMapAlong_pullback :
    IsBundleMapAlong φ.toMonoidHom ((τ.along φ).pullback f) τ (fun y => (f.1 y).out)
      fun q : (τ.along φ).PullbackFrames f => (q.1.2).out where
  continuous_map := continuous_snd.comp continuous_subtype_val
  proj_map q := q.2.symm
  map_act _ _ := rfl
  map_smul _ _ := rfl

/-- The restriction to another group followed by the pull-back is the pull-back along the
homomorphism. -/
theorem pullClass_eq_pullbackK0 (hf : IsProperMap f.1) (x : equivariantK0 τ.action) :
    (τ.isBundleMapAlong_pullback φ f).pullClass hf (map_continuous φ) x =
      (τ.along φ).pullbackK0 f hf (τ.alongK0 φ x) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (τ.isBundleMapAlong_pullback φ f).pullClass hf (map_continuous φ))
    (ψ := ((τ.along φ).pullbackK0 f hf).comp (τ.alongK0 φ)) fun P => ?_) x
  simp only [AddMonoidHom.comp_apply, alongK0, pullbackK0, IsBundleMapAlong.pullClass,
    restrictMap_of, equivariantK0.restrict_of, equivariantK0.map_of]
  refine congrArg equivariantK0.of ?_
  simp only [EquivariantIdempotent.map, mapIdempotent, equivariantK0.restrictIdempotent]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  generalize P.matrix i j = a
  ext
  · simp [sectionUnitMap, alongUnit, pullbackUnit, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, alongUnit, pullbackUnit, Unitization.algebraMap_eq_inl]
    rfl

end along

section point

variable {G K Y Y' H Q Q' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Unique Y'] [MulAction K Y'] [ContinuousSMul K Y']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction K Q']
  {σ : CompactOperatorBundle G Y H Q} {σ' : CompactOperatorBundle K Y' H Q'} {ψ : K →* G} {k : ℕ}
  {R : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}

/-- **A class of a representation pulls back** to one of the restricted representation. -/
theorem IsSplitRepresentationClass.pullClass (h : σ.IsSplitRepresentationClass R c) {fy : Y' → Y}
    {Fσ : Q' → Q} (hσ : IsBundleMapAlong ψ σ' σ fy Fσ) (hfy : IsProperMap fy) (hψ : Continuous ψ) :
    σ'.IsSplitRepresentationClass (R.comp ψ) (hσ.pullClass hfy hψ c) := by
  obtain ⟨p, π, e, T, hπc, hπ, he, rfl, hT, hr, hR⟩ := h
  obtain ⟨p', rfl, hp'⟩ := hσ.exists_frame_lift hπ
  refine ⟨p', π.comp ψ,
    mapIdempotent (sectionUnitMap_action_along _ (hσ.pullSections_translate hfy)) hψ e, T,
    fun v => (hπc v).comp hψ, hp', fun i j => ?_, restrictMap_of _ _ _, hT,
    hr.trans (congrArg Set.range (funext fun x => funext fun i =>
      Finset.sum_congr rfl fun l _ => ?_)), fun k => hR (ψ k)⟩
  · show (sectionUnitMap _ (e.matrix i j)).fst = 0
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl, he i j]
  · refine congrArg (fun A : H →L[ℂ] H => A (x l))
      (?_ : _ = (sectionUnitMap _ (e.matrix i l)).snd.1 p')
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    rfl

end point

namespace PointFrames

variable {G K W W' Y Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace W'] [MulAction K W'] [ContinuousSMul K W']
  [TopologicalSpace Y] [T2Space Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P} {φ : K →ₜ* G}
  {f : EquivariantMap K Y (Along φ Z)} {J : EquivariantMap G W Z} {J' : EquivariantMap K W' Y}

/-- **Frames of a point pull back.** -/
theorem exists_pull (D : τ.PointFrames J) (hJ : IsOpenEmbedding J.1) (hf : IsProperMap f.1)
    (hJ' : IsOpenEmbedding J'.1) {v : W' → W} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = φ k • v w) (hfJ : ∀ w, (f.1 (J'.1 w)).out = J.1 (v w))
    (hrange : ∀ y, (f.1 y).out ∈ Set.range J.1 → y ∈ Set.range J'.1) :
    ∃ D' : ((τ.along φ).pullback f).PointFrames J', ∀ {u x}, D.IsPush hJ u x →
      D'.IsPush hJ' (scalarPull (map_continuous φ) hv hvg u)
        ((τ.along φ).pullbackK0 f hf (τ.alongK0 φ x)) := by
  let κ : CompactOperatorBundle K (WithTrivialAction K PUnit.{1}) H (Along φ D.Frames) :=
    D.twisting.along φ
  have hκ : IsBundleMapAlong φ.toMonoidHom κ D.twisting
      (id : PUnit → PUnit) (fun p : Along φ D.Frames => p.out) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hid : IsProperMap (id : PUnit.{1} → PUnit) := isProperMap_id
  have hr : κ.IsSplitRepresentationClass (1 : K →* Matrix (Fin 1) (Fin 1) ℂ)
      (hκ.pullClass hid (map_continuous φ) D.unit) :=
    D.isSplitRepresentationClass.pullClass hκ hid (map_continuous φ)
  have hE : IsBundleMap (κ.prodSpace W') ((τ.along φ).pullback f) (fun q => J'.1 q.2)
      fun q : Along φ D.Frames × W' => ⟨(J'.1 q.2, Along.mk φ (D.frame (q.1.out, v q.2))),
        (hfJ q.2).trans (D.isBundleMap.proj_map (q.1.out, v q.2)).symm⟩ :=
    { continuous_map := ((J'.1.continuous.comp continuous_snd).prodMk
        (D.isBundleMap.continuous_map.comp
          (continuous_fst.prodMk (hv.continuous.comp continuous_snd)))).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext rfl (D.isBundleMap.map_act (q.1.out, v q.2) u))
      map_smul := fun k q => Subtype.ext (Prod.ext (J'.2 k q.2)
        ((congrArg (fun w => D.frame (φ k • q.1.out, w)) (hvg k q.2)).trans
          (D.isBundleMap.map_smul (φ k) (q.1.out, v q.2)))) }
  refine ⟨⟨_, κ, _, hr, _, hE⟩, fun {u x} hx => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨_, isProduct_pullClass (map_continuous φ) hκ hid hv hvg hw, ?_⟩
  refine Eq.trans (IsBundleMapAlong.pullClass_push (τ.isBundleMapAlong_pullback φ f) hf
    (map_continuous φ) (hκ.prodSpace hv.continuous hvg) (hid.prodMap hv) D.isBundleMap
    (hJ.comp (Homeomorph.uniqueProd _ W).isOpenEmbedding) hE
    (hJ'.comp (Homeomorph.uniqueProd _ W').isOpenEmbedding) (fun _ => rfl) ?_ w).symm
      (τ.pullClass_eq_pullbackK0 φ f hf _)
  rintro y ⟨q, hq⟩
  obtain ⟨w', rfl⟩ := hrange y ⟨q.2, hq⟩
  exact ⟨(default, w'), rfl⟩

end PointFrames

end CompactOperatorBundle

section scalar

variable {G K L V V' W W' X : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [Group L] [TopologicalSpace L]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V']
  [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W]
  [TopologicalSpace W'] [MulAction K W'] [ContinuousSMul K W']
  [TopologicalSpace X] [MulAction L X] [ContinuousSMul L X]
  {ψ : K →* G} (hψ : Continuous ψ) {v : W → V} (hv : IsProperMap v)
  (hvg : ∀ k w, v (k • w) = ψ k • v w)

/-- The pull-back of a class of rank zero has rank zero. -/
theorem scalarPull_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K]
    [CompactSpace K] {u : ScalarK G V} (hu : u ∈ (trivialTwisting G V ℂ).twistedK) :
    scalarPull hψ hv hvg u ∈ (trivialTwisting K W ℂ).twistedK := by
  have hb : IsBundleMapAlong ψ (trivialTwisting K W ℂ) (trivialTwisting G V ℂ) v
      (fun r => (v r.1, r.2)) :=
    ⟨(hv.continuous.comp continuous_fst).prodMk continuous_snd, fun _ => rfl, fun _ _ => rfl,
      fun k r => (congrArg (fun r : W × Frame ℂ => (v r.1, r.2)) (smul_trivialTwisting k r)).trans
        ((Prod.ext (hvg k r.1) rfl : (v (k • r.1), r.2) = (ψ k • v r.1, r.2)).trans
          (smul_trivialTwisting (ψ k) (v r.1, r.2)).symm)⟩
  exact hb.augmentation_pullClass hv hψ hu

/-- Pull-backs compose. -/
theorem scalarPull_scalarPull {χ : L →* K} (hχ : Continuous χ) {w : X → W} (hw : IsProperMap w)
    (hwg : ∀ l x, w (l • x) = χ l • w x) {ω : L →* G} (hω : Continuous ω) {y : X → V}
    (hy : IsProperMap y) (hyg : ∀ l x, y (l • x) = ω l • y x) (h₁ : ∀ l, ω l = ψ (χ l))
    (h₂ : ∀ x, y x = v (w x)) (u : ScalarK G V) :
    scalarPull hχ hw hwg (scalarPull hψ hv hvg u) = scalarPull hω hy hyg u := by
  obtain rfl : ω = ψ.comp χ := MonoidHom.ext h₁
  obtain rfl : y = v ∘ w := funext h₂
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (scalarPull hχ hw hwg).comp (scalarPull hψ hv hvg))
    (ψ := scalarPull hω hy hyg) fun P => ?_) u
  simp only [AddMonoidHom.comp_apply, scalarPull, restrictMap_of]
  refine congrArg equivariantK0.of ?_
  simp only [mapIdempotent]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  generalize P.matrix i j = a
  ext
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    rfl

/-- The pull-back along the identity. -/
theorem scalarPull_id {v : V → V} (hv : IsProperMap v)
    (hvg : ∀ (g : G) w, v (g • w) = MonoidHom.id G g • v w) (h : ∀ w, v w = w) (u : ScalarK G V) :
    scalarPull continuous_id hv hvg u = u := by
  obtain rfl : v = id := funext h
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := scalarPull continuous_id hv hvg)
    (ψ := AddMonoidHom.id _) fun P => ?_) u
  simp only [AddMonoidHom.id_apply, scalarPull, restrictMap_of]
  refine congrArg equivariantK0.of ?_
  simp only [mapIdempotent]
  have h : P.matrix.map (sectionUnitMap (scalarsComp (G := G) (K := G) hv)) = P.matrix :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply]
      generalize P.matrix i j = a
      ext
      · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
      · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
        rfl
  cases P
  congr 1

/-- Pull-backs of products. -/
theorem isProduct_scalarPull {v' : W' → V'} (hv' : IsProperMap v')
    (hvg' : ∀ k w, v' (k • w) = ψ k • v' w) {u : ScalarK G V} {u' : ScalarK G V'}
    {s : ScalarK G (V × V')}
    (h : (trivialPairing G V V').IsProduct u u' s) :
    (trivialPairing K W W').IsProduct (scalarPull hψ hv hvg u) (scalarPull hψ hv' hvg' u')
      (scalarPull hψ (hv.prodMap hv') (fun k q => Prod.ext (hvg k q.1) (hvg' k q.2)) s) :=
  Pairing.IsProduct.restrict hψ (Pairing.isPairingMap_of_comp rfl rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl) IsHomeomorph.id (scalarsComp_translate hv hvg)
    (scalarsComp_translate hv' hvg')
    (scalarsComp_translate (hv.prodMap hv') fun k q => Prod.ext (hvg k q.1) (hvg' k q.2)) h

end scalar

section homeomorph

variable {G W W' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']

/-- The pull-back along a homeomorphism is inverse to the extension along it. -/
theorem scalarPush_scalarPull {k : EquivariantMap G W' W} (hk : IsHomeomorph k.1)
    (u : ScalarK G W) : scalarPush k hk.isOpenEmbedding (scalarPull (ψ := MonoidHom.id G)
      continuous_id hk.isClosedEmbedding.isProperMap k.2 u) = u := by
  have hk' := hk.isClosedEmbedding.isProperMap
  have he : ∀ a, (isBundleMap_scalar k).extendSection hk.isOpenEmbedding
      (scalarsComp (K := G) hk' a) = a := fun a => by
    refine Subtype.ext (funext fun ⟨x, r⟩ => ?_)
    obtain ⟨w, rfl⟩ := hk.surjective x
    exact ((isBundleMap_scalar k).injective hk.injective).extend_apply _ _ (w, r)
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (scalarPush k hk.isOpenEmbedding).comp
      (scalarPull (ψ := MonoidHom.id G) continuous_id hk' k.2))
    (ψ := AddMonoidHom.id _) fun P => ?_) u
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, scalarPull, restrictMap_of, scalarPush,
    IsBundleMap.push, equivariantK0.map_of]
  refine congrArg equivariantK0.of ?_
  simp only [mapIdempotent, EquivariantIdempotent.map]
  have h : (P.matrix.map (sectionUnitMap (scalarsComp (G := G) (K := G) hk'))).map
      (sectionUnitMap ((isBundleMap_scalar k).extendSection hk.isOpenEmbedding)) = P.matrix :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply]
      generalize P.matrix i j = a
      refine Unitization.ext ?_ ?_
      · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
      · simpa [sectionUnitMap, Unitization.algebraMap_eq_inl] using he a.snd
  cases P
  congr 1

end homeomorph

namespace CompactOperatorBundle.PointFrames

variable {G W W' Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  {J : EquivariantMap G W Z} {D : τ.PointFrames J} {hJ : IsOpenEmbedding J.1}

/-- **The push-forward in other coordinates.** -/
theorem IsPush.comp {u : ScalarK G W} {z : equivariantK0 τ.action} (h : D.IsPush hJ u z)
    (hu : u ∈ (trivialTwisting G W ℂ).twistedK) {k : EquivariantMap G W' W}
    (hk : IsHomeomorph k.1) : (D.comp k).IsPush (hJ.comp hk.isOpenEmbedding)
      (scalarPull (ψ := MonoidHom.id G) continuous_id hk.isClosedEmbedding.isProperMap k.2 u)
        z := by
  obtain ⟨z', hz', -⟩ := (D.comp k).existsUnique_isPush (hJ.comp hk.isOpenEmbedding)
    (scalarPull_mem_twistedK (ψ := MonoidHom.id G) continuous_id
      hk.isClosedEmbedding.isProperMap k.2 hu)
  have h' := hz'.of_comp (hJ := hJ) (hk := hk.isOpenEmbedding)
  rw [scalarPush_scalarPull hk] at h'
  rwa [(D.existsUnique_isPush hJ hu).unique h h']

end CompactOperatorBundle.PointFrames

end KTheory

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict
import Canon.Lemmas.KTheory.FHT.ThomRestrict

/-!
# Restriction of twisted groups in one degree and of suspended groups

A map of twistings along a homomorphism of compact groups gives one of their suspensions, and
the comparison of the twisted group in degree `-d` with the `d`-th suspended group of the sections
takes the pull-back of classes to the suspended map of the pull-back of sections.  So restriction
of twisted classes is injective when this suspended map is.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.suspension`: the suspension of a map.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.twistedKDegreeEquiv_pullClass`: the naturality.
* `KTheory.CompactOperatorBundle.injective_restrictK0_of_suspendedRestrict`: injectivity.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues continuous_mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] pullbackFramesAction

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {ψ : K →* G}
  {f : X' → X} {F : P' → P}

/-- The product of a map of the bases with the identity of the Euclidean space. -/
def suspendedBase (K G : Type*) (f : X' → X) (d : ℕ) (y : Suspended K X' d) : Suspended G X d :=
  (f y.1, WithTrivialAction.mk (WithTrivialAction.out y.2))

/-- The map of the frames of the suspensions of a map along a homomorphism. -/
def IsBundleMapAlong.suspendedFrame (hb : IsBundleMapAlong ψ τ' τ f F) (d : ℕ)
    (q : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap K (Suspended K X' d) X')) :
    τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X) :=
  ⟨(suspendedBase K G f d q.1.1, F q.1.2), (congrArg f q.2).trans (hb.proj_map q.1.2).symm⟩

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] in
/-- **The suspension of a map of twistings along a homomorphism.** -/
theorem IsBundleMapAlong.suspension (hb : IsBundleMapAlong ψ τ' τ f F) (hf : Continuous f)
    (hfg : ∀ (k : K) x, f (k • x) = ψ k • f x) (d : ℕ) :
    IsBundleMapAlong ψ (τ'.suspension d) (τ.suspension d) (suspendedBase K G f d)
      (hb.suspendedFrame d) where
  continuous_map := (((hf.comp (continuous_fst.comp (continuous_fst.comp
    continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_fst.comp
      continuous_subtype_val))).prodMk (hb.continuous_map.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext rfl (hb.map_act q.1.2 u))
  map_smul k q := Subtype.ext (Prod.ext (Prod.ext (hfg k q.1.1.1) rfl) (hb.map_smul k q.1.2))

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [MulAction G X] [ContinuousSMul G X] [MulAction K X'] [ContinuousSMul K X'] [Group G]
  [TopologicalSpace G] [Group K] [TopologicalSpace K] in
/-- The product of a proper map with the identity of the Euclidean space is proper. -/
theorem isProperMap_suspendedBase (hf : IsProperMap f) (d : ℕ) :
    IsProperMap (suspendedBase K G f d) :=
  hf.prodMap (isProperMap_id (X := EuclideanSpace ℝ (Fin d)))

/-- The pull-back of classes is the change of group followed by the map of sections. -/
theorem IsBundleMapAlong.pullClass_coe (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hψ : Continuous ψ) (u : τ.sectionsAction.k0) :
    hb.pullClass hf hψ (τ.twistedKEquiv u) =
      (τ'.twistedKEquiv (AlgAction.k0Map (hb.pullback hf) (hb.isEquivariant_pullback hψ hf)
        (τ.sectionsAction.k0Restrict ψ hψ u)) : equivariantK0 τ'.action) :=
  (AlgAction.coe_k0Map_k0Restrict hψ (hb.isEquivariant_pullback hψ hf) u).symm

variable (τ) in
/-- The map of sections of the comparison of a suspension with the functions on the Euclidean
space. -/
def degreeSections [T2Space X] (d : ℕ) :
    (τ.suspension d).Sections →ₙₐ[ℂ] C₀(EuclideanSpace ℝ (Fin d), τ.Sections) :=
  (ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
      (Homeomorph.refl (EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) ≃ₜ
        WithTrivialAction G (EuclideanSpace ℝ (Fin d))).toCocompactMap).comp
    ((τ.curry (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).comp
      ((τ.isBundleMap_suspension d).extend (Homeomorph.refl (Suspended G X d)).isOpenEmbedding))

/-- The map of sections is equivariant. -/
theorem isEquivariant_degreeSections [T2Space X] (d : ℕ) :
    (τ.suspension d).sectionsAction.IsEquivariant
      (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))) (τ.degreeSections d) :=
  AlgAction.IsEquivariant.comp (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (AlgAction.IsEquivariant.comp
      (isEquivariant_curry (Z := WithTrivialAction G (EuclideanSpace ℝ (Fin d))))
      ((τ.isBundleMap_suspension d).isEquivariant_extend _))

/-- The comparison is the map of the map of sections. -/
theorem twistedKDegreeEquiv_eq_k0Map [T2Space X] (d : ℕ) (x : τ.TwistedKDegree d) :
    τ.twistedKDegreeEquiv d x = AlgAction.k0Map (τ.degreeSections d)
      (τ.isEquivariant_degreeSections d) ((τ.suspension d).twistedKEquiv.symm x) :=
  ((AlgAction.k0Map_k0Map _ _ _).trans (AlgAction.k0Map_k0Map _ _ _)).trans
    (AlgAction.k0Map_congr _ _ (fun _ => rfl) _)

/-- **The comparison with the suspended groups commutes with pull-back.** -/
theorem IsBundleMapAlong.twistedKDegreeEquiv_pullClass [T2Space X] [T2Space X']
    (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hfg : ∀ (k : K) x, f (k • x) = ψ k • f x) (hψ : Continuous ψ) (d : ℕ)
    (x : τ.TwistedKDegree d) (x' : τ'.TwistedKDegree d)
    (hx : x'.val = (hb.suspension hf.continuous hfg d).pullClass
      (isProperMap_suspendedBase hf d) hψ x.val) :
    τ'.twistedKDegreeEquiv d x' =
      AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
        (EuclideanSpace ℝ (Fin d)) (τ.twistedKDegreeEquiv d x) := by
  have hb' := hb.suspension hf.continuous hfg d
  have hs := isProperMap_suspendedBase (K := K) (G := G) hf d
  have he : (τ'.suspension d).twistedKEquiv.symm x' =
      AlgAction.k0Map (hb'.pullback hs) (hb'.isEquivariant_pullback hψ hs)
        ((τ.suspension d).sectionsAction.k0Restrict ψ hψ
          ((τ.suspension d).twistedKEquiv.symm x)) := by
    refine Subtype.ext ?_
    exact hx.trans (hb'.pullClass_coe hs hψ ((τ.suspension d).twistedKEquiv.symm x))
  refine (twistedKDegreeEquiv_eq_k0Map d x').trans ((congrArg
    (AlgAction.k0Map (τ'.degreeSections d) (τ'.isEquivariant_degreeSections d)) he).trans ?_)
  refine Eq.trans ?_ (congrArg (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
    (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin d)))
      (twistedKDegreeEquiv_eq_k0Map d x)).symm
  refine (AlgAction.k0Map_k0Restrict_k0Map hψ (τ.isEquivariant_degreeSections d)
    (τ'.isEquivariant_degreeSections d)
    (AlgAction.IsEquivariant.mapValues (hb.isEquivariant_pullback hψ hf)
      (hb.continuous_pullback hf))
    (hb'.isEquivariant_pullback hψ hs) (fun s => ?_) _).symm
  refine ZeroAtInftyContinuousMap.ext fun w => Sections.ext fun p => ?_
  show (τ.isBundleMap_suspension d).extend (Homeomorph.refl (Suspended G X d)).isOpenEmbedding s
      (F p, WithTrivialAction.mk w) =
    (τ'.isBundleMap_suspension d).extend (Homeomorph.refl (Suspended K X' d)).isOpenEmbedding
      (hb'.pullback hs s) (p, WithTrivialAction.mk w)
  let q : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap K (Suspended K X' d) X') :=
    ⟨((τ'.proj p, WithTrivialAction.mk w), p), rfl⟩
  exact ((τ.isBundleMap_suspension d).extend_apply_map
      (Homeomorph.refl (Suspended G X d)).isOpenEmbedding s (hb.suspendedFrame d q)).trans
    ((τ'.isBundleMap_suspension d).extend_apply_map
      (Homeomorph.refl (Suspended K X' d)).isOpenEmbedding (hb'.pullback hs s) q).symm

section Restriction

variable [MulAction K X] [ContinuousSMul K X] [MulAction K P] {d : ℕ}
  {f' : EquivariantMap K (Suspended K X' d) X}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 800000 in
/-- **Restriction of twisted classes is injective when the suspended map of the pull-back of
sections is.** -/
theorem injective_restrictK0_of_suspendedRestrict [T2Space X] [T2Space X']
    (hb : IsBundleMapAlong ψ τ' τ f F) (hf : IsProperMap f)
    (hfg : ∀ (k : K) x, f (k • x) = ψ k • f x) (hψ : Continuous ψ)
    (hX : ∀ (k : K) (x : X), k • x = ψ k • x) (hP : ∀ (k : K) (p : P), k • p = ψ k • p)
    (h : IsRestrictionAlong ψ (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X) f'
      (suspendedBase K G f d))
    (hinj : Function.Injective (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
      (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin d)))) :
    Function.Injective fun x : τ.TwistedKDegree d => τ.restrictK0 ψ hψ hX hP h x.val := by
  have hb' := hb.suspension hf.continuous hfg d
  have hs := isProperMap_suspendedBase (K := K) (G := G) hf d
  let ι : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap K (Suspended K X' d) X') →
      (τ.comapGroup ψ hψ hX hP).PullbackFrames f' := fun q =>
    ⟨(q.1.1, F q.1.2), (h.comp_eq q.1.1).symm.trans ((congrArg f q.2).trans
      (hb.proj_map q.1.2).symm)⟩
  have hι : Continuous ι := (((continuous_fst.comp continuous_subtype_val).prodMk
    (hb.continuous_map.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  let φ := ((τ.comapGroup ψ hψ hX hP).pullback f').sectionsComp (τ'.suspension d)
    (isProperMap_id (X := Suspended K X' d)) ι hι (fun _ => rfl)
    fun q u => Subtype.ext (Prod.ext rfl (hb.map_act q.1.2 u))
  have hφ : ∀ k a, φ (((τ.comapGroup ψ hψ hX hP).pullback f').translate k a) =
      (τ'.suspension d).translate k (φ a) := fun k a =>
    sectionsComp_translate _ _ _ _ _ _ _ (ψ := MonoidHom.id K)
      (fun k q => Subtype.ext (Prod.ext rfl ((hb.map_smul k q.1.2).trans (hP k (F q.1.2)).symm)))
      k a
  have key : ∀ x : τ.TwistedKDegree d,
      equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ)
        (τ.restrictK0 ψ hψ hX hP h x.val) = hb'.pullClass hs hψ x.val := fun x => by
    refine (map_restrictMap hψ _ _ _ (fun k r => ?_) x.val).trans (restrictMap_congr hψ
      (AlgHom.ext fun r => Unitization.ext ?_ ?_) _ _ x.val)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, sectionUnitMap_action_along _
        (τ.restrictSections_translate ψ hψ hX hP h), sectionUnitMap_action φ hφ]
    · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    · refine Subtype.ext (funext fun q => ?_)
      simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
      rfl
  intro x y hxy
  have e : hb'.pullClass hs hψ x.val = hb'.pullClass hs hψ y.val :=
    (key x).symm.trans ((congrArg _ hxy).trans (key y))
  let x' : τ'.TwistedKDegree d :=
    ⟨hb'.pullClass hs hψ x.val, hb'.augmentation_pullClass hs hψ x.2⟩
  have e₁ := hb.twistedKDegreeEquiv_pullClass hf hfg hψ d x x' rfl
  have e₂ := hb.twistedKDegreeEquiv_pullClass hf hfg hψ d y x' e
  exact (τ.twistedKDegreeEquiv d).injective (hinj (e₁.symm.trans e₂))

end Restriction

end KTheory.CompactOperatorBundle

end

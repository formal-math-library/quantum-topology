/-
The fundamental classes of closed manifolds of the proofs and of the library.
-/
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.Lemmas.Links2.Proofs.SingularCohomology.CocycleHom
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.SingularHomology.Detection
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalClassDegree

/-!
# Fundamental classes of the proofs and the official ones

`Canon.IsFundamentalClass n X g` says that the topological manifold `X` is closed and that over each
component `g` has a free generator of the top homology of the component as its part. The official
notions are `Export.Manifold.IsFundamentalClass`, a class that induces the generators of the local
homology groups given by an orientation, and, for closed smooth manifolds with an orientation of
their tangent spaces, `BordismB.ClosedOrientedManifold.fundamentalClass`.

## Main results

* `Published2.Links.FundamentalClass.isFundamentalClass_iff`: for every closed topological manifold
  the classes of the proofs are the official fundamental classes of its orientations.
* `Published2.Links.FundamentalClass.isFundamentalClass_iff_existsUnique`: for every closed smooth
  manifold they are the official classes `[M]` of its orientations, one for each.
-/

open CategoryTheory AlgebraicTopology Set Topology TopManifold

noncomputable section

namespace Published2.Links.FundamentalClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The class in official singular homology of a finite chain without boundary. -/
abbrev classOf (c : singularChain X n) : singularHomology ℤ n X :=
  cycleClass ℤ (singularChainComplexB ℤ X) n ((singularChainLinearEquivFinsupp ℤ X n).symm c)

/-- Every class is the class of a finite chain without boundary. -/
theorem exists_classOf (z : singularHomology ℤ n X) :
    ∃ c : singularChain X n, singularChainBoundary X n c = 0 ∧ classOf c = z := by
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ n (K := singularChainComplexB ℤ X) z
  obtain ⟨c, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X n).symm.surjective c
  exact ⟨c, Checks.FundamentalOrientation.boundary_eq_zero_of_isCycle hc, rfl⟩

/-- The comparison of the chain complexes on finite chains. -/
theorem chainCompare_symm (c : singularChain X n) :
    ((CocycleHom.chainCompare X).f n).hom ((singularChainLinearEquivFinsupp ℤ X n).symm c) =
      otherChainEquiv X n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single σ k =>
    rw [otherChainEquiv_apply, chainToOther_single, ← CocycleHom.chainCompare_singularSimplexChain,
      ← map_zsmul]
    congr 1
    rw [LinearEquiv.symm_apply_eq, map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The class of a cycle in the homology of the proofs. -/
theorem otherHomologyEquiv_classOf {c : singularChain X (n + 1)}
    (hc : singularChainBoundary X (n + 1) c = 0) :
    otherHomologyEquiv (n + 1) X (classOf c) = Canon.cycleClass X n
      ⟨otherChainEquiv X (n + 1) c, CocycleHom.otherChainEquiv_mem_singularCycles hc⟩ := by
  have h := isCycle_singularChainLinearEquivFinsupp_symm c hc
  rw [show classOf c = _ from cycleClass_of_isCycle ℤ _ _ h]
  obtain ⟨h', e⟩ := CocycleHom.otherHomologyEquiv_homologyπ
    (((singularChainComplexB ℤ X).sc (n + 1)).moduleCatCyclesIso.inv.hom ⟨_, h⟩)
  refine e.trans (congrArg _ (Subtype.ext ?_))
  refine (congrArg ((CocycleHom.chainCompare X).f (n + 1)).hom
    (iCycles_moduleCatCyclesIso_inv ℤ _ _ h)).trans ?_
  exact chainCompare_symm c

/-- The chain `c` generates at `x`: every chain with boundary off `x` is homologous, relative to the
complement of `x`, to a multiple of `c`. -/
def GeneratesAt (c : singularChain X n) (x : X) : Prop :=
  ∀ d : singularChain X n, singularChainBoundary X n d ∈ singularChainsIn X {x}ᶜ (n - 1) →
    ∃ k : ℤ, HomologousRel {x}ᶜ (k • c) d

/-- A cycle generates at `x` exactly when its class generates the local homology at `x`. -/
theorem generatesAt_iff {c : singularChain X n} (hc : singularChainBoundary X n c = 0) (x : X) :
    GeneratesAt c x ↔ Submodule.span ℤ {relChainClass ({x}ᶜ : Set X) n c} = ⊤ := by
  have hb : singularChainBoundary X n c ∈ singularChainsIn X ({x}ᶜ : Set X) (n - 1) := by
    rw [hc]
    exact Submodule.zero_mem _
  have hk : ∀ k : ℤ, singularChainBoundary X n (k • c) ∈
      singularChainsIn X ({x}ᶜ : Set X) (n - 1) := fun k => by
    rw [map_zsmul, hc, smul_zero]
    exact Submodule.zero_mem _
  constructor
  · intro h
    refine eq_top_iff.2 fun κ _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℤ n κ
    obtain ⟨d, rfl⟩ := toRelativeChain_surjective _ n y
    have hd : singularChainBoundary X n d ∈ singularChainsIn X ({x}ᶜ : Set X) (n - 1) := by
      cases n with
      | zero => exact Submodule.zero_mem _
      | succ j =>
        rwa [isCycle_succ_iff, ← toRelativeChain_singularChainBoundary,
          toRelativeChain_eq_zero_iff] at hy
    obtain ⟨k, hkd⟩ := h d hd
    exact ⟨k, (int_smul_eq_zsmul _ k _).trans ((relChainClass_zsmul hb k).symm.trans
      (relChainClass_eq_of_homologousRel (hk k) hkd))⟩
  · intro h d hd
    obtain ⟨k, hkd⟩ := Submodule.mem_span_singleton.1
      (h.symm ▸ Submodule.mem_top : relChainClass ({x}ᶜ : Set X) n d ∈ _)
    exact ⟨k, Checks.FundamentalOrientation.homologousRel_of_relChainClass_eq (hk k) hd
      ((relChainClass_zsmul hb k).trans ((int_smul_eq_zsmul _ k _).symm.trans hkd))⟩

/-- The class of a cycle is an official fundamental class, for some orientation, exactly when the
cycle generates at every point. -/
theorem exists_isFundamentalClass_iff {c : singularChain X n}
    (hc : singularChainBoundary X n c = 0) :
    (∃ μ : ROrientation ℤ n X, Export.Manifold.IsFundamentalClass μ (classOf c)) ↔
      ∀ x, GeneratesAt c x := by
  have hb : singularChainBoundary X n c ∈ singularChainsIn X (univ : Set X)ᶜ (n - 1) := by
    rw [hc]
    exact Submodule.zero_mem _
  constructor
  · rintro ⟨μ, hμ⟩ x
    rw [generatesAt_iff hc,
      (Checks.FundamentalOrientation.isFundamentalClass_cycleClass_iff hc μ).1 hμ x]
    exact (μ.toFun x).span_eq_top
  · intro h
    have h' := fun x => (generatesAt_iff hc x).1 (h x)
    refine ⟨⟨fun x => ⟨relChainClass {x}ᶜ n c, h' x⟩, fun x =>
      ⟨univ, isOpen_univ, mem_univ x, relChainClass univᶜ n c, fun x' _ => ?_, fun x' _ =>
        restrict_relChainClass _ hb⟩⟩,
      (Checks.FundamentalOrientation.isFundamentalClass_cycleClass_iff hc _).2 fun _ => rfl⟩
    rw [restrict_relChainClass _ hb]
    exact h' x'

/-- Pushing a chain back and forth along a homeomorphism. -/
theorem push_push_symm (e : X ≃ₜ Y) (c : singularChain Y n) :
    singularChainPush n (e : C(X, Y)) (singularChainPush n (e.symm : C(Y, X)) c) = c := by
  rw [← singularChainPush_comp]
  have : ((e : C(X, Y)).comp (e.symm : C(Y, X))) = ContinuousMap.id Y := by
    ext y
    exact e.apply_symm_apply y
  rw [this]
  exact Finsupp.mapDomain_id

/-- Generation at a point is kept by homeomorphisms. -/
theorem GeneratesAt.push {c : singularChain X n} {x : X} (h : GeneratesAt c x) (e : X ≃ₜ Y) :
    GeneratesAt (singularChainPush n (e : C(X, Y)) c) (e x) := by
  intro d hd
  obtain ⟨k, w, u, hu, hw⟩ := h (singularChainPush n (e.symm : C(Y, X)) d) (by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ _ (S := {e x}ᶜ) (T := {x}ᶜ)
      (fun y hy hyx => hy ((e.symm_apply_eq).1 hyx)) hd)
  refine ⟨k, singularChainPush (n + 1) (e : C(X, Y)) w, singularChainPush n (e : C(X, Y)) u,
    singularChainPush_mem_singularChainsIn _ _ (S := {x}ᶜ) (T := {e x}ᶜ)
      (fun y hy hyx => hy (e.injective hyx)) hu, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  refine (congrArg (singularChainPush n (e : C(X, Y))) hw).trans ?_
  rw [map_sub, map_sub, push_push_symm, map_zsmul]

/-- Generation at a point is invariant under homeomorphisms. -/
theorem generatesAt_push_iff {c : singularChain X n} {x : X} (e : X ≃ₜ Y) :
    GeneratesAt (singularChainPush n (e : C(X, Y)) c) (e x) ↔ GeneratesAt c x := by
  refine ⟨fun h => ?_, fun h => h.push e⟩
  have h' := h.push e.symm
  rw [e.symm_apply_apply] at h'
  exact (push_push_symm e.symm c) ▸ h'

/-- A sum of chains of the two summands of a disjoint union generates at a point of the first
summand exactly when its part there does. -/
theorem generatesAt_inl_iff {a : singularChain X n} {b : singularChain Y n} {x : X} :
    GeneratesAt (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) b) (Sum.inl x) ↔
        GeneratesAt a x := by
  have hpre : (Sum.inl ⁻¹' ({Sum.inl x}ᶜ : Set (X ⊕ Y)) : Set X) = {x}ᶜ := by
    ext y
    simp
  have hl : ∀ {k : ℕ} {u : singularChain X k}, u ∈ singularChainsIn X {x}ᶜ k →
      singularChainPush k (ContinuousMap.sumInl : C(X, X ⊕ Y)) u ∈
        singularChainsIn (X ⊕ Y) {Sum.inl x}ᶜ k := fun hu =>
    singularChainPush_mem_singularChainsIn _ _ (S := {x}ᶜ) (T := {Sum.inl x}ᶜ)
      (fun y hy hyx => hy (Sum.inl_injective hyx)) hu
  have hr : ∀ {k : ℕ} (u : singularChain Y k),
      singularChainPush k (ContinuousMap.sumInr : C(Y, X ⊕ Y)) u ∈
        singularChainsIn (X ⊕ Y) {Sum.inl x}ᶜ k := fun u =>
    singularChainPush_mem_singularChainsIn _ _ (S := univ) (T := {Sum.inl x}ᶜ)
      (fun y _ hyx => Sum.inr_ne_inl hyx)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  constructor
  · intro h d hd
    obtain ⟨k, w, u, hu, hw⟩ := h (singularChainPush n ContinuousMap.sumInl d) (by
      rw [singularChainBoundary_singularChainPush]
      exact hl hd)
    obtain ⟨w₁, w₂, rfl⟩ := exists_singularChainPush_inl_add_inr (n + 1) w
    obtain ⟨u₁, u₂, rfl⟩ := exists_singularChainPush_inl_add_inr n u
    refine ⟨k, w₁, u₁, hpre ▸ mem_singularChainsIn_preimage_inl hu, ?_⟩
    have h1 : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y))
          (singularChainBoundary X (n + 1) w₁) +
        singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y))
          (singularChainBoundary Y (n + 1) w₂) =
        singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) (d - k • a - u₁) +
          singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) (-(k • b) - u₂) := by
      rw [map_add, singularChainBoundary_singularChainPush,
        singularChainBoundary_singularChainPush] at hw
      refine hw.trans ?_
      simp only [map_sub, map_neg, map_zsmul, smul_add]
      abel
    exact ((singularChainPush_inl_add_inr_inj n).1 h1).1
  · intro h d hd
    obtain ⟨d₁, d₂, rfl⟩ := exists_singularChainPush_inl_add_inr n d
    rw [map_add, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush] at hd
    obtain ⟨k, w, u, hu, hw⟩ := h d₁ (hpre ▸ mem_singularChainsIn_preimage_inl hd)
    refine ⟨k, singularChainPush (n + 1) ContinuousMap.sumInl w,
      singularChainPush n ContinuousMap.sumInl u +
        singularChainPush n ContinuousMap.sumInr (d₂ - k • b), add_mem (hl hu) (hr _), ?_⟩
    rw [singularChainBoundary_singularChainPush]
    refine (congrArg (singularChainPush n ContinuousMap.sumInl) hw).trans ?_
    simp only [map_sub, map_zsmul, smul_add]
    abel

/-- The class of a multiple of a cycle. -/
theorem classOf_zsmul {c : singularChain X n} (hc : singularChainBoundary X n c = 0) (k : ℤ) :
    classOf (k • c) = k • classOf c :=
  (congrArg _ ((singularChainLinearEquivFinsupp ℤ X n).symm.map_smul k c)).trans
    ((cycleClass_smul ℤ n k _ (isCycle_singularChainLinearEquivFinsupp_symm c hc)).trans
      (int_smul_eq_zsmul _ k _))

/-- The class of a sum of cycles. -/
theorem classOf_add {c d : singularChain X n} (hc : singularChainBoundary X n c = 0)
    (hd : singularChainBoundary X n d = 0) : classOf (c + d) = classOf c + classOf d :=
  (congrArg _ (map_add (singularChainLinearEquivFinsupp ℤ X n).symm c d)).trans
    (cycleClass_add ℤ n _ _ (isCycle_singularChainLinearEquivFinsupp_symm c hc)
      (isCycle_singularChainLinearEquivFinsupp_symm d hd))

/-- The class of a difference of cycles. -/
theorem classOf_sub {c d : singularChain X n} (hc : singularChainBoundary X n c = 0)
    (hd : singularChainBoundary X n d = 0) : classOf (c - d) = classOf c - classOf d :=
  (congrArg _ (map_sub (singularChainLinearEquivFinsupp ℤ X n).symm c d)).trans
    (cycleClass_sub ℤ n _ _ (isCycle_singularChainLinearEquivFinsupp_symm c hc)
      (isCycle_singularChainLinearEquivFinsupp_symm d hd))

/-- On a closed connected manifold of positive dimension a cycle whose class is a free generator
generates at every point. -/
theorem generatesAt_of_bijective_succ [ConnectedSpace X]
    (hX : Canon.IsClosedTopologicalManifold (n + 1) X) {c : singularChain X (n + 1)}
    (hc : singularChainBoundary X (n + 1) c = 0)
    (h : Function.Bijective fun k : ℤ => k • otherHomologyEquiv (n + 1) X (classOf c)) (x : X) :
    GeneratesAt c x := by
  have := hX.t2Space
  have := hX.compactSpace
  obtain ⟨_⟩ := hX.exists_chartedSpace
  rw [otherHomologyEquiv_classOf hc] at h
  have hloc := ((Canon.isFundamentalClass_iff_bijective.2 ⟨hX, h⟩).local_isomorphism x).1
  intro d hd
  obtain ⟨k, a, ha⟩ := hloc (otherChainEquiv X (n + 1) d) (by
    rw [Canon.IsCycleAway]
    exact (otherChainEquiv_d d).symm ▸ (otherChainEquiv_mem_chainsWithin_iff _).2 hd)
  obtain ⟨a, rfl⟩ := (otherChainEquiv X (n + 1 + 1)).surjective a
  let b : singularChain X (n + 1) := singularChainBoundary X (n + 1 + 1) a
  have hb : otherChainEquiv X (n + 1) b =
    Canon.singularBoundary X (n + 1) (otherChainEquiv X (n + 1 + 1) a) := otherChainEquiv_boundary a
  refine ⟨k, a, d - k • c - b, ?_, (sub_sub_cancel _ b).symm⟩
  rw [← otherChainEquiv_mem_chainsWithin_iff, map_sub, map_sub, map_zsmul, hb]
  exact ha

/-- A connected closed manifold of dimension zero is a point. -/
theorem eq_of_dim_zero [ConnectedSpace X] (hX : Canon.IsClosedTopologicalManifold 0 X) (x : X) :
    ({x}ᶜ : Set X) = ∅ := by
  have := hX.t2Space
  obtain ⟨e, he⟩ : x ∈ Canon.manifoldInterior 0 X := hX.interior_eq_univ ▸ mem_univ x
  have hsrc : e.source = {x} :=
    Set.ext fun y => ⟨fun hy => e.injOn hy he (Subsingleton.elim _ _), fun hy => hy ▸ he⟩
  have hcl : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hsrc ▸ e.open_source⟩
  rw [hcl.eq_univ (singleton_nonempty x), compl_univ]

/-- The class of a cycle in the homology of the space, read in a relative homology group. -/
theorem fromAbsolute_classOf {c : singularChain X n} (hc : singularChainBoundary X n c = 0)
    (S : Set X) :
    (relativeHomology.fromAbsolute ℤ (univ : Set X) S (subset_univ _) n).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ (Export.intoUniv X)) n).hom
        (classOf c)) = relChainClass S n c := by
  have hcyc := isCycle_singularChainLinearEquivFinsupp_symm c hc
  rw [homologyMap_cycleClass ℤ _ _ _ hcyc,
    relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ (isCycle_map ℤ _ _ _ hcyc)]
  rfl

/-- **Detection at a point**: on a closed connected manifold a cycle of the dimension of the
manifold whose class in the local homology at one point vanishes has class zero. -/
theorem classOf_eq_zero [ConnectedSpace X] (hX : Canon.IsClosedTopologicalManifold n X)
    {c : singularChain X n} (hc : singularChainBoundary X n c = 0) {x : X}
    (h : relChainClass ({x}ᶜ : Set X) n c = 0) : classOf c = 0 := by
  have := hX.t2Space
  have := hX.compactSpace
  suffices h0 : (HomologicalComplex.homologyMap (singularChainMap ℤ (Export.intoUniv X)) n).hom
      (classOf c) = 0 by
    refine (Export.bijective_toAlong n X).1 (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (relativeHomology.fromAbsolute ℤ (univ : Set X) (univ : Set X)ᶜ
      (subset_univ _) n).hom h0).trans (map_zero _)
  cases n with
  | zero =>
    have hS : IsEmpty ↥({x}ᶜ : Set X) := by
      rw [eq_of_dim_zero hX x]
      infer_instance
    exact (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (subset_univ ({x}ᶜ : Set X)) 0).1
      (((fromAbsolute_classOf hc _).trans h).trans (map_zero _).symm)
  | succ m =>
    have hY : ∀ y : X, ∃ (U : Set X) (φ : U → EuclideanHalfSpace (m + 1)),
        IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
      have := hX.secondCountable
      obtain ⟨e, he⟩ := (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        hX.interior_eq_univ).exists_chart y
      exact ⟨e.source, fun z => e z, e.open_source, he, e.isOpenEmbedding_restrict⟩
    exact eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ hY x _
      ((fromAbsolute_classOf hc _).trans h)

/-- **Closed connected manifolds**: a cycle generates at every point exactly when its class is a
free generator of the top homology. -/
theorem forall_generatesAt_iff [ConnectedSpace X] (hX : Canon.IsClosedTopologicalManifold n X)
    {c : singularChain X n} (hc : singularChainBoundary X n c = 0) :
    (∀ x, GeneratesAt c x) ↔
      Function.Bijective fun k : ℤ => k • otherHomologyEquiv n X (classOf c) := by
  have := hX.t2Space
  have hbij : (Function.Bijective fun k : ℤ => k • otherHomologyEquiv n X (classOf c)) ↔
      Function.Bijective fun k : ℤ => k • classOf c :=
    Canon.bijective_zsmul_map (f := (otherHomologyEquiv n X).toLinearMap.toAddMonoidHom)
      (otherHomologyEquiv n X).bijective
  let L := fun x : X => (HomologicalComplex.homologyMap (singularChainMap ℤ (Export.intoUniv X)) n ≫
    relativeHomology.fromAbsolute ℤ (univ : Set X) {x}ᶜ (subset_univ _) n).hom
  have hL : ∀ (x : X) {d : singularChain X n}, singularChainBoundary X n d = 0 →
      L x (classOf d) = relChainClass ({x}ᶜ : Set X) n d := fun x d hd => fromAbsolute_classOf hd _
  have hLk : ∀ (x : X) (k : ℤ) (z : singularHomology ℤ n X), L x (k • z) = k • L x z :=
    fun x k z => map_zsmul (L x) k z
  have hfree : ∀ x : X, GeneratesAt c x ↔ Function.Bijective fun k : ℤ => k • L x (classOf c) := by
    intro x
    obtain ⟨e, he⟩ : x ∈ Canon.manifoldInterior n X := hX.interior_eq_univ ▸ mem_univ x
    obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he
      finrank_euclideanSpace_fin
    rw [generatesAt_iff hc, span_singleton_eq_top_iff_bijective_smul hμ, hL x hc]
    exact iff_of_eq (congrArg _ (funext fun k => int_smul_eq_zsmul _ k _))
  constructor
  · intro h
    rw [hbij]
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hx := (hfree x).1 (h x)
    refine ⟨fun k l hkl => hx.1 ?_, fun z => ?_⟩
    · exact (hLk x k _).symm.trans ((congrArg (L x) hkl).trans (hLk x l _))
    · obtain ⟨d, hd, rfl⟩ := exists_classOf z
      obtain ⟨k, hk⟩ := hx.2 (L x (classOf d))
      refine ⟨k, ?_⟩
      have hkc : singularChainBoundary X n (k • c) = 0 := by rw [map_zsmul, hc, smul_zero]
      have hdk : singularChainBoundary X n (k • c - d) = 0 := by rw [map_sub, hkc, hd, sub_zero]
      have e : classOf (k • c - d) = k • classOf c - classOf d := by
        rw [classOf_sub hkc hd, classOf_zsmul hc]
      refine sub_eq_zero.1 (e.symm.trans (classOf_eq_zero hX hdk (x := x) ?_))
      rw [← hL x hdk, e]
      exact (map_sub (L x) _ _).trans (sub_eq_zero.2 ((hLk x k _).trans hk))
  · intro h x
    cases n with
    | zero =>
      have hS : IsEmpty ↥({x}ᶜ : Set X) := by
        rw [eq_of_dim_zero hX x]
        infer_instance
      have hE : IsEmpty ↥((univ : Set X)ᶜ) := by
        rw [compl_univ]
        infer_instance
      have h1 : Function.Bijective (HomologicalComplex.homologyMap
          (singularChainMap ℤ (Export.intoUniv X)) 0).hom :=
        ((relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
          (subset_univ ((univ : Set X)ᶜ)) 0).of_comp_iff' _).1 (Export.bijective_toAlong 0 X)
      exact (hfree x).2 ((Canon.bijective_zsmul_map (f := (L x).toAddMonoidHom)
        ((relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
          (subset_univ ({x}ᶜ : Set X)) 0).comp h1)).2 (hbij.1 h))
    | succ m => exact generatesAt_of_bijective_succ hX hc h x

/-- Generation at a point depends only on the class of the cycle. -/
theorem GeneratesAt.of_classOf_eq {c d : singularChain X n} (hc : singularChainBoundary X n c = 0)
    (hd : singularChainBoundary X n d = 0) (h : classOf c = classOf d) {x : X}
    (hx : GeneratesAt c x) : GeneratesAt d x := by
  rw [generatesAt_iff hd, ← fromAbsolute_classOf hd, ← h, fromAbsolute_classOf hc,
    ← generatesAt_iff hc]
  exact hx

/-- An open and closed part of a closed manifold is a closed manifold. -/
theorem isClosedTopologicalManifold_of_isClopen (hX : Canon.IsClosedTopologicalManifold n X)
    {S : Set X} (hS : IsClopen S) : Canon.IsClosedTopologicalManifold n S := by
  have := hX.t2Space
  have := hX.compactSpace
  have := hX.secondCountable
  refine ⟨isCompact_iff_compactSpace.1 hS.isClosed.isCompact, inferInstance, inferInstance,
    eq_univ_of_forall fun s => ?_⟩
  obtain ⟨e, he⟩ : (s : X) ∈ Canon.manifoldInterior n X := hX.interior_eq_univ ▸ mem_univ _
  have : Nonempty S := ⟨s⟩
  exact ⟨(hS.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
    mem_univ _, he⟩

/-- The inclusion of a subset. -/
abbrev incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A space is the disjoint union of an open and closed subset and its complement. -/
def sumHomeomorph {S : Set X} (hS : IsClopen S) : ↥S ⊕ ↥Sᶜ ≃ₜ X := by
  classical
  exact (Equiv.Set.sumCompl S).toHomeomorphOfContinuousOpen
    (continuous_sum_dom.2 ⟨continuous_subtype_val, continuous_subtype_val⟩)
    (isOpenMap_sum.2 ⟨hS.isOpen.isOpenMap_subtype_val,
      hS.isClosed.isOpen_compl.isOpenMap_subtype_val⟩)

/-- The sum of a chain of a subset and a chain of its complement, in the whole space. -/
theorem push_sumHomeomorph {S : Set X} (hS : IsClopen S) (a : singularChain S n)
    (b : singularChain ↥Sᶜ n) :
    singularChainPush n (sumHomeomorph hS : C(↥S ⊕ ↥Sᶜ, X))
      (singularChainPush n (ContinuousMap.sumInl : C(S, ↥S ⊕ ↥Sᶜ)) a +
        singularChainPush n (ContinuousMap.sumInr : C(↥Sᶜ, ↥S ⊕ ↥Sᶜ)) b) =
      singularChainPush n (incl S) a + singularChainPush n (incl Sᶜ) b := by
  rw [map_add, ← singularChainPush_comp, ← singularChainPush_comp]
  rfl

/-- The image of a cycle is a cycle. -/
theorem boundary_push (f : C(X, Y)) {c : singularChain X n}
    (hc : singularChainBoundary X n c = 0) :
    singularChainBoundary Y n (singularChainPush n f c) = 0 := by
  rw [singularChainBoundary_singularChainPush, hc, map_zero]

/-- The class of the image of a cycle is the image of its class. -/
theorem singularHomologyMap_classOf (f : C(X, Y)) {c : singularChain X n}
    (hc : singularChainBoundary X n c = 0) :
    Canon.singularHomologyMap n f (otherHomologyEquiv n X (classOf c)) =
      otherHomologyEquiv n Y (classOf (singularChainPush n f c)) := by
  rw [← otherHomologyEquiv_naturality]
  exact congrArg _ (homologyMap_cycleClass_symm f c hc)

/-- **The fundamental classes of the proofs are the official ones.**  A class `z` of a space `X` is
a fundamental class in the sense of the proofs exactly when `X` is a closed topological manifold and
`z` is the official fundamental class for some orientation of `X`, a locally consistent choice of
generators of the local homology groups. -/
theorem isFundamentalClass_iff (z : singularHomology ℤ n X) :
    Canon.IsFundamentalClass n X (otherHomologyEquiv n X z) ↔
      Canon.IsClosedTopologicalManifold n X ∧
        ∃ μ : ROrientation ℤ n X, Export.Manifold.IsFundamentalClass μ z := by
  obtain ⟨c, hc, rfl⟩ := exists_classOf z
  rw [exists_isFundamentalClass_iff hc]
  refine and_congr_right fun hX => ?_
  obtain ⟨_⟩ := hX.exists_chartedSpace
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have hS : ∀ x : X, IsClopen (connectedComponent x) := fun x =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hconn : ∀ x : X, ConnectedSpace (connectedComponent x) := fun x =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hcl := fun x => isClosedTopologicalManifold_of_isClopen hX (hS x)
  have hgen : ∀ (x : X) (a : singularChain (connectedComponent x) n)
      (b : singularChain ↥(connectedComponent x)ᶜ n) (w : connectedComponent x),
      GeneratesAt (singularChainPush n (incl _) a + singularChainPush n (incl _) b) (w : X) ↔
        GeneratesAt a w := fun x a b w => by
    rw [← push_sumHomeomorph (hS x)]
    exact (generatesAt_push_iff (sumHomeomorph (hS x)) (x := Sum.inl w)).trans generatesAt_inl_iff
  constructor
  · intro h x
    obtain ⟨a, b, hab, ha⟩ := h x
    obtain ⟨a, rfl⟩ := (otherHomologyEquiv n _).surjective a
    obtain ⟨b, rfl⟩ := (otherHomologyEquiv n _).surjective b
    obtain ⟨a, ha0, rfl⟩ := exists_classOf a
    obtain ⟨b, hb0, rfl⟩ := exists_classOf b
    have ha1 := boundary_push (incl (connectedComponent x)) ha0
    have hb1 := boundary_push (incl (connectedComponent x)ᶜ) hb0
    have hx := (hgen x a b _).2
      ((forall_generatesAt_iff (hcl x) ha0).2 ha ⟨x, mem_connectedComponent⟩)
    refine hx.of_classOf_eq (by rw [map_add, ha1, hb1, add_zero]) hc
      ((otherHomologyEquiv n X).injective ?_)
    rw [← hab, singularHomologyMap_classOf _ ha0, singularHomologyMap_classOf _ hb0, ← map_add]
    exact congrArg _ (classOf_add ha1 hb1)
  · intro h x
    obtain ⟨a, b, hab⟩ := exists_singularChainPush_inl_add_inr n
      (singularChainPush n
        ((sumHomeomorph (hS x)).symm : C(X, ↥(connectedComponent x) ⊕ ↥(connectedComponent x)ᶜ)) c)
    have hc' : singularChainPush n (incl (connectedComponent x)) a +
        singularChainPush n (incl (connectedComponent x)ᶜ) b = c := by
      rw [← push_sumHomeomorph (hS x), ← hab]
      exact push_push_symm (sumHomeomorph (hS x)) c
    have h0 : singularChainPush (n - 1) (ContinuousMap.sumInl :
          C(connectedComponent x, ↥(connectedComponent x) ⊕ ↥(connectedComponent x)ᶜ))
            (singularChainBoundary _ n a) +
        singularChainPush (n - 1) ContinuousMap.sumInr (singularChainBoundary _ n b) =
        singularChainPush (n - 1) ContinuousMap.sumInl 0 +
          singularChainPush (n - 1) ContinuousMap.sumInr 0 := by
      rw [← singularChainBoundary_singularChainPush, ← singularChainBoundary_singularChainPush,
        ← map_add, ← hab, singularChainBoundary_singularChainPush, hc]
      simp
    obtain ⟨ha0, hb0⟩ := (singularChainPush_inl_add_inr_inj _).1 h0
    have ha1 := boundary_push (incl (connectedComponent x)) ha0
    have hb1 := boundary_push (incl (connectedComponent x)ᶜ) hb0
    refine ⟨otherHomologyEquiv n _ (classOf a), otherHomologyEquiv n _ (classOf b), ?_,
      (forall_generatesAt_iff (hcl x) ha0).1 fun w => (hgen x a b w).1 (hc' ▸ h w)⟩
    rw [singularHomologyMap_classOf _ ha0, singularHomologyMap_classOf _ hb0, ← map_add]
    exact congrArg _ ((classOf_add ha1 hb1).symm.trans (congrArg _ hc'))

section Smooth

open BordismB
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The closed smooth manifold `M` with an orientation of its tangent spaces. -/
abbrev oriented (o : Manifold.Orientation (𝓡 n) M) : ClosedOrientedManifold n where
  carrier := M
  orientation := o

/-- **Closed smooth manifolds.**  On a closed smooth manifold `M` a class is a fundamental class in
the sense of the proofs exactly when it is the official fundamental class of `M` for an orientation
of the tangent spaces, and this orientation is then unique. -/
theorem isFundamentalClass_iff_existsUnique (z : singularHomology ℤ n M) :
    Canon.IsFundamentalClass n M (otherHomologyEquiv n M z) ↔
      ∃! o : Manifold.Orientation (𝓡 n) M, (oriented o).fundamentalClass = z := by
  have hM : Canon.IsClosedTopologicalManifold n M :=
    ⟨inferInstance, inferInstance,
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M,
      Canon.manifoldInterior_eq_univ_of_chartedSpace⟩
  rw [isFundamentalClass_iff, and_iff_right hM]
  constructor
  · rintro ⟨μ, hμ⟩
    have hor : Manifold.IsOrientableB (𝓡 n) M := by
      rw [Manifold.isOrientableB_iff_nonempty_rOrientation, finrank_euclideanSpace_fin]
      exact ⟨μ⟩
    obtain ⟨o₀⟩ := hor
    obtain ⟨o, ho, huniq⟩ := Checks.FundamentalOrientation.existsUnique_orientation
      (oriented o₀) μ
    refine ⟨o, ?_, ?_⟩
    · have h := Checks.FundamentalOrientation.isFundamentalClass_iff (oriented o) (μ := μ) ho z
      exact (h.1 hμ).symm
    · intro o' ho'
      refine huniq o' ?_
      rw [← ho'] at hμ
      exact hμ
  · rintro ⟨o, rfl, -⟩
    exact (Checks.FundamentalOrientation.existsUnique_rOrientation (oriented o)).exists

end Smooth

end Published2.Links.FundamentalClass

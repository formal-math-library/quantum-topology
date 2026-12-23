/-
The homology class of a filling: existence, uniqueness and invariance.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Lasagna.Decomposition.SurfaceFrames
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.ChainSupport

/-!
# The class of a lasagna filling with empty boundary link

Every filling of a manifold with empty boundary link represents exactly one class.  Two fillings
whose surfaces agree, with orientations, off a set of disjoint balls which contains all balls of
both have the same class; and so have a filling and its image under a map which is homotopic to
the identity.

## Main results

* `Lasagna.complexChain_eq`: the chain of the complex with given coefficients.
* `Lasagna.Filling.exists_hasClass`: existence.
* `Lasagna.Filling.HasClass.eq_of_agree`: fillings agreeing off balls.
* `Lasagna.Filling.HasClass.of_isCarriedTo`: invariance under maps homotopic to the identity.
* `Lasagna.Filling.hasClass_iff_of_isInsertion`: invariance under insertion.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace Lasagna

/-- A chain of the complex with given coefficients corresponds to those coefficients. -/
theorem complexChain_eq {W : Type} [TopologicalSpace W] (z : singularChain W 2) :
    complexChain z = (singularChainLinearEquivFinsupp ℤ W 2).symm z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact map_zero _
  | add a b ha hb =>
    rw [map_add, ← ha, ← hb]
    exact map_add _ a b
  | single σ n =>
    apply (singularChainLinearEquivFinsupp ℤ W 2).injective
    rw [LinearEquiv.apply_symm_apply, complexChain, Finsupp.linearCombination_single]
    refine ((singularChainLinearEquivFinsupp ℤ W 2).map_smul n _).trans ?_
    rw [singularChainLinearEquivFinsupp_ofSimplex, Equiv.symm_apply_apply, Finsupp.smul_single,
      smul_eq_mul, mul_one]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink} {ι' : Type} [Finite ι'] {L' : ι' → SphereLink}

/-- A parametrisation of the surface of a filling with empty boundary link carries the boundary
into the balls. -/
theorem Filling.mapsTo_boundary_balls (F : Filling o (OrientedFramedLink.empty I W) L)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {j : S → W} (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hinj : Injective j)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) I j s)) (hr : range j = F.surface.carrier) :
    MapsTo j ((𝓡∂ 2).boundary S) (⋃ i, (F.ball i).image) := by
  intro s hs
  have h : j s ∈ F.surface.boundary := F.surface.mapsTo_boundary_of_frames hj hinj hd hr hs
  rw [F.boundary_eq'] at h
  rcases h with h | h
  · exact absurd h (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty])
  · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, ⟨p, sphere_subset_closedBall p.2, hp⟩⟩

/-- **Existence.**  Every filling with empty boundary link represents a class. -/
theorem Filling.exists_hasClass (F : Filling o (OrientedFramedLink.empty I W) L) :
    ∃ x, F.HasClass x := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, hi₀, hinj₀, hd₀, -, -, -, hcar, -, hframes, -⟩ :=
    F.surface.exists_parametrization'
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_surface o₀
  let j : C(S₀, W) := ⟨i₀, hi₀.continuous⟩
  have hmem : singularChainBoundary W 2 (singularChainPush 2 j z) ∈
      singularChainsIn W (⋃ i, (F.ball i).image) 1 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ j
      (F.mapsTo_boundary_balls hi₀ hinj₀ hd₀ hcar.symm) hz.2.1
  obtain ⟨c, hc, hc'⟩ := exists_boundary_eq_of_mem_iUnion (k := 0) F.disjoint'
    (Or.inr fun i => (F.ball i).isCompact_image.isClosed)
    (fun i => (F.ball i).contractibleSpace_image) hmem
    (singularChainBoundary_singularChainBoundary 0 _)
  refine ⟨_, S₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o₀, j,
    z, -c, hi₀, hinj₀, hcar.symm, fun s b hb => ?_, hz, Submodule.neg_mem _ hc, ?_, rfl⟩
  · rw [hframes]
    exact ⟨s, b, hb, rfl⟩
  · change singularChainBoundary W 2 (singularChainPush 2 j z + -c) = 0
    rw [map_add, map_neg, ← hc', add_neg_cancel]

/-- **Fillings which agree off balls.**  Let the balls of two fillings lie in the union `C` of
finitely many disjoint balls `b`, off which their surfaces have the same points and every frame
of the first surface is one of the second.  Then their classes are equal. -/
theorem Filling.HasClass.eq_of_agree {F : Filling o (OrientedFramedLink.empty I W) L}
    {F' : Filling o (OrientedFramedLink.empty I W) L'}
    {x x' : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) (hx' : F'.HasClass x')
    {κ : Type} [Finite κ] (b : κ → Ball o)
    (hb : Pairwise fun i j => Disjoint (b i).image (b j).image)
    (hF : ∀ i, (F.ball i).image ⊆ ⋃ k, (b k).image)
    (hF' : ∀ i, (F'.ball i).image ⊆ ⋃ k, (b k).image)
    (hcar : F.surface.carrier \ (⋃ k, (b k).image) = F'.surface.carrier \ (⋃ k, (b k).image))
    (hframes : ∀ p ∈ F.surface.frames, p.1.proj ∉ (⋃ k, (b k).image) →
      p ∈ F'.surface.frames) :
    x = x' := by
  classical
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  obtain ⟨S', _, _, _, _, _, oS', j', z', c', hj', hinj', hr', hfr', hz', hc', hcyc', rfl⟩ := hx'
  set C := ⋃ k, (b k).image with hCdef
  have hC : IsClosed C := isClosed_iUnion_of_finite fun k => (b k).isCompact_image.isClosed
  obtain ⟨V, hV, hVd⟩ := exists_open_contractible_nhds b hb
  have hCU : C ⊆ ⋃ k, V k := iUnion_mono fun k => (hV k).2.1
  have hbC : ∀ {ι₀ : Type} [Finite ι₀] {L₀ : ι₀ → SphereLink}
      (G : Filling o (OrientedFramedLink.empty I W) L₀),
      (∀ i, (G.ball i).image ⊆ C) → G.surface.boundary ⊆ C := fun {_} [_] {_} G hG q hq => by
    rw [G.boundary_eq'] at hq
    rcases hq with h | h
    · exact absurd h (by simp [OrientedFramedLink.carrier, OrientedFramedLink.empty])
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hG i ⟨p, sphere_subset_closedBall p.2, hp⟩
  have key : HomologousRel (⋃ k, V k) (singularChainPush 2 j z) (singularChainPush 2 j' z') :=
    F.surface.homologousRel_push_of_frames F'.surface hz hz' hj hj' hinj hinj' hr hr' hfr hfr' hC
      (isOpen_iUnion fun k => (hV k).1) hCU (hbC F hF) (hbC F' hF') hcar hframes
  obtain ⟨w, u, hu, hw⟩ := key
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  change singularChainBoundary W 2 (singularChainPush 2 j' z' + c') = 0 at hcyc'
  have hrest : singularChainBoundary W 2 (u + c' - c) = 0 := by
    have h : u + c' - c = (singularChainPush 2 j' z' + c') - (singularChainPush 2 j z + c) -
        singularChainBoundary W 3 w := by
      rw [hw]; abel
    rw [h, map_sub, map_sub, hcyc, hcyc', sub_zero, zero_sub, neg_eq_zero]
    exact singularChainBoundary_singularChainBoundary 1 w
  have hrmem : u + c' - c ∈ singularChainsIn W (⋃ k, V k) 2 :=
    Submodule.sub_mem _ (Submodule.add_mem _ hu
      (singularChainsIn_mono ((iUnion_subset hF').trans hCU) _ hc'))
      (singularChainsIn_mono ((iUnion_subset hF).trans hCU) _ hc)
  obtain ⟨a, -, ha⟩ := exists_boundary_eq_of_mem_iUnion hVd (Or.inl fun k => (hV k).1)
    (fun k => (hV k).2.2) hrmem hrest
  rw [complexChain_eq, complexChain_eq]
  refine ((cycleClass_symm_eq_iff _ _ hcyc hcyc').2 ⟨-(w + a), ?_⟩)
  change singularChainBoundary W 3 (-(w + a)) =
    (singularChainPush 2 j z + c) - (singularChainPush 2 j' z' + c')
  rw [map_neg, map_add, hw, ha]
  abel

/-- **Uniqueness.**  A filling with empty boundary link represents one class only. -/
theorem Filling.HasClass.unique {F : Filling o (OrientedFramedLink.empty I W) L}
    {x x' : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) (hx' : F.HasClass x') :
    x = x' :=
  hx.eq_of_agree hx' F.ball F.disjoint' (subset_iUnion fun k => (F.ball k).image)
    (subset_iUnion fun k => (F.ball k).image) rfl fun _ hp _ => hp

omit [FiniteDimensional ℝ E] in
/-- Renaming the balls does not change the classes. -/
theorem Filling.hasClass_reindex_iff {F : Filling o (OrientedFramedLink.empty I W) L}
    (e : ι' ≃ ι) (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) :
    (F.reindex e).HasClass x ↔ F.HasClass x := by
  have hU : (⋃ i, ((F.reindex e).ball i).image) = ⋃ i, (F.ball i).image :=
    e.surjective.iUnion_comp fun i => (F.ball i).image
  constructor
  · rintro ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, hU ▸ h6, h7, h8⟩
  · rintro ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, hU.symm ▸ h6, h7, h8⟩

omit [FiniteDimensional ℝ E] in
/-- **Invariance under isotopy.**  A map of `W` to itself homotopic to the identity which carries
one filling to another carries its class to that of the other. -/
theorem Filling.HasClass.of_isCarriedTo {F : Filling o (OrientedFramedLink.empty I W) L}
    {F' : Filling o (OrientedFramedLink.empty I W) L'}
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) {f : W → W}
    (hf : ContMDiff I I ∞ f) (hfi : Injective f) (Φ : C(unitInterval × W, W))
    (h0 : ∀ p, Φ (0, p) = p) (h1 : ∀ p, Φ (1, p) = f p) {e : ι ≃ ι'}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : IsCarriedTo f e g F.ball L F.surface F'.ball L' F'.surface) : F'.HasClass x := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  obtain ⟨hcar, hfra, -, hball, -⟩ := hG
  let φ : C(W, W) := ⟨f, hf.continuous⟩
  have hballs : ∀ p ∈ ⋃ i, (F.ball i).image, φ p ∈ ⋃ i, (F'.ball i).image := fun p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨e i, (hball i).subset ⟨p, hi, rfl⟩⟩
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  set d := singularChainPush 2 j z + c with hd
  have hpush : singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c =
      singularChainPush 2 φ d := by
    rw [hd, map_add, singularChainPush_comp]
  have hcyc' : singularChainBoundary W 2 (singularChainPush 2 φ d) = 0 := by
    rw [singularChainBoundary_singularChainPush, hcyc, map_zero]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    φ.comp j, z, singularChainPush 2 φ c, hf.comp hj, hfi.comp hinj, ?_, fun s b hb => ?_, hz,
    singularChainPush_mem_singularChainsIn 2 φ hballs hc, ?_, ?_⟩
  · rw [← hcar, ← hr, ← range_comp]
    rfl
  · rw [← hfra]
    refine ⟨_, hfr s b hb, ?_⟩
    have hchain : mfderiv (𝓡∂ 2) I (f ∘ j) s =
        (mfderiv I I f (j s)).comp (mfderiv (𝓡∂ 2) I j s) :=
      mfderiv_comp s ((hf (j s)).mdifferentiableAt (by simp))
        ((hj s).mdifferentiableAt (by simp))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
        (⟨f (j s), T (b 0)⟩ : TangentBundle I W)) hchain).symm
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
        (⟨f (j s), T (b 1)⟩ : TangentBundle I W)) hchain).symm
  · change singularChainBoundary W 2
      (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c) = 0
    rw [hpush, hcyc']
  · change cycleClass ℤ _ 2 (complexChain d) =
      cycleClass ℤ _ 2 (complexChain (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c))
    rw [hpush, complexChain_eq, complexChain_eq]
    refine (cycleClass_symm_eq_iff _ _ hcyc hcyc').2 ⟨-prismOperator Φ 2 d, ?_⟩
    rw [map_neg, singularChainBoundary_prismOperator_succ, hcyc, map_zero, sub_zero,
      show homotopySlice Φ 1 = φ from ContinuousMap.ext h1,
      show homotopySlice Φ 0 = ContinuousMap.id W from ContinuousMap.ext h0]
    have hid : singularChainPush 2 (ContinuousMap.id W) d = d := by
      rw [singularChainPush, Finsupp.lmapDomain_apply,
        show singularSimplexMap 2 (ContinuousMap.id W) = id from
          funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
    erw [hid]
    abel

/-- **Invariance under insertion.**  Replacing the balls inside a bigger ball by this ball does
not change the class. -/
theorem Filling.hasClass_iff_of_isInsertion {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K : SphereLink} (D : Diagram L₁ K)
    (F₂ : Filling o (OrientedFramedLink.empty I W) fun i : Option ι₂ => i.elim K L₂)
    (F : Filling o (OrientedFramedLink.empty I W) (Sum.elim L₁ L₂))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) : F.HasClass x ↔ F₂.HasClass x := by
  obtain ⟨hl, hr, hcar, hframes, -⟩ := h
  set C := ⋃ k, (F₂.ball k).image with hC
  have hF : ∀ i, (F.ball i).image ⊆ C := by
    rintro (i | i) _ ⟨p, hp, rfl⟩
    · rw [hl i p hp]
      exact mem_iUnion.2 ⟨none, _, ball_subset_closedBall (D.image_subset' i ⟨p, hp, rfl⟩), rfl⟩
    · rw [hr i p hp]
      exact mem_iUnion.2 ⟨some i, p, hp, rfl⟩
  have hD : (F₂.ball none).toFun '' D.surface.carrier ⊆ C := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨none, p, D.carrier_subset' hp, rfl⟩
  have hcar' : F.surface.carrier \ C = F₂.surface.carrier \ C := by
    rw [hcar, union_sdiff_distrib, sdiff_eq_empty.2 hD, union_empty]
  have hfr : ∀ p ∈ F.surface.frames, p.1.proj ∉ C → p ∈ F₂.surface.frames := by
    intro p hp hpC
    rw [hframes] at hp
    refine hp.resolve_right fun ⟨q, hq, hqp⟩ => hpC (hD ?_)
    obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, -, -, -, -, -, -, hcar₀, -, hframes₀, -⟩ :=
      D.surface.exists_parametrization'
    rw [hframes₀] at hq
    obtain ⟨s, b, -, rfl⟩ := hq
    subst hqp
    exact ⟨i₀ s, hcar₀.symm.subset (mem_range_self s), rfl⟩
  obtain ⟨y, hy⟩ := F.exists_hasClass
  obtain ⟨y', hy'⟩ := F₂.exists_hasClass
  have hyy : y = y' :=
    hy.eq_of_agree hy' F₂.ball F₂.disjoint' hF (subset_iUnion fun k => (F₂.ball k).image) hcar' hfr
  exact ⟨fun hx => (hx.unique hy).trans hyy ▸ hy', fun hx => (hx.unique hy').trans hyy.symm ▸ hy⟩

end Lasagna

end

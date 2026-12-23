import Canon.Bridge.Proofs.Sutured.NotTaut.Flip
import Canon.Bridge.Proofs.Sutured.NotTaut.NoSphereLevel
import Canon.Bridge.Proofs.Sutured.NotTaut.SidedSmoothing
import Canon.Lemmas.Links2.Proofs.Hierarchy.Stage
import Canon.Lemmas.Links2.Proofs.TautSlab.Height
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ChiMinus

/-!
# Taut slabs and taut sutured manifolds

A map from a closed oriented 3-manifold to the circle with one as regular value is given. Cut along
the level one the manifold becomes an official sutured manifold without annuli and tori, in which
`R₊` and `R₋` are the two copies of the level: the copy of a thin slab. It is taut in the official
sense exactly when the slab is taut in the sense of the proofs, `Canon.Sutured.IsTautSlab`, and
`R(γ)` is incompressible.

The slab is compared with smooth surfaces that separate its two edges, the official notion with
pairs of surfaces in the class of `R(γ)`, which need not be smooth.

## Main definitions

* `Published2.Links.TautSlab.ForThinSlabs`

## Main results

* `Published2.Links.TautSlab.IsSlabCopy.eulerCharacteristic_le`,
  `Published2.Links.TautSlab.IsSlabCopy.isTaut`: a slab of fixed width.
* `Published2.Links.TautSlab.forThinSlabs_isTaut_iff`: all slabs of small width.
-/

open scoped Manifold ContDiff
open Set Filter Function Topology Metric

noncomputable section

namespace Published2.Links.TautSlab

open Canon.Sutured _root_.Sutured.NotTaut

/-- A homeomorphism carries irreducibility along. -/
theorem isIrreducible_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : Manifold3.IsIrreducible X) (e : X ≃ₜ Y) : Manifold3.IsIrreducible Y := fun c hc => by
  obtain ⟨f, hf, ho, hS⟩ := h (e.symm ∘ c) (e.symm.isOpenEmbedding.comp hc)
  refine ⟨e ∘ f, e.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact e.isOpenMap _ ho
  · rw [image_comp, hS, ← range_comp]
    exact congrArg range (funext fun x => e.apply_symm_apply _)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o₀ : Manifold.Orientation (𝓡 3) N}
  {φ : N → ℂ} {δ ε : ℝ} {e : M → N}

/-- The points of a compact regular level are planar. -/
theorem isPlanarAt_level {g : N → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {O A : Set N}
    (hO : IsOpen O) (hA : A = {x | x ∈ O ∧ (0 : ℝ) ≤ 1 ∧ g x = 0}) (hAc : IsCompact A)
    (hr : ∀ x ∈ A, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (x : A) : Surface.IsPlanarAt x := by
  obtain ⟨-, hB⟩ := Canon.isTopologicalManifoldWithBoundary_levelPart (isCompactSide_one (M := N))
    hg hO hA hAc hr fun _ _ h => absurd h one_ne_zero
  have hint : Canon.manifoldInterior 2 A = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (hB.trans (by simp))
  exact hint.superset (mem_univ x)

/-- The points of the level one are planar. -/
theorem isPlanarAt_sheet (hφ : IsCircleSheet φ) (x : ↥{y | φ y = 1}) : Surface.IsPlanarAt x :=
  isPlanarAt_level (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hφ.sheet_eq
    hφ.isCompact_sheet hφ.regular x

/-- The Euler characteristic of the zeros of a separating function in the slab. -/
theorem hasEulerChar_zeros (hφ : IsCircleSheet φ) {g : N → ℝ} (hg : IsSeparating φ δ g) {q : ℕ}
    (hq : Surface.HasChiMinus ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) q)
    (hs : SphereFree ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0})) :
    Canon.HasEulerChar ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) (-(q : ℤ)) := by
  have hn : Continuous fun x => Complex.normSq (φ x - 1) :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  refine hasEulerChar_neg hq (isPlanarAt_level hg.contMDiff
    (isOpen_lt (continuous_const (y := δ)) hn) (ext fun x => ⟨fun h => ⟨?_, zero_le_one, h.2⟩,
      fun h => ⟨show δ ≤ _ from le_of_lt h.1, h.2.2⟩⟩) ((isClosed_le continuous_const hn).inter
        (isClosed_singleton.preimage hg.contMDiff.continuous)).isCompact
    fun x hx => hg.regular x hx.1 hx.2) (hasNoSphere_coe_iff.2 hs)
  exact lt_of_le_of_ne h.1 fun h' => (hg.sign x h'.symm).1 h.2

namespace IsSlabCopy

/-- The zeros of a separating function in the slab and in the copy. -/
def zerosHomeomorph (hc : IsSlabCopy γ o₀ φ δ e) (g : N → ℝ) :
    ↥((g ∘ e) ⁻¹' {0}) ≃ₜ ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) :=
  (Homeomorph.setCongr (t := e ⁻¹' ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0})) <|
    ext fun x => ⟨fun h => ⟨show δ ≤ _ from
      sub_nonneg.1 (hc.range_eq.subset (mem_range_self x)), h⟩, fun h => h.2⟩).trans
        (hc.homeomorph fun _ h => h.1)

omit [CompactSpace N] in
/-- In a connected manifold the level of which is not empty, each component of the copy of a slab
has boundary points. -/
theorem nonempty_component_inter_boundary [ConnectedSpace N] (hc : IsSlabCopy γ o₀ φ δ e)
    (hφ : Continuous φ) (hδ : 0 < δ) {y : N} (hy : φ y = 1) (x : M) :
    (connectedComponent x ∩ (𝓡∂ 3).boundary M).Nonempty := by
  have hn : Continuous fun x => Complex.normSq (φ x - 1) :=
    Complex.continuous_normSq.comp (hφ.sub continuous_const)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  have hopen : IsOpen (e '' connectedComponent x) := by
    obtain ⟨O, hO, hOC⟩ :=
      hc.isEmbedding.isInducing.isOpen_iff.1 (isOpen_connectedComponent (x := x))
    rw [show e '' connectedComponent x = O ∩ {y | δ < Complex.normSq (φ y - 1)} from ?_]
    · exact hO.inter (isOpen_lt continuous_const hn)
    ext y
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hOC.superset hm, lt_of_le_of_ne (sub_nonneg.1 (hc.range_eq.subset (mem_range_self m)))
        fun h => disjoint_left.1 hne hm ((hc.mem_boundary_iff m).2 h.symm)⟩
    · rintro ⟨hyO, hy⟩
      obtain ⟨m, rfl⟩ := hc.range_eq.superset (sub_nonneg.2 (show δ < _ from hy).le)
      exact ⟨m, hOC.subset hyO, rfl⟩
  have hcl : IsClopen (e '' connectedComponent x) :=
    ⟨(isClosed_connectedComponent.isCompact.image hc.contMDiff.continuous).isClosed, hopen⟩
  obtain ⟨m, -, rfl⟩ := (hcl.eq_univ ⟨_, mem_image_of_mem e mem_connectedComponent⟩).superset
    (mem_univ y)
  have := hc.range_eq.subset (mem_range_self m)
  simp only [mem_ofPred_eq, hy, sub_self, map_zero, zero_sub] at this
  linarith

variable (hc : IsSlabCopy γ o₀ φ δ e) (hφ : IsCircleSheet φ) (hδ : IsThin φ δ) {a : ℕ}
  (ha : Surface.HasChiMinus ↥{y | φ y = 1} a)
include hc hφ hδ ha

/-- The Euler characteristic of the level. -/
theorem hasEulerChar_sheet (hs : HasNoSphere γ.surfaceR) :
    Canon.HasEulerChar ↥{y | φ y = 1} (-(a : ℤ)) := by
  obtain ⟨k⟩ := hc.nonempty_homeomorph hφ.norm_eq_one hδ
  exact hasEulerChar_neg ha (isPlanarAt_sheet hφ) (hasNoSphere_prod_bool_iff.1 (hs.of_homeomorph k))

/-- If the copy of a slab is taut, no separating surface without spheres has larger Euler
characteristic than the level. -/
theorem eulerCharacteristic_le (ht : γ.IsTaut) {g : N → ℝ} (hg : IsSeparating φ δ g)
    (hs : SphereFree ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0})) :
    Canon.eulerCharacteristic ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) ≤
      Canon.eulerCharacteristic ↥{x | φ x = 1} := by
  obtain ⟨-, hns, -, c, hcR, hmin⟩ := ht
  have hG := hc.isSidedHeight_comp hφ.norm_eq_one hδ hg
  obtain ⟨q, hq⟩ := hG.toIsRegularHeight.exists_hasChiMinus o
  obtain ⟨S, hSR, hSc⟩ := hG.exists_isHomologousToR hq
  have h1 := hmin S _ hSR hSc
  have h2 := (Manifold3.DoubleSum.EulerBound.of_hasChiMinus hcR).le_of_hasChiMinus
    (γ.isClosed_rPlus.union γ.isClosed_rMinus).isCompact
    (hc.hasChiMinus_surfaceR hφ.norm_eq_one hδ ha)
  have h3 := hasEulerChar_zeros hφ hg (hq.of_homeomorph (hc.zerosHomeomorph g)) hs
  rw [h3.eulerCharacteristic_eq,
    (hc.hasEulerChar_sheet hφ hδ ha (hasNoSphere_coe_iff.2 fun x hx =>
      not_nonempty_iff.1 (hns x hx))).eulerCharacteristic_eq]
  omega

/-- If no separating surface without spheres has larger Euler characteristic than the level, the
copy of the slab is taut, provided that it is irreducible and `R(γ)` is incompressible. -/
theorem isTaut [ConnectedSpace N] (hM : Manifold3.IsIrreducible M)
    (hs : HasNoSphere γ.surfaceR) (hi : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hle : ∀ g, IsSeparating φ δ g →
      SphereFree ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) →
        Canon.eulerCharacteristic ↥({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) ≤
          Canon.eulerCharacteristic ↥{x | φ x = 1}) : γ.IsTaut := by
  have hF := hc.hasEulerChar_sheet hφ hδ ha hs
  refine ⟨hM, fun x hx => not_nonempty_iff.2 (hasNoSphere_coe_iff.1 hs x hx), hi, 2 * a,
    hc.hasChiMinus_surfaceR hφ.norm_eq_one hδ ha, fun S c' hS hc' => ?_⟩
  rcases isEmpty_or_nonempty ↥{y | φ y = 1} with h | ⟨⟨y, hy⟩⟩
  · have := hF.unique Canon.hasEulerChar_of_isEmpty
    omega
  obtain ⟨G, q, hG, hq, h2q⟩ := exists_isSidedHeight_of_isHomologousToR γ hS hc'
  have hR := hc.surfaceR_eq hφ.norm_eq_one hδ.pos hδ.lt_one.le
  obtain ⟨G', hG', -, ⟨O, hO, hGO⟩, hn, hp⟩ := exists_flip hG
    (hc.nonempty_component_inter_boundary hφ.contMDiff.continuous hδ.pos hy)
    (fun z hz h => ⟨z, mem_connectedComponentIn h,
      (hR.superset hz).resolve_left fun hz => (hG.pos_of_mem z hz).not_gt h⟩)
    fun z hz h => ⟨z, mem_connectedComponentIn h,
      (hR.superset hz).resolve_right fun hz => (hG.neg_of_mem z hz).not_gt h⟩
  obtain ⟨q', hq'⟩ := hG'.toIsRegularHeight.exists_hasChiMinus o
  have hqq : q' ≤ q := by
    have hb : Manifold3.DoubleSum.EulerBound (G' ⁻¹' {0}) q := fun Z hZ ⟨W, hW, hZW⟩ =>
      Manifold3.DoubleSum.EulerBound.of_hasChiMinus hq Z hZ
        ⟨O ∩ W, hO.inter hW, by rw [hZW, hGO, inter_assoc]⟩
    exact hb.le_of_hasChiMinus (isClosed_singleton.preimage hG'.contMDiff.continuous).isCompact hq'
  obtain ⟨g, hg, hge⟩ := hc.exists_extension hφ hδ hG'
  let k := (Homeomorph.setCongr hge.symm).trans (hc.zerosHomeomorph g)
  have hZ : SphereFree ({x | δ ≤ Complex.normSq (φ x - 1)} ∩ g ⁻¹' {0}) :=
    hasNoSphere_coe_iff.1 ((hasNoSphere_coe_iff.2 fun z _ => not_nonempty_iff.1
      (hG'.not_nonempty_homeomorph_sphere_component hM hn hp z)).of_homeomorph k)
  have h1 := hle g hg hZ
  rw [(hasEulerChar_zeros hφ hg (hq'.of_homeomorph k) hZ).eulerCharacteristic_eq,
    hF.eulerCharacteristic_eq] at h1
  omega

end IsSlabCopy

/-- A property of sutured manifolds holds for the copies of all slabs of small width. -/
def ForThinSlabs (o₀ : Manifold.Orientation (𝓡 3) N) (φ : N → ℂ)
    (P : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M},
      _root_.Sutured.SuturedManifold o → Prop) : Prop :=
  ∃ ε > 0, ∀ δ ∈ Ioc (0 : ℝ) ε, ∀ {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} (γ : _root_.Sutured.SuturedManifold o) (e : M → N),
    IsSlabCopy γ o₀ φ δ e → P γ

/-- **Taut slabs are taut sutured manifolds.** Let `φ` be a map from a connected closed oriented
3-manifold to the circle with one as regular value. The official sutured manifolds that are copies
of its thin slabs are taut exactly when the slab is taut in the sense of the proofs and, in these
copies, `R(γ)` is incompressible and has no sphere components. -/
theorem forThinSlabs_isTaut_iff [ConnectedSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    (hφ : IsCircleSheet φ) : ForThinSlabs o₀ φ (fun γ => γ.IsTaut) ↔
      IsTautSlab φ ∧ ForThinSlabs o₀ φ fun γ =>
        HasNoSphere γ.surfaceR ∧ Manifold3.IsLoopIncompressible γ.surfaceR := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ε₀, hε₀, hthin⟩ := exists_isThin hφ
  -- irreducibility of the copy
  have hirr : ∀ {δ : ℝ} (hδ : IsThin φ δ) {M : Type} [TopologicalSpace M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
      {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o} {e : M → N},
      IsSlabCopy γ o₀ φ δ e → (Manifold3.IsIrreducible M ↔
        Canon.Chartwise.SpheresBoundBalls {x | δ < Complex.normSq (φ x - 1)}) := by
    intro δ hδ M _ _ _ _ _ o γ e hc
    have h := Hierarchy.isIrreducible_side_iff o₀.toOther hδ.isCompactSide
    simp only [sub_pos] at h
    let k := hc.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hc.range_eq)
    exact ⟨fun hM => h.1 (isIrreducible_of_homeomorph hM k),
      fun hS => isIrreducible_of_homeomorph (h.2 hS) k.symm⟩
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨⟨min ε (ε₀ / 2), by positivity, fun δ hδ => ?_⟩, ε, hε,
      fun δ hδ M _ _ _ _ _ o γ e hc => ?_⟩
    · have hδ₀ := hδ.2.trans (min_le_right _ _)
      have ht := hthin δ ⟨hδ.1, by linarith⟩
      obtain ⟨M, _, _, _, _, _, o, γ, e, hc⟩ := exists_isSlabCopy o₀ hφ ht
      obtain ⟨a, ha⟩ := hc.exists_hasChiMinus ht (hthin ε₀ ⟨hε₀, le_rfl⟩) (by linarith)
      have hγ := h δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ γ e hc
      exact ⟨ht.isCompactSide, (hirr ht hc).1 hγ.1, fun g h1 h2 h3 =>
        hc.eulerCharacteristic_le hφ ht ha hγ ⟨h1, h2, h3⟩⟩
    · obtain ⟨-, hns, hi, -⟩ := h δ hδ γ e hc
      exact ⟨hasNoSphere_coe_iff.2 fun x hx => not_nonempty_iff.1 (hns x hx), hi⟩
  · rintro ⟨⟨ε, hε, h⟩, ε', hε', h'⟩
    refine ⟨min (min ε ε') (ε₀ / 2), by positivity, fun δ hδ M _ _ _ _ _ o γ e hc => ?_⟩
    have hδ₀ := hδ.2.trans (min_le_right _ _)
    have hδ₁ := hδ.2.trans (min_le_left _ _)
    have ht := hthin δ ⟨hδ.1, by linarith⟩
    obtain ⟨a, ha⟩ := hc.exists_hasChiMinus ht (hthin ε₀ ⟨hε₀, le_rfl⟩) (by linarith)
    obtain ⟨-, hb, hle⟩ := h δ ⟨hδ.1, hδ₁.trans (min_le_left _ _)⟩
    obtain ⟨hs, hi⟩ := h' δ ⟨hδ.1, hδ₁.trans (min_le_right _ _)⟩ γ e hc
    exact hc.isTaut hφ ht ha ((hirr ht hc).2 hb) hs hi fun g hg =>
      hle g hg.contMDiff hg.regular hg.sign

end Published2.Links.TautSlab

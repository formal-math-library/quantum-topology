/-
A flat tangle of a planar handlebody is known by its centre lines.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCircles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.HalfStick
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.HandlebodyRegion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.IsotopicTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelIsotopy
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelSplit
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LiftedIsotopy

/-!
# The uniqueness of flat tangles

Two flat tangles of a planar handlebody whose centre lines at level zero join the same ends of
strands in every cell of the graph, with circles round the same holes above them, are isotopic.  So
a flat vector and a graph-like vector are determined by their data.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isMoved_of_isPaired`: such tangles are isotopic.
* `FurtherTheorems.GraphLikeBasis.IsFlatVector.unique`: flat vectors are unique.
* `FurtherTheorems.GraphLikeBasis.IsFlatGraphVector.unique`: graph-like vectors are unique.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Skein FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Region

variable {W : Type*} [TopologicalSpace W] [T2Space W] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W]
  [IsManifold I ∞ W] {N A : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- **A link off a closed set** is a link of the region without this set. -/
theorem isRelLinkParam_diff (h : IsRelLinkParam I N ξ b a) (hA : IsClosed A)
    (hd : Disjoint (bandSet b ∪ arcSet a) A) : IsRelLinkParam I (N \ A) ξ b a := by
  have hint : ∀ x ∉ A, x ∈ interior (N \ A) ↔ x ∈ interior N := fun x hx => by
    rw [Set.sdiff_eq, interior_inter, hA.isOpen_compl.interior_eq, mem_inter_iff, mem_compl_iff,
      and_iff_left hx]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, fun i s t ht => (hint _ fun hx => disjoint_left.1 hd (.inl ⟨i, s, t, ht, rfl⟩) hx).2
    (h2 i s t ht), h3, h4, h5, h6, fun j p hp => ?_, h8⟩
  have hx : a j p ∉ A := fun hx =>
    disjoint_left.1 hd (.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩) hx
  have key : ∀ M : Set W, a j p ∈ M → (a j p ∈ regionBoundary I M ↔
      ¬ (a j p ∈ interior M ∧ I.IsInteriorPoint (a j p))) := fun M hM => by
    rw [← mem_diff_regionBoundary_iff, Set.mem_sdiff, and_iff_right hM, not_not]
  obtain ⟨hN, he⟩ := h7 j p hp
  exact ⟨⟨hN, hx⟩, by rw [← he, key _ hN, key (N \ A) ⟨hN, hx⟩, hint _ hx]⟩

/-- The centre lines of a relative framed link form a compact set. -/
theorem isCompact_of_isRelFramingOf {L K : Set W} (h : Directed.IsRelFramingOf I N ξ L K) :
    IsCompact K := by
  obtain ⟨-, n, m, b, a, h, -, rfl⟩ := h
  change IsCompact (coreSet b a)
  rw [IsFlatParam.coreSet_eq]
  refine (isCompact_iUnion fun i => ?_).union (isCompact_iUnion fun j => ?_)
  · have hp : Function.Periodic (fun s => b i (s, 0)) 1 := fun s => h.1.2.1 i s 0
    rw [← hp.image_Icc one_pos 0]
    exact isCompact_Icc.image ((h.1.1 i).continuous.comp (Continuous.prodMk_left 0))
  · exact isCompact_Icc.image_of_continuousOn ((h.2.2.1 j).continuousOn.comp
      (Continuous.prodMk_left 0).continuousOn fun s hs => ⟨hs, by norm_num⟩)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I W] {X : Type*} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [CompactSpace X] {κ : X → W} {ζ : Fin k → ℝ → X}

/-- **A relative framing in an embedded manifold** is one in its image. -/
theorem isRelFramingOf_image (hκ : ContMDiff (𝓡∂ (2 + 1)) I ∞ κ) (hinj : Injective κ)
    (hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) I κ y)) {T K : Set X}
    (h : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ζ T K) :
    Directed.IsRelFramingOf I (range κ) (fun i t => κ (ζ i t)) (κ '' T) (κ '' K) := by
  obtain ⟨-, n, m, b, a, hp, rfl, rfl⟩ := h
  have hint := mem_interior_range_iff hκ hinj hbij
  have hp' : IsRelLinkParam I (range κ) (fun i t => κ (ζ i t)) (fun i p => κ (b i p))
      fun j p => κ (a j p) := by
    refine hp.comp_left hκ hinj.injOn (fun x _ => (hbij x).1) (fun x _ hx =>
      mem_diff_regionBoundary_iff.2 ⟨(hint x).2 ?_, BoundarylessManifold.isInteriorPoint⟩)
      (fun x _ hx => ⟨mem_range_self x, ?_⟩) fun _ _ _ _ _ => rfl
    · exact (mem_diff_regionBoundary_iff.1 ⟨mem_univ x, hx⟩).2
    · refine .inl ⟨subset_closure (mem_range_self x), fun h => ?_⟩
      exact (mem_diff_regionBoundary_iff.2 ⟨by simp, (hint x).1 h⟩).2 hx
  refine ⟨⟨n, m, _, _, hp', by rw [image_union, bandSet_comp, arcSet_map]⟩, n, m, _, _, hp',
    by rw [image_union, bandSet_comp, arcSet_map], ?_⟩
  exact (relCoreSet_comp κ b a).symm

end Region

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {S E : ExtendedSurface}

/-- The tangle `T` of the handlebody `H`, presented by `κ`, is **flat over the curves `C`** with a
circle round the hole of the loop `f q` for each `q` in `s`: its bands are horizontal, and its
centre lines are `C` at level zero and the circles, at different positive levels. -/
def IsFlatTangle (G : StripGraph F nV nE) (P : BandedPoints S) (H : ExtendedBordismB E S)
    (κ : H.toBordismB.carrier → F × ℝ) {ι : Type*} (f : ι → Fin nE) (s : Finset ι) (C : Set F)
    (T : Set H.toBordismB.carrier) : Prop :=
  ∃ (Z : ι → Set F) (l : ι → ℝ) (K : Set H.toBordismB.carrier),
    (∀ q ∈ s, 0 < l q ∧ ∃ D, G.IsTangleState (Pi.single (f q) 1) D (Z q)) ∧ InjOn l s ∧
    Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) T K ∧
    κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q} ∧ κ '' T ⊆ univ ×ˢ insert 0 (l '' s)

variable {G : StripGraph F nV nE} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {colour : Fin nE → ℕ} {ι : Type*} {f : ι → Fin nE} {s : Finset ι} {C C' : Set F}
  {T T' : Set H.toBordismB.carrier}

/-- The parts of a flat tangle at level zero and above it. -/
theorem IsFlatTangle.exists_split (hκ : IsFlatPresentation G o point P H κ)
    (hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t))).2 = 0)
    (h : IsFlatTangle G P H κ f s C T) :
    ∃ (r : ℕ) (c : Fin r → ℝ × ℝ → F × ℝ), IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c ∧
      (∀ i s t, |t| ≤ 1 → c i (s, t) ∈ interior (range κ)) ∧
      κ '' T \ univ ×ˢ {0} = bandSet c ∧
      Directed.IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (range κ) (fun j t =>
        κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)))
        (κ '' T ∩ univ ×ˢ {0}) (C ×ˢ {0}) := by
  obtain ⟨Z, l, K, hZ, hl, hTK, hK, hT⟩ := h
  obtain ⟨r, c, hc, hcN, -, hcT, -, hC⟩ := exists_level_split (s.finite_toSet.image l) hξ
    (isRelFramingOf_image hκ.contMDiff hκ.injective hκ.bijective_mfderiv hTK) hT
  refine ⟨r, c, hc, hcN, ?_, ?_⟩
  · rw [← hcT]
    ext q
    simp
  · convert hC
    rw [hK]
    ext q
    simp only [mem_prod, mem_singleton_iff, mem_inter_iff, mem_union, mem_iUnion, mem_univ,
      true_and, exists_prop]
    refine ⟨fun h => ⟨.inl h, h.2⟩, fun ⟨h, h2⟩ => h.resolve_right ?_⟩
    rintro ⟨q', hq', -, he⟩
    exact (hZ q' hq').1.ne' (he.symm.trans h2)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The curves of a flat tangle at level zero form a compact set. -/
theorem IsFlatTangle.isCompact (hκ : Continuous κ) (h : IsFlatTangle G P H κ f s C T) :
    IsCompact C := by
  obtain ⟨Z, l, K, hZ, -, hTK, hK, -⟩ := h
  have h1 := (((isCompact_of_isRelFramingOf hTK).image hκ).inter_right
    (isClosed_singleton.preimage continuous_snd : IsClosed (Prod.snd ⁻¹' {(0 : ℝ)}))).image
      continuous_fst
  convert h1
  ext x
  rw [hK]
  refine ⟨fun hx => ⟨(x, 0), ⟨.inl ⟨hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨x, y⟩, ⟨h2 | h2, h3⟩, rfl⟩
  · exact h2.1
  · obtain ⟨q, hq, -, he⟩ := mem_iUnion₂.1 h2
    exact absurd (he.symm.trans h3) (hZ q hq).1.ne'

/-- **Flat tangles are known by their centre lines.**  Two flat tangles of a planar handlebody whose
centre lines at level zero join the same ends of strands in every cell of the graph, with circles
round the same holes, are isotopic. -/
theorem IsFlatPresentation.isMoved_of_isPaired [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) {U : Set ℂ} (e : F ≃ₜ U)
    (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2))
    (hf : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true)
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hP : C ⊆ G.pointSurface) (hP' : C' ⊆ G.pointSurface) (hC : IsPaired G colour C C')
    (h : IsFlatTangle G P H κ f s C T) (h' : IsFlatTangle G P H κ f s C' T') :
    IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T' := by
  have hcable := hκ.isPointCable hpoint
  have hξ : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t))).2 = 0 := fun j t ht => by
    obtain ⟨φ, hφ⟩ := hcable
    obtain ⟨σ, -, hσ⟩ := hφ j
    exact congrArg Prod.snd (hσ t ht)
  obtain ⟨r, c, hc, hcN, hcT, hfr⟩ := h.exists_split hκ hξ
  obtain ⟨r', c', hc', hcN', hcT', hfr'⟩ := h'.exists_split hκ hξ
  -- the circles are moved first
  obtain ⟨ρ, hρ, hr, hρc, h0⟩ := hκ.range_eq
  have hm : ∃ T'', κ '' T'' = κ '' T ∩ univ ×ˢ {0} ∪ κ '' T' \ univ ×ˢ {0} ∧
      IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T'' := by
    obtain ⟨Z, l, K, hZ, hl, hTK, hK, hTl⟩ := h
    obtain ⟨Z', l', K', hZ', hl', hTK', hK', hTl'⟩ := h'
    refine hκ.exists_isMoved hρ hr h0 ?_
    have h1 := hκ.isMoved_circles hρ hr hρc h0 hf hZ hl hTK hK hTl hZ' hl' hTK' hK' hTl'
      (T₀ := κ '' T ∩ univ ×ˢ {0}) inter_subset_right
    rwa [inter_union_sdiff] at h1
  obtain ⟨T'', hT'', hm⟩ := hm
  refine hm.trans ?_
  -- the part at level zero
  obtain ⟨n, m, b, a, hp, hL, rfl⟩ := exists_flatParam inter_subset_right hfr
  obtain ⟨n', m', b', a', hp', hL', rfl⟩ := exists_flatParam inter_subset_right hfr'
  have hA : IsClosed (bandSet c') := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hc'.isCompact_band i).isClosed
  have hA0 : ∀ q ∈ bandSet c', q.2 ≠ 0 := fun q hq h => (hcT'.superset hq).2 ⟨mem_univ _, h⟩
  have hd : ∀ {B : Set (F × ℝ)}, B ⊆ univ ×ˢ {0} → Disjoint B (bandSet c') := fun hB =>
    disjoint_left.2 fun q hq hq' => hA0 q hq' (hB hq).2
  have key := eqvGen_union_bandSet hc' hcN' (eqvGen_of_isPaired o e (hκ.isLevelRegion hA hA0) hcable
    (isRelLinkParam_diff hp hA (hd (hL ▸ inter_subset_right)))
    (isRelLinkParam_diff hp' hA (hd (hL' ▸ inter_subset_right))) hP hP' hC)
  rw [← hL, ← hL', ← hcT', inter_union_sdiff, ← hT''] at key
  have hiso : Relation.EqvGen (Directed.RelBandIsotopic (𝓡∂ (2 + 1)) univ fun j t =>
      H.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) T'' T' := by
    have h1 := Quot.eqvGen_exact (congrArg (Quot.map (κ ⁻¹' ·) fun L L' =>
      relBandIsotopic_preimage hκ.contMDiff hκ.injective hκ.bijective_mfderiv)
      (Quot.eqvGen_sound key))
    simpa only [preimage_image_eq _ hκ.injective] using h1
  have hTt := hm.isTangle hT
  obtain ⟨ε, hε, hP⟩ := hTt.2
  obtain ⟨ε', hε', hP'⟩ := hT'.2
  exact isMoved_of_isProductBelow (by simp) _
    H.toBordismB.isLocalDiffeomorph_outCollar H.toBordismB.isCollarMap_outCollar
    P.contMDiffOn_cable P.mfderivWithin_cable_ne_zero
    (fun i i' t ht t' ht' h => BandedPoints.cable_eq_cable ht ht' h) hTt.isRelLink
    hT'.isRelLink (lt_min hε hε') (fun q hq => hP q (hq.trans_le (min_le_left _ _)))
    (fun q hq => hP' q (hq.trans_le (min_le_right _ _))) hiso

variable {p : ℕ} {A : ℂˣ} [IsEmpty E.surface.carrier] {g : ℕ} {loop : Fin g → Fin nE}

/-- **Flat vectors are unique.**  The vector of a flat tangle of a planar handlebody is known by the
diagrams on the edges and the circles. -/
theorem IsFlatVector.unique (hu : HasUniqueValues p A) (hκ : IsFlatPresentation G o point P H κ)
    {U : Set ℂ} (e : F ≃ₜ U) (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (hpoint : ∀ h ∈ G.pointEnds, colour h.1 = point (G.ends h.1 h.2))
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {n : Fin g → ℕ}
    {s : Finset (Σ i, Fin (n i))} {w w' : PointStateSpace p A P}
    (h : IsFlatVector G loop H κ colour D s w) (h' : IsFlatVector G loop H κ colour D s w') :
    w = w' := by
  obtain ⟨C, Z, l, T, K, hT, hC, hZ, hl, hK⟩ := h
  obtain ⟨C', Z', l', T', K', hT', hC', hZ', hl', hK'⟩ := h'
  have h1 : IsFlatTangle G P H κ (fun q => loop q.1) s C T :=
    ⟨Z, l, K, hZ, hl, hK.1.directed, hK.2.1, hK.2.2.1⟩
  have h2 : IsFlatTangle G P H κ (fun q => loop q.1) s C' T' :=
    ⟨Z', l', K', hZ', hl', hK'.1.directed, hK'.2.1, hK'.2.2.1⟩
  rw [← hK.2.2.2, ← hK'.2.2.2]
  exact mk_eq_mk_of_isMoved hu hT hT' (hκ.isMoved_of_isPaired e hpoint (fun q _ => hloop q.1) hT hT'
    hC.1 hC'.1 (isPaired_of_isTangleState hC hC' (h1.isCompact hκ.contMDiff.continuous)
      (h2.isCompact hκ.contMDiff.continuous)) h1 h2)

/-- **Graph-like vectors are unique.** -/
theorem IsFlatGraphVector.unique (hu : HasUniqueValues p A) (hG : IsGraphLikeTree G loop)
    (hκ : IsFlatPresentation G o point P H κ) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p point) {v v' : PointStateSpace p A P}
    (h : IsFlatGraphVector G loop H κ σ v) (h' : IsFlatGraphVector G loop H κ σ v') : v = v' := by
  obtain ⟨e⟩ : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) := by
    rcases hG with h | ⟨rfl, h, -⟩
    exacts [h.1, h]
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  obtain rfl : w = w' := funext fun D => funext fun s => (hw D s).unique hu hκ e
    (fun i => (hG.loops.2 i true).symm) (fun _ hh => halfStickColouring_eq_point hG hσ hh) (hw' D s)
  rfl

end FurtherTheorems.GraphLikeBasis

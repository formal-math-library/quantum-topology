/-
Data of a push and a section on a triple, on the torus and on the stabilised triple.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.HandleData
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.CurveValue
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.NewPiece
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Parts
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# Data on the sum

The index of a class is read with a small push along a field to the left of all circles and a
quartic section.  A triple, the torus with one circle for each family and the stabilised triple
have such data that agree through the two pieces of the sewn surface along the circles.  The
section has no zeros on the torus, and those of the sum are the old ones and eight at the neck.

## Main definitions

* `FurtherProofs.NeckTriangles.IsDiagramData`: data for the families of a triple.
* `FurtherProofs.NeckTriangles.IsSumData`: data on the three surfaces.

## Main results

* `FurtherProofs.NeckTriangles.exists_isSumData`: the data.
-/

open Set Filter Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Stab FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.NeckTriangles

/-! ### Data of one triple -/

/-- A basepoint and the points where two of the families meet. -/
def crossingPoints (D : MultiDiagram 3) (m : Fin D.k) : Set D.Surface :=
  insert (D.w m) (⋃ i, ⋃ j, ⋃ _ : i ≠ j, circleSet (D.curve i) ∩ circleSet (D.curve j))

/-- The points of a generator are marked. -/
theorem mem_crossingPoints {D : MultiDiagram 3} (m : Fin D.k) {i j : Fin 3} (hij : i ≠ j)
    {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j)) :
    ∀ p ∈ SymmetricProductSpace.points x, p ∈ crossingPoints D m := by
  have h : ∀ i, x ∈ torus (range ∘ D.curve i) →
      ∀ p ∈ SymmetricProductSpace.points x, p ∈ circleSet (D.curve i) := by
    rintro i ⟨q, hq, rfl⟩ p hp
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨k, hq k⟩
  exact fun p hp => Or.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨j, hij, h i hx.1 p hp, h j hx.2 p hp⟩⟩)

/-- Data with a push to the left of the three families, for which the time is small and the section
has no zeros on the circles. -/
structure IsDiagramData (D : MultiDiagram 3) (m : Fin D.k) (I : IndexData D.Surface) : Prop where
  /-- The push and the section. -/
  index : IsIndexData I (crossingPoints D m) (D.w m)
  /-- The three families. -/
  system : ∀ i, IsSystemData I (crossingPoints D m) (D.w m) (D.curve i)

/-- A push and a section are such data at small times. -/
theorem eventually_isDiagramData {D : MultiDiagram 3} (m : Fin D.k) {Φ : ℝ → D.Surface → D.Surface}
    {V σ : D.Surface → ℂ} {Z : Finset D.Surface} {sgn : D.Surface → ℤ} (hΦ : IsPush Φ V)
    (hP : ∀ i, PointsTo (D.curve i) (fun _ => 1) V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface,
      ContinuousOn (quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (h0 : ∀ i k t, σ (D.curve i k t) ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), IsDiagramData D m ⟨Φ, s, V, σ, Z, sgn⟩ := by
  have := D.isOfType.compactSpace
  have hf := D.isCurveFamily_curve
  have hW : (crossingPoints D m).Finite := (finite_iUnion fun i => finite_iUnion fun j =>
    finite_iUnion fun h => finite_curves_inter (hf i) (hf j) (D.transverse i j h)).insert _
  have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i,
      PushApart Φ (⋃ k, range (D.curve i k)) (⋃ k, range (D.curve i k)) s ∧
      ∀ p ∈ crossingPoints D m, PushApart Φ {p} (⋃ k, range (D.curve i k)) s :=
    eventually_all.2 fun i => (eventually_pushApart_self hΦ (hf i) (hP i)).and
      ((eventually_all_finite hW).2 fun p _ => eventually_pushApart_point hΦ (hf i) (hP i) p)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h₁, self_mem_nhdsWithin] with s hs hs0
  exact ⟨⟨hΦ, isContinuousField_of_isPush hΦ, hs0, hσ, hzero, hsgn, mem_insert _ _⟩,
    fun i => ⟨hf i, hP i, h0 i, D.w_notMem m i, (hs i).1,
      fun t t' ht ht' htt h0 p hp => (hs i).2 p hp t t' ht ht' htt h0 p rfl⟩⟩

/-! ### The torus -/

/-- A constant section of the torus has continuous components. -/
theorem continuousOn_quarticComponent_torus (τ : ℂ) {χ : OpenPartialHomeomorph AngleTorus ℂ}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus) :
    ContinuousOn (quarticComponent (fun _ => τ) χ) χ.source := by
  intro y hy
  have hm := ((chartAt ℂ y).open_source.inter χ.open_source).mem_nhds ⟨mem_chart_source ℂ y, hy⟩
  have hev : quarticComponent (fun _ => τ) χ =ᶠ[𝓝 y] fun z =>
      deriv (χ ∘ (chartAt ℂ y).symm) (chartAt ℂ y z) ^ 4 * τ := by
    filter_upwards [hm] with z hz
    rw [quarticComponent_change (IsManifold.chart_mem_maximalAtlas y) hχ _ hz.1 hz.2,
      chartSlope_self, quarticComponent_torus_const _ hz.1]
  refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
  exact (((ChartChange.continuousOn_deriv (IsManifold.chart_mem_maximalAtlas y) hχ
    ).continuousAt hm).pow 4).mul continuousAt_const

/-! ### Data of a stabilised triple -/

/-- Data on a triple, on the torus and on the stabilised triple that agree along the circles, with
the old circles apart from the new ones. -/
structure IsSumData {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) (m : Fin D.k)
    (I : IndexData D.Surface) (J : IndexData AngleTorus) (I' : IndexData (ModelSurface c)) :
    Prop where
  /-- The old data. -/
  old : IsDiagramData D m I
  /-- The data of the torus. -/
  torus : IsDiagramData (torusMultiDiagram (by norm_num) hδ) 0 J
  /-- The data of the sum. -/
  sum : IsDiagramData (modelMultiDiagram D c hc hdis hδ) m I'
  /-- They agree along the old circles. -/
  embedOld : IsEmbeddedData (oldMap c) I I' (circleUnion D)
  /-- They agree along the circles of the torus. -/
  embedNew : IsEmbeddedData (newMap c) J I' (⋃ i, range (δ i))
  /-- The old and the new circles are apart. -/
  apart : PushApart I'.push (oldMap c '' circleUnion D) (newMap c '' ⋃ i, range (δ i)) I'.time
  /-- The section of the torus has no zeros. -/
  zeros_torus : J.zeros = ∅
  /-- The sums over the zeros. -/
  sum_zeros : ∀ (f : D.Surface → ℤ) (g : ModelSurface c → ℤ),
    (∀ x ∈ (c.coord 0).source, f x = f (c.point 0)) →
    (∀ x ∈ (oldMap c).source, x ∉ circleUnion D → g (oldMap c x) = f x) →
    ∑ q ∈ I'.zeros, I'.sign q * g q = ∑ q ∈ I.zeros, I.sign q * f q - 8 * f (c.point 0)
  /-- The signed number of the old zeros. -/
  sum_sign : ∑ q ∈ I.zeros, I.sign q = 4 * (2 - 2 * (D.d : ℤ))

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- **Data on the three surfaces exist.** -/
theorem exists_isSumData (hk : D.k = 1) (m : Fin D.k) :
    ∃ I J I', IsSumData hc hdis hδ m I J I' := by
  classical
  set M := modelMultiDiagram D c hc hdis hδ with hM
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace (ModelSurface c) := M.isOfType.compactSpace
  set U := circleUnion D with hU
  set N : Set AngleTorus := ⋃ i, range (δ i) with hN
  have hns := (curve_notMem_coord_source hdis).1
  have hinU : ∀ i k t, D.curve i k t ∈ U := fun i k t => mem_iUnion₂.2 ⟨i, k, t, rfl⟩
  have hcases : ∀ p ∈ U, ∃ i k t, D.curve i k t = p := fun p hp => by
    obtain ⟨i, k, t, ht⟩ := mem_iUnion₂.1 hp
    exact ⟨i, k, t, ht⟩
  have hUn : ∀ p ∈ U, p ∉ (c.coord 0).source := fun p hp => by
    obtain ⟨i, k, t, rfl⟩ := hcases p hp
    exact hns i k t
  have hUs : U ⊆ (oldMap c).source := fun p hp => by
    rw [oldMap_source]
    exact notMem_small_disc c (hUn p hp)
  have hNn : ∀ y ∈ N, y ∉ (torusCoordinates.coord 0).source := fun y hy => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact hδ.notMem i t
  have hNs : N ⊆ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (hNn y hy)
  have hUc : IsCompact U := isCompact_iUnion fun i => isCompact_iUnion fun k =>
    isCompact_range ((D.isCurveFamily_curve i).continuous k)
  have hNc : IsCompact N := isCompact_iUnion fun i => isCompact_range
    ((torusMultiDiagram (by norm_num : 2 ≤ 3) hδ).isCurveFamily_curve i |>.continuous 0)
  have hUc' := hUc.image_of_continuousOn ((oldMap c).continuousOn.mono hUs)
  have hNc' := hNc.image_of_continuousOn ((newMap c).continuousOn.mono hNs)
  have hUN : Disjoint (oldMap c '' U) (newMap c '' N) :=
    disjoint_left.2 (forall_mem_image.2 fun p hp => oldMap_notMem_newMap_image c (hUs hp)
      (disjoint_right.2 hNn) hc)
  -- the field and the push of the sum
  obtain ⟨V', hV', hP0, hP1, hP2⟩ := exists_transverse_triple (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) (M.transverse 0 1 (by decide))
    (M.transverse 1 2 (by decide)) (M.transverse 0 2 (by decide))
    (fun i j k r s t e e' => (M.no_triple_point 0 1 2 (by decide) (by decide) (by decide)
      i j k).le ⟨⟨⟨r, e⟩, s, rfl⟩, t, e'.symm⟩) (sa := fun _ => 1) (sb := fun _ => 1)
    (sc := fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero) fun _ => one_ne_zero
  have hP' : ∀ i, PointsTo (M.curve i) (fun _ => 1) V' := fun i => by
    fin_cases i
    exacts [hP0, hP1, hP2]
  obtain ⟨Φ', hΦ'⟩ := exists_push hV'
  -- they are read on the old surface and on the torus
  obtain ⟨Φ, V, hΦ, hVU, ε, hε, hag⟩ := exists_push_of_embedding (contMDiffOn_oldMap_real c).2 hΦ'
    hUc hUs fun p hp => mfderiv_oldMap_symm c (hUs hp)
  obtain ⟨Ψ, X, hΨ, hXN, ε', hε', hag'⟩ := exists_push_of_embedding (contMDiffOn_newMap_real c).2
    hΦ' hNc hNs fun p hp => (mfderiv_newMap c hc (hNn p hp)).2
  have hP : ∀ i, PointsTo (D.curve i) (fun _ => 1) V := fun i k t => by
    have h := hP' i (Fin.castSucc k) t
    rw [(curve_modelMultiDiagram hc hdis hδ i).1] at h
    rw [hVU _ (hinU i k t), ← velocity_oldMap_comp c (fun t => hUs (hinU i k t)) t]
    exact h
  have hQ : ∀ i, PointsTo (fun _ : Fin 1 => δ i) (fun _ => 1) X := fun i k t => by
    have h := hP' i (Fin.last D.d) t
    rw [(curve_modelMultiDiagram hc hdis hδ i).2] at h
    rw [hXN _ (mem_iUnion.2 ⟨i, t, rfl⟩), ← velocity_newMap_comp c hc (hδ.notMem i) t]
    exact h
  -- the sections
  have hd : Dense Uᶜ := by
    have h : ∀ i, Dense (⋃ k, range (D.curve i k))ᶜ ∧ IsOpen (⋃ k, range (D.curve i k))ᶜ := fun i =>
      ⟨dense_compl_iUnion_range (D.isCurveFamily_curve i),
        isOpen_offFamily (D.isCurveFamily_curve i)⟩
    rw [hU, circleUnion, compl_iUnion]
    exact dense_iInter_of_isOpen (fun i => (h i).2) fun i => (h i).1
  obtain ⟨σ, Z, sgn, hσ, hzero, hsgn, hZU, hsum⟩ := exists_quarticSection_off hd
  obtain ⟨σ', Z', sgn', hσ', hzero', hsgn', hσo, hσn, hsum'⟩ := exists_handleSection hc
    (disjoint_right.2 hUn) hσ hzero hsgn fun p hp h0 => hZU p ((hzero p).1 h0) hp
  have hσ0 : ∀ p ∈ U, σ p ≠ 0 := fun p hp h0 => hZU _ ((hzero _).1 h0) hp
  have hσ0' : ∀ i k t, σ' (M.curve i k t) ≠ 0 := fun i k t => by
    induction k using Fin.lastCases with
    | last =>
      rw [(curve_modelMultiDiagram hc hdis hδ i).2, Function.comp_apply, hσn _ (hδ.notMem i t)]
      norm_num
    | cast k =>
      rw [(curve_modelMultiDiagram hc hdis hδ i).1, Function.comp_apply, hσo _ (hns i k t)]
      exact hσ0 _ (hinU i k t)
  -- the time
  have h₁ := eventually_isDiagramData m hΦ hP hσ hzero hsgn fun i k t => hσ0 _ (hinU i k t)
  have h₂ := eventually_isDiagramData (D := torusMultiDiagram (by norm_num) hδ) 0
    (σ := fun _ => (1 / 256 : ℂ)) (Z := ∅) (sgn := fun _ => 1) hΨ hQ
    (fun χ hχ => continuousOn_quarticComponent_torus _ hχ) (fun p => by simp)
    (fun q hq => by simp at hq) fun i k t => by norm_num
  have h₃ := eventually_isDiagramData (D := M) m hΦ' hP' hσ' hzero' hsgn' hσ0'
  have h₄ := eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℝ)ᶜ)
    ((eventually_pushApart_of_disjoint hΦ' hUc' hNc' hUN).and
      ((continuous_abs.tendsto' 0 0 abs_zero).eventually_lt_const (lt_min hε hε')))
  obtain ⟨s, e₁, e₂, e₃, e₄, hs⟩ := (h₁.and (h₂.and (h₃.and h₄))).exists
  refine ⟨⟨Φ, s, V, σ, Z, sgn⟩, ⟨Ψ, s, X, fun _ => 1 / 256, ∅, fun _ => 1⟩,
    ⟨Φ', s, V', σ', Z', sgn'⟩, e₁, e₂, e₃,
    isEmbeddedData (contMDiffOn_oldMap_real c).1 (isOrientationPreservingOn_oldMap c) hUs
      (fun p hp => mfderiv_oldMap c (hUs hp)) rfl
      (fun u hu => hag u (hu.trans_lt (hs.trans_le (min_le_left _ _)))) hVU
      fun p hp => hσo p (hUn p hp),
    isEmbeddedData (contMDiffOn_newMap_real c).1 (isOrientationPreservingOn_newMap c) hNs
      (fun p hp => (mfderiv_newMap c hc (hNn p hp)).1) rfl
      (fun u hu => hag' u (hu.trans_lt (hs.trans_le (min_le_right _ _)))) hXN
      fun p hp => hσn p (hNn p hp),
    e₄, rfl, fun f g hf hg => hsum' f g hf hg, ?_⟩
  have hd' : D.d = D.genus := by have := D.d_add_one; omega
  rw [hsum, D.isOfType.eulerCharacteristic_eq_of_punctured, hd']
  simp

end FurtherProofs.NeckTriangles

end

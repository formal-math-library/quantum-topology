/-
Charts of the frame bundle along a flat subset of a manifold.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.Frames
import Canon.Lemmas.FurtherNotions.SpinSurface.FlatCharacter

/-!
# The frames over a flat subset of codimension two

A subset `F` of an oriented manifold `M` which in topological charts is the locus `z = 0` of
`ℂ × E` has a preimage in the oriented frame bundle with the same property: near a frame, the
other frames are given by their base points and by the coordinates of their vectors.  The meridian
of such a chart of the frame bundle lies over the meridian of a chart of `M`, and its frames are
constant in a smooth chart.

## Main results

* `FurtherNotions.PlaneChart.exists_subset`: charts can be made small.
* `FurtherNotions.SpinSurface.isConnected_of_compl_subset`: the complement of a flat set is connected.
* `FurtherNotions.SpinSurface.exists_frameChart`: the charts of the frame bundle.
-/

open Set Topology Metric Module Manifold SimplyConnectedFour
open scoped Manifold

noncomputable section

namespace FurtherNotions.PlaneChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] {C : Set Y}

omit [NormedSpace ℝ E] in
/-- An open embedding of `ℂ × E` for which the preimage of `C` is the locus `z = 0` is the inverse
of a chart. -/
def ofEmbedding (f : ℂ × E → Y) (hf : IsOpenEmbedding f) (hC : ∀ q, f q ∈ C ↔ q.1 = 0) :
    PlaneChart E Y C where
  source := range f
  isOpen_source := hf.isOpen_range
  toHomeomorph := hf.toIsEmbedding.toHomeomorph.symm
  mem_iff x := by
    obtain ⟨q, hq⟩ := hf.toIsEmbedding.toHomeomorph.surjective x
    rw [← hq, Homeomorph.symm_apply_apply]
    exact hC q

omit [NormedSpace ℝ E] in
/-- The inverse of a chart is an open embedding. -/
theorem isOpenEmbedding_symm (c : PlaneChart E Y C) :
    IsOpenEmbedding fun q => ((c.toHomeomorph.symm q : c.source) : Y) :=
  c.isOpen_source.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.symm.isOpenEmbedding

omit [NormedSpace ℝ E] in
/-- The inverse of a chart takes values in `C` exactly on the locus `z = 0`. -/
theorem symm_mem_iff (c : PlaneChart E Y C) (q : ℂ × E) :
    ((c.toHomeomorph.symm q : c.source) : Y) ∈ C ↔ q.1 = 0 := by
  rw [c.mem_iff, Homeomorph.apply_symm_apply]

/-- Charts can be made small: a point of `C` in the domain of a chart and in an open set `O` is in
the domain of a chart which is contained in `O`. -/
theorem exists_subset (c : PlaneChart E Y C) {O : Set Y} (hO : IsOpen O) {y : Y} (hyC : y ∈ C)
    (hyc : y ∈ c.source) (hyO : y ∈ O) : ∃ c₁ : PlaneChart E Y C, y ∈ c₁.source ∧
      c₁.source ⊆ O := by
  set e := (c.toHomeomorph ⟨y, hyc⟩).2
  have he : c.toHomeomorph.symm ((0 : ℂ), e) = ⟨y, hyc⟩ := by
    rw [show ((0 : ℂ), e) = c.toHomeomorph ⟨y, hyc⟩ from
      Prod.ext ((c.mem_iff ⟨y, hyc⟩).1 hyC).symm rfl, Homeomorph.symm_apply_apply]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (hO.preimage (isOpenEmbedding_symm c).continuous) ((0 : ℂ), e) (by
      show ((c.toHomeomorph.symm ((0 : ℂ), e) : c.source) : Y) ∈ O
      rw [he]
      exact hyO)
  let P : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 r
  let Q : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall e r
  have hPQ : IsOpenEmbedding (P.prod Q) :=
    (P.prod Q).isOpenEmbedding (by simp [P, Q])
  refine ⟨ofEmbedding _ ((isOpenEmbedding_symm c).comp hPQ) fun q => ?_, ⟨0, ?_⟩, ?_⟩
  · show ((c.toHomeomorph.symm (P q.1, Q q.2) : c.source) : Y) ∈ C ↔ _
    rw [symm_mem_iff c]
    have h0 : P 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
    refine ⟨fun h => P.injOn (by simp [P]) (by simp [P]) (h.trans h0.symm), fun h => ?_⟩
    show P q.1 = 0
    rw [h, h0]
  · show ((c.toHomeomorph.symm (P 0, Q 0) : c.source) : Y) = y
    rw [show P 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero 0 r,
      show Q 0 = e from OpenPartialHomeomorph.univBall_apply_zero e r, he]
  · rintro _ ⟨q, rfl⟩
    refine hball (show (P q.1, Q q.2) ∈ ball ((0 : ℂ), e) r from ?_)
    rw [← ball_prod_same]
    refine ⟨?_, ?_⟩
    · rw [← OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) hr]
      exact P.map_source (by simp [P])
    · rw [← OpenPartialHomeomorph.univBall_target (E := E) e hr]
      exact Q.map_source (by simp [Q])

/-- A chart of an open set `V` along the points of `C` in it is a chart of the space. -/
def ofOpen {V : Set Y} (hV : IsOpen V) (c : PlaneChart E V (Subtype.val ⁻¹' C)) :
    PlaneChart E Y C :=
  ofEmbedding _ (hV.isOpenEmbedding_subtypeVal.comp (isOpenEmbedding_symm c)) (symm_mem_iff c)

/-- The points of `C` in the domain of a chart are connected. -/
theorem isPreconnected_inter_source (c : PlaneChart E Y C) : IsPreconnected (C ∩ c.source) := by
  have h : C ∩ c.source =
      range fun e : E => ((c.toHomeomorph.symm ((0 : ℂ), e) : c.source) : Y) := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · refine ⟨(c.toHomeomorph ⟨y, hy.2⟩).2, ?_⟩
      show ((c.toHomeomorph.symm _ : c.source) : Y) = y
      rw [show ((0 : ℂ), (c.toHomeomorph ⟨y, hy.2⟩).2) = c.toHomeomorph ⟨y, hy.2⟩ from
        Prod.ext ((c.mem_iff ⟨y, hy.2⟩).1 hy.1).symm rfl, Homeomorph.symm_apply_apply]
    · rintro _ ⟨e, rfl⟩
      exact ⟨(symm_mem_iff c _).2 rfl, (c.toHomeomorph.symm _).2⟩
  rw [h]
  exact isPreconnected_range ((isOpenEmbedding_symm c).continuous.comp (by fun_prop))

omit [NormedSpace ℝ E] in
/-- The points of `C` in the domain of a chart are limits of points off `C`. -/
theorem inter_source_subset_closure (c : PlaneChart E Y C) : C ∩ c.source ⊆ closure Cᶜ := by
  intro y hy
  set q := c.toHomeomorph ⟨y, hy.2⟩
  have h := map_mem_closure
    (f := fun a : ℂ => ((c.toHomeomorph.symm (a, q.2) : c.source) : Y))
    ((isOpenEmbedding_symm c).continuous.comp (by fun_prop))
    (dense_compl_singleton (0 : ℂ) q.1) (t := Cᶜ) fun a ha => symm_notMem c ha
  simpa [q] using h

end FurtherNotions.PlaneChart

namespace FurtherNotions.SpinSurface

open PlaneChart

section Component

variable {M : Type*} [TopologicalSpace M] {F : Set M} {B : Type*} [NormedAddCommGroup B]
  [NormedSpace ℝ B]

/-- A component of a flat closed set together with the complement of the set is open. -/
theorem isOpen_compl_union_component (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B M F, x ∈ c.source) (x : M) :
    IsOpen (Fᶜ ∪ connectedComponentIn F x) := by
  rw [isOpen_iff_mem_nhds]
  rintro y (hy | hy)
  · exact Filter.mem_of_superset (hF.isOpen_compl.mem_nhds hy) subset_union_left
  · have hyF := connectedComponentIn_subset F x hy
    obtain ⟨c, hc⟩ := hflat y hyF
    refine Filter.mem_of_superset (c.isOpen_source.mem_nhds hc) fun z hz => ?_
    by_cases hzF : z ∈ F
    · refine Or.inr (connectedComponentIn_eq hy ▸ ?_)
      exact (isPreconnected_inter_source c).subset_connectedComponentIn ⟨hyF, hc⟩
        inter_subset_left ⟨hzF, hz⟩
    · exact Or.inl hzF

/-- A flat set meets every open set in a flat set. -/
theorem exists_chart_opens (hflat : ∀ x ∈ F, ∃ c : PlaneChart B M F, x ∈ c.source)
    (V : TopologicalSpace.Opens M) {x : V} (hx : (x : M) ∈ F) :
    ∃ c : PlaneChart B V (Subtype.val ⁻¹' F), x ∈ c.source := by
  obtain ⟨c, hc⟩ := hflat x hx
  obtain ⟨c', hc', hV⟩ := exists_subset c V.isOpen hx hc x.2
  exact ⟨restrict c' V hV, hc'⟩

/-- The complement of a flat closed set is connected if the space is, and so is the union with any
part of the set. -/
theorem isConnected_of_compl_subset [ConnectedSpace M] (hF : IsClosed F)
    (hflat : ∀ x ∈ F, ∃ c : PlaneChart B M F, x ∈ c.source) {V : Set M} (hV : Fᶜ ⊆ V) :
    IsConnected V := by
  choose c hc using fun x : F => hflat x.1 x.2
  have hcl : ∀ x, x ∈ closure Fᶜ := fun x => by
    by_cases hx : x ∈ F
    · exact inter_source_subset_closure (c ⟨x, hx⟩) ⟨hx, hc ⟨x, hx⟩⟩
    · exact subset_closure hx
  have h1 : IsPreconnected Fᶜ :=
    PlaneChart.isPreconnected_compl hF c fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact IsConnected.subset_closure ⟨closure_nonempty_iff.1 ⟨x, hcl x⟩, h1⟩ hV fun x _ => hcl x

end Component

open SpinReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : Set M}

/-- **Charts of the frame bundle.**  A frame over a point of the flat set `F` is in the domain of a
chart of the frame bundle along the frames over `F`, whose meridian lies over the meridian of a
chart of `M` at the point. -/
theorem exists_frameChart (c : PlaneChart B M F) (p : OrientedFrameBundle o) (hp : p.1.1 ∈ F)
    (hpc : p.1.1 ∈ c.source) {O : Set M} (hO : IsOpen O) (hpO : p.1.1 ∈ O) :
    ∃ (c₁ : PlaneChart B M F) (c₂ : PlaneChart (B × (Fin (finrank ℝ E) → E))
        (OrientedFrameBundle o) (OrientedFrameBundle.proj ⁻¹' F)),
      p.1.1 ∈ c₁.source ∧ c₁.source ⊆ O ∧ p ∈ c₂.source ∧
        ∀ z, OrientedFrameBundle.proj (circle c₂ z : OrientedFrameBundle o) = circle c₁ z := by
  obtain ⟨φ', hpφ, hφ⟩ := exists_openPartialHomeomorph p
  let φ : OpenPartialHomeomorph (OrientedFrameBundle o) (H × (Fin (finrank ℝ E) → E)) := φ'
  set c₀ := chartAt H p.1.1
  have hp1 : (φ p).1 = c₀ p.1.1 := (hφ p hpφ).2
  obtain ⟨A, D, hA, hD, hpA, hpD, hAD⟩ := isOpen_prod_iff.1 φ.open_target (φ p).1 (φ p).2
    (φ.map_source hpφ)
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD _ hpD
  obtain ⟨c₁, hpc₁, hc₁⟩ := exists_subset c (hO.inter (c₀.isOpen_inter_preimage hA)) hp hpc
    ⟨hpO, mem_chart_source H _, show c₀ p.1.1 ∈ A from hp1 ▸ hpA⟩
  let R : OpenPartialHomeomorph (Fin (finrank ℝ E) → E) (Fin (finrank ℝ E) → E) :=
    OpenPartialHomeomorph.univBall (φ p).2 r
  have hR : ∀ w, R w ∈ D := fun w => hrD (by
    rw [← OpenPartialHomeomorph.univBall_target (E := Fin (finrank ℝ E) → E) (φ p).2 hr]
    exact R.map_source (by simp [R]))
  -- the point of `M` and the vectors
  let g : ℂ × B × (Fin (finrank ℝ E) → E) → M × (Fin (finrank ℝ E) → E) := fun q =>
    ((c₁.toHomeomorph.symm (q.1, q.2.1) : c₁.source), R q.2.2)
  have hg : IsOpenEmbedding g :=
    ((isOpenEmbedding_symm c₁).prodMap (R.isOpenEmbedding (by simp [R]))).comp
      (Homeomorph.prodAssoc ℂ B (Fin (finrank ℝ E) → E)).symm.isOpenEmbedding
  have hgA : ∀ q, (g q).1 ∈ c₀.source ∧ (c₀ (g q).1, (g q).2) ∈ φ.target := fun q =>
    ⟨(hc₁ (c₁.toHomeomorph.symm (q.1, q.2.1)).2).2.1,
      hAD ⟨(hc₁ (c₁.toHomeomorph.symm (q.1, q.2.1)).2).2.2, hR _⟩⟩
  let f : ℂ × B × (Fin (finrank ℝ E) → E) → OrientedFrameBundle o := fun q =>
    φ.symm (c₀ (g q).1, (g q).2)
  let Θ : OpenPartialHomeomorph (ℂ × B × (Fin (finrank ℝ E) → E)) (OrientedFrameBundle o) :=
    (hg.toOpenPartialHomeomorph g).trans
      ((c₀.prod (OpenPartialHomeomorph.refl (Fin (finrank ℝ E) → E))).trans φ.symm)
  have hf : IsOpenEmbedding f := by
    refine Θ.isOpenEmbedding (eq_univ_of_forall fun q => ?_)
    simp [Θ, (hgA q).1, (hgA q).2]
  have hfg : ∀ q, (f q).1.1 = (g q).1 := fun q => by
    have h1 := hφ _ (φ.map_target (hgA q).2)
    refine c₀.injOn h1.1 (hgA q).1 (h1.2.symm.trans ?_)
    exact congrArg Prod.fst (φ.right_inv (hgA q).2)
  refine ⟨c₁, ofEmbedding f hf fun q => ?_, hpc₁, hc₁.trans inter_subset_left, ?_, fun z => ?_⟩
  · show (f q).1.1 ∈ F ↔ _
    rw [hfg]
    exact symm_mem_iff c₁ _
  · refine ⟨((c₁.toHomeomorph ⟨p.1.1, hpc₁⟩).1, (c₁.toHomeomorph ⟨p.1.1, hpc₁⟩).2, 0), ?_⟩
    show φ.symm (c₀ ((c₁.toHomeomorph.symm (c₁.toHomeomorph ⟨p.1.1, hpc₁⟩) : c₁.source) : M),
      R 0) = p
    rw [Homeomorph.symm_apply_apply, show R 0 = (φ p).2 from
      OpenPartialHomeomorph.univBall_apply_zero _ r, ← hp1]
    exact φ.left_inv hpφ
  · exact hfg ((z : ℂ), 0, 0)

end FurtherNotions.SpinSurface

/-
The sum of two manifolds over a space.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Sums of manifolds over a space

The disjoint union of two manifolds over a space, which have bundles.

## Main definition

* `FurtherProofs.Orbifold.Piece.sum`: the sum.

## Main result

* `FurtherProofs.Orbifold.Piece.IsOrbifold.sum`: if moves join the points of the summands which
  are over the same point, then the moves of the sum make the space an orbifold.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter Function Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ} {Z : Type*}

section

variable (C C' : Type) [TopologicalSpace C] [TopologicalSpace C'] [Nonempty C] [Nonempty C']

/-- The inclusion of the first manifold. -/
def left : OpenPartialHomeomorph C (C ⊕ C') where
  toFun := .inl
  invFun := Sum.elim id fun _ => Classical.arbitrary C
  source := univ
  target := range .inl
  map_source' _ _ := mem_range_self _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by
    rintro _ ⟨x, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  continuousOn_toFun := continuous_inl.continuousOn
  continuousOn_invFun := (continuous_id.sumElim continuous_const).continuousOn

/-- The inclusion of the second manifold. -/
def right : OpenPartialHomeomorph C' (C ⊕ C') where
  toFun := .inr
  invFun := Sum.elim (fun _ => Classical.arbitrary C') id
  source := univ
  target := range .inr
  map_source' _ _ := mem_range_self _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by
    rintro _ ⟨x, rfl⟩
    rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  continuousOn_toFun := continuous_inr.continuousOn
  continuousOn_invFun := (continuous_const.sumElim continuous_id).continuousOn

end

variable {C C' : Type} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C] [TopologicalSpace C'] [ChartedSpace H C'] [IsManifold I ∞ C']
  [Nonempty C] [Nonempty C']
  {T : InstantonKnot.MetricFrame I C n} {T' : InstantonKnot.MetricFrame I C' n}

omit [ChartedSpace H C] [ChartedSpace H C'] in
private theorem notMem_source (x : C) : x ∉ ((left C C').trans (right C C').symm).source :=
  fun hx => by
    obtain ⟨y, hy⟩ := hx.2
    exact Sum.inr_ne_inl hy

theorem isUnion_sum : T.IsUnion I T' (left C C') (right C C') where
  contMDiffOn_left := ContMDiff.inl.contMDiffOn
  contMDiffOn_left_symm := (contMDiff_id.sumElim contMDiff_const).contMDiffOn
  contMDiffOn_right := ContMDiff.inr.contMDiffOn
  contMDiffOn_right_symm := (contMDiff_const.sumElim contMDiff_id).contMDiffOn
  union_target := range_inl_union_range_inr
  isIdentification := ⟨fun x hx => (notMem_source x hx).elim, fun _ hx =>
    (notMem_source _ (((left C C').trans (right C C').symm).map_target hx)).elim,
    fun _ _ hx => (notMem_source _ hx).elim⟩

variable (P : Piece Z T) (P' : Piece Z T')

private theorem isIdentification : P.bundle.IsIdentification P'.bundle.toMetricBundle
    ((left C C').trans (right C C').symm) where
  toIsIdentification := isUnion_sum.isIdentification
  contMDiffAt_transition hx := (notMem_source _ hx).elim
  transition_form _ _ hx := (notMem_source _ hx).elim

/-- The sum of two pieces. -/
def sum : Piece Z (isUnion_sum (T := T) (T' := T')).union where
  bundle := P.bundle.union isUnion_sum P'.bundle (P.isIdentification P')
  proj := Sum.elim P.proj P'.proj
  regular := Sum.inl '' P.regular ∪ Sum.inr '' P'.regular
  isOpen_regular := (isOpenMap_inl _ P.isOpen_regular).union (isOpenMap_inr _ P'.isOpen_regular)

theorem isIdentification_left :
    P.bundle.IsIdentification (P.sum P').bundle.toMetricBundle (left C C') :=
  InstantonKnot.MetricBundle.isIdentification_union_left isUnion_sum (P.isIdentification P')

theorem isIdentification_right :
    P'.bundle.IsIdentification (P.sum P').bundle.toMetricBundle (right C C') :=
  InstantonKnot.MetricBundle.isIdentification_union_right isUnion_sum (P.isIdentification P')

theorem isMove_left : P.IsMove (P.sum P') (left C C') where
  isIdentificationOn := (P.isIdentification_left P').on _
  mem_regular_iff {y} _ := by simp [sum, left]
  proj_apply _ := rfl

theorem isMove_right : P'.IsMove (P.sum P') (right C C') where
  isIdentificationOn := (P.isIdentification_right P').on _
  mem_regular_iff {y} _ := by simp [sum, right]
  proj_apply _ := rfl

section Orbit

variable {C'' : Type} [TopologicalSpace C''] [ChartedSpace H C''] [IsManifold I ∞ C'']
  {T'' : InstantonKnot.MetricFrame I C'' n} {P} {P'' : Piece Z T''}

omit [Nonempty C] in
/-- Orbits in an open part. -/
private theorem exists_orbit [FiniteDimensional ℝ E] [TopologicalSpace Z] (h : P.IsOrbifold)
    {i : OpenPartialHomeomorph C C''} (hi : P.IsMove P'' i) (his : ∀ y, y ∈ i.source) (y : C) :
    ∃ W, IsOpen W ∧ i y ∈ W ∧ ∃ s : Finset (OpenPartialHomeomorph C'' C''),
      (∀ φ ∈ s, φ ∈ {φ | P''.IsMove P'' φ} ∧ W ⊆ φ.source ∧ MapsTo φ W W) ∧
      (∀ u ∈ W, SurjOn (fun φ : OpenPartialHomeomorph C'' C'' => φ u) s
        (W ∩ P''.proj ⁻¹' {P''.proj u})) ∧
      ∀ u ∈ W ∩ P''.regular, InjOn (fun φ : OpenPartialHomeomorph C'' C'' => φ u) s := by
  classical
  obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := h.exists_orbit y
  have h4 (φ : OpenPartialHomeomorph C C) (u : C) : (i.symm.trans (φ.trans i)) (i u) = i (φ u) := by
    show i (φ (i.symm (i u))) = i (φ u)
    rw [i.left_inv (his u)]
  refine ⟨i '' W, i.isOpen_image_of_subset_source hW fun _ _ => his _, mem_image_of_mem _ hy,
    s.image fun φ => i.symm.trans (φ.trans i), ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_image]
    refine fun φ hφ => ⟨hi.symm.trans (IsMove.trans (h1 φ hφ).1 hi), ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨i.map_source (his u), ?_, his _⟩
      show i.symm (i u) ∈ φ.source
      rw [i.left_inv (his u)]
      exact (h1 φ hφ).2.1 hu
    · rintro _ ⟨u, hu, rfl⟩
      rw [h4]
      exact mem_image_of_mem _ ((h1 φ hφ).2.2 hu)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨⟨v, hv, rfl⟩, hvu⟩
    obtain ⟨φ, hφ, h5⟩ := h2 u hu ⟨hv, ((hi.proj_apply (his v)).symm.trans hvu).trans
      (hi.proj_apply (his u))⟩
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hφ), (h4 φ u).trans (congrArg i h5)⟩
  · rintro _ ⟨⟨u, hu, rfl⟩, hr⟩
    rw [Finset.coe_image]
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨φ', hφ', rfl⟩ h5
    rw [h3 u ⟨hu, (hi.mem_regular_iff (his u)).1 hr⟩ hφ hφ' (i.injOn (his _) (his _)
      ((h4 φ u).symm.trans (h5.trans (h4 φ' u))))]

end Orbit

variable {P P'}

/-- **The sum of two orbifolds.** -/
theorem IsOrbifold.sum [FiniteDimensional ℝ E] [TopologicalSpace Z] (h : P.IsOrbifold)
    (h' : P'.IsOrbifold) (hj : ∀ y z, P'.proj z = P.proj y → P'.Joins P z y) :
    (P.sum P').IsOrbifold where
  continuous := h.continuous.sumElim h'.continuous
  isOpenMap := h.isOpenMap.sumElim h'.isOpenMap
  refl_mem := (P.sum P').isMove_refl
  trans_mem := Piece.IsMove.trans
  isMove h := ⟨h.isIdentificationOn.contMDiffOn, h.isIdentificationOn.contMDiffOn_symm,
    h.proj_apply⟩
  isOpen_regular := (P.sum P').isOpen_regular
  mem_regular_iff h := h.mem_regular_iff
  exists_move {y z} hyz := by
    have hl (y : C) : P.Joins (P.sum P') y (.inl y) := (P.isMove_left P').joins (mem_univ y)
    have hr (y : C') : P'.Joins (P.sum P') y (.inr y) := (P.isMove_right P').joins (mem_univ y)
    obtain y | y := y <;> obtain z | z := z
    · exact (hl y).symm.trans (Joins.trans (h.exists_move hyz) (hl z))
    · exact (hl y).symm.trans ((hj y z hyz.symm).symm.trans (hr z))
    · exact (hr y).symm.trans ((hj z y hyz).trans (hl z))
    · exact (hr y).symm.trans (Joins.trans (h'.exists_move hyz) (hr z))
  exists_orbit y := by
    obtain y | y := y
    · exact exists_orbit h (P.isMove_left P') mem_univ y
    · exact exists_orbit h' (P.isMove_right P') mem_univ y
  null_compl_regular c := by
    obtain c | c := c
    · have h1 : (extChartAt I (Sum.inl c : C ⊕ C')).target = (extChartAt I c).target := by
        simp [extChartAt, ChartedSpace.sum_chartAt_inl]
      rw [h1, extChartAt_inl_symm]
      simpa [Piece.sum] using h.null_compl_regular c
    · have h1 : (extChartAt I (Sum.inr c : C ⊕ C')).target = (extChartAt I c).target := by
        simp [extChartAt, ChartedSpace.sum_chartAt_inr]
      rw [h1, extChartAt_inr_symm]
      simpa [Piece.sum] using h'.null_compl_regular c

end FurtherProofs.Orbifold.Piece

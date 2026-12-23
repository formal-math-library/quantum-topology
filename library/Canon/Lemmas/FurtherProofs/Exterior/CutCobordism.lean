/-
A regular cut away from the outgoing end of a cobordism is a cobordism.
-/
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Ends
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularCut

/-!
# Cobordisms cut out along regular levels

A closed subset of a cobordism with empty incoming end that contains the outgoing end in its
interior and is elsewhere cut out by regular inequalities is a cobordism with the same outgoing
end.  Its incoming end is the rest of its boundary, oriented by the chart signs of the cobordism,
with a base point chosen in every component.

## Main definitions

* `HQFTExterior.RegularCut W K`: the hypotheses on the subset.
* `HQFTExterior.cutCobordism`: the cobordism, with the inclusion `cutPlace`.
-/

open Set Filter Topology HQFT
open scoped Manifold ContDiff

noncomputable section

namespace HQFTExterior

/-- The sign rule of an incoming end holds for the inclusion of the boundary hyperplane when
the two signs agree. -/
theorem sign_mul_boundaryOrientationDet_insertZero (s : ℤˣ) :
    (((s * s : ℤˣ) : ℤ) : ℝ) * boundaryOrientationDet
      (Manifold.BoundaryChartChange.insertZeroL (n := 2 + 1)) < 0 := by
  have hM : (Matrix.of fun i : Fin (2 + 1) =>
      (Fin.cons (-(EuclideanSpace.single (0 : Fin (2 + 1)) (1 : ℝ)) i : ℝ) fun k =>
        Manifold.BoundaryChartChange.insertZeroL (n := 2 + 1) (EuclideanSpace.single k 1) i :
          Fin (2 + 1) → ℝ)) = !![-1, 0, 0; 0, 1, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Manifold.BoundaryChartChange.insertZeroL, Manifold.BoundaryStatement.insertZero] <;>
      rfl
  rw [boundaryOrientationDet, hM]
  simp [Matrix.det_fin_three]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]

omit [T2Space M] [CompactSpace M] in
/-- For restricted charts the inclusion of an open part of the boundary has the inclusion of the
hyperplane as its differential. -/
theorem mfderiv_boundaryPiece
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ (2 + 1)).boundary M)]
    (hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 2 + 1) cs)
    (U : TopologicalSpace.Opens ((𝓡∂ (2 + 1)).boundary M)) (z : U) :
    mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        ((Subtype.val : (𝓡∂ (2 + 1)).boundary M → M) ∘ (Subtype.val : U → _)) z =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        Manifold.BoundaryChartChange.insertZeroL (n := 2 + 1)) := by
  have hval : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (Subtype.val : (𝓡∂ (2 + 1)).boundary M → M) z.1
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        Manifold.BoundaryChartChange.insertZeroL (n := 2 + 1)) :=
    Manifold.BoundaryChart.hasMFDerivAt_subtypeVal (n := 2 + 1) cs hcs z.1
  rw [mfderiv_comp z hval.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero),
    Manifold.mfderiv_opens_subtype_val, hval.mfderiv]
  exact ContinuousLinearMap.comp_id _

/-- An open and closed part of the boundary is a pointed closed surface obeying the sign rule of
an incoming end. -/
theorem exists_boundaryEnd (o : ManifoldOrientation (𝓡∂ (2 + 1)) M) {S : Set M}
    (hS : IsClosed S) (hSb : S ⊆ (𝓡∂ (2 + 1)).boundary M)
    (hrest : IsClosed ((𝓡∂ (2 + 1)).boundary M \ S)) :
    ∃ (Y : PointedClosedManifold.{0} 2) (i : Y.M → M), IsClosedEmbedding i ∧
      ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i ∧ range i = S ∧
      ∀ m, (((o.sign (i m) * Y.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i m) < 0 := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ (2 + 1)).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace (2 + 1) M
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (2 + 1) M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ (2 + 1)).boundary M) :=
    Manifold.BoundaryChart.isManifold_boundary (2 + 1) M
  let U : TopologicalSpace.Opens ((𝓡∂ (2 + 1)).boundary M) :=
    ⟨Subtype.val ⁻¹' S, by
      convert (hrest.preimage continuous_subtype_val).isOpen_compl using 1
      ext z
      simp⟩
  let i : U → M :=
    (Subtype.val : (𝓡∂ (2 + 1)).boundary M → M) ∘ (Subtype.val : U → (𝓡∂ (2 + 1)).boundary M)
  have hi : IsEmbedding i :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range i = S := Subset.antisymm (range_subset_iff.2 fun z => z.2)
    fun q hq => ⟨⟨⟨q, hSb hq⟩, hq⟩, rfl⟩
  have hcompact : CompactSpace U := by
    rw [← isCompact_univ_iff, hi.isCompact_iff, image_univ, hrange]
    exact hS.isCompact
  let oY : ManifoldOrientation (𝓡 2) U :=
    { sign := fun z => o.sign z.1.1
      eventually_coherent := fun z => by
        have hsrc := (chart_source_mem_nhds (EuclideanSpace ℝ (Fin 2)) z.1)
        filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).continuousAt.eventually
          (o.eventually_coherent z.1.1), continuous_subtype_val.continuousAt.eventually hsrc]
          with y hy hys
        have hy' : z.1.1 ∈ (chartAt (EuclideanHalfSpace (2 + 1)) z.1.1).source :=
          mem_chart_source _ _
        obtain ⟨a, ha, hdet⟩ :=
          Manifold.exists_pos_det_tangentCoordChange_boundary_eq (m := 2) hcs hys
        simp only [Function.comp_apply] at hy
        rw [ContinuousLinearMap.det, ContinuousLinearMap.det] at hdet
        rw [hdet, mul_left_comm] at hy
        refine lt_of_lt_of_eq (pos_of_mul_pos_right hy ha.le) ?_
        have h1 := Manifold.det_tangentCoordChange_mul_det (I := 𝓡 2) (x := z) (x₀ := y) (y := y)
          (by rw [U.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]; exact hys)
          (mem_chart_source _ y)
        have h2 := Manifold.det_tangentCoordChange_mul_det (I := 𝓡 2) (x := z.1) (x₀ := y.1)
          (y := y.1) hys (mem_chart_source _ y.1)
        rw [Manifold.tangentCoordChange_opens U y z] at h1
        have h3 := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
        rw [← ContinuousLinearMap.det, ← ContinuousLinearMap.det, h3] }
  let B : Set U := range fun C : ConnectedComponents U => Function.surjInv
    ConnectedComponents.surjective_coe C
  refine ⟨PointedClosedManifold.mk U oY B fun m => ?_, i,
    hi.continuous.isClosedEmbedding hi.injective, ?_, hrange, fun z => ?_⟩
  · refine ⟨Function.surjInv ConnectedComponents.surjective_coe (m : ConnectedComponents U),
      ⟨mem_range_self _, ?_⟩, ?_⟩
    · exact ConnectedComponents.coe_eq_coe'.1 (Function.surjInv_eq _ _)
    · rintro _ ⟨⟨C, rfl⟩, hp⟩
      refine congrArg _ ?_
      exact (Function.surjInv_eq ConnectedComponents.surjective_coe C).symm.trans
        (ConnectedComponents.coe_eq_coe'.2 hp)
  · exact (Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2 + 1) _ hcs).comp
      contMDiff_subtype_val
  · show _ * boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i z) < 0
    rw [mfderiv_boundaryPiece hcs U z]
    exact sign_mul_boundaryOrientationDet_insertZero (o.sign z.1.1)

variable (W : HQFT.Cobordism.{0} 2) (K : Set W.W)

/-- A closed subset with the outgoing end in its interior, cut out elsewhere by regular
inequalities at interior points. -/
structure RegularCut : Prop where
  isEmpty₀ : IsEmpty W.base₀.M
  isClosed : IsClosed K
  regular : ∀ q ∈ K, K ∈ 𝓝 q ∨ (𝓡∂ (2 + 1)).IsInteriorPoint q ∧ ∃ (h : W.W → ℝ) (O : Set W.W),
    O ∈ 𝓝 q ∧ ContMDiffOn (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ h O ∧ h q = 0 ∧
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) h q ≠ 0 ∧ ∀ y ∈ O, y ∈ K ↔ 0 ≤ h y
  incl₁_nhds : ∀ m, K ∈ 𝓝 (W.incl₁ m)

variable {W K} (h : RegularCut W K)

/-- The charts of a cut. -/
@[instance_reducible]
def cutCharts : ChartedSpace (EuclideanHalfSpace (2 + 1)) K :=
  (Manifold.exists_manifold_cut h.regular).choose

/-- A cut is a smooth manifold. -/
theorem cut_isManifold :
    letI := cutCharts h
    IsManifold (𝓡∂ (2 + 1)) ∞ K :=
  (Manifold.exists_manifold_cut h.regular).choose_spec.choose

/-- The inclusion of a cut is smooth with bijective differentials, and its boundary is found in
the ambient manifold. -/
theorem cut_spec :
    letI := cutCharts h
    haveI := cut_isManifold h
    ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Subtype.val : K → W.W) ∧
      (∀ q, Function.Bijective (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : K → W.W) q)) ∧
      ∀ q : K, (𝓡∂ (2 + 1)).IsBoundaryPoint q ↔
        (q : W.W) ∈ range W.incl₁ ∨ K ∉ 𝓝 (q : W.W) := by
  obtain ⟨h1, h2, h3, -⟩ := (Manifold.exists_manifold_cut h.regular).choose_spec.choose_spec
  refine ⟨h1, h2, fun q => (h3 q).trans (or_congr ?_ Iff.rfl)⟩
  have hb := W.range_union
  have := h.isEmpty₀
  rw [range_eq_empty W.incl₀, empty_union] at hb
  exact (Set.ext_iff.1 hb (q : W.W)).symm

/-- A map into a cut is smooth when it is smooth into the ambient manifold. -/
theorem cut_contMDiff_of_comp {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {f : Y → K}
    (hf : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (Subtype.val ∘ f)) :
    letI := cutCharts h
    ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ f := by
  intro y
  exact (Manifold.exists_manifold_cut h.regular).choose_spec.choose_spec.2.2.2 (hf y)

/-- The orientation of a cut, for which the inclusion preserves orientation. -/
def cutOrientation :
    letI := cutCharts h
    haveI := cut_isManifold h
    ManifoldOrientation (𝓡∂ (2 + 1)) K :=
  letI := cutCharts h
  haveI := cut_isManifold h
  DefectTQFT.SphereCobordism.ofOrientation (W.orientation.toOrientation.comap Subtype.val
    ((cut_spec h).1.of_le (by simp)) (cut_spec h).2.1)

/-- The inclusion of a cut preserves orientation. -/
theorem cut_isPreserving :
    letI := cutCharts h
    haveI := cut_isManifold h
    (cutOrientation h).IsPreserving W.orientation (Subtype.val : K → W.W) := by
  let _ := cutCharts h
  have := cut_isManifold h
  rw [ManifoldOrientation.isPreserving_iff_preservesAt]
  intro q
  rw [cutOrientation, DefectTQFT.SphereCobordism.toOrientation_ofOrientation]
  exact Manifold.Orientation.preserves_comap _ _ _ _ q

include h in
/-- A cut is compact. -/
theorem cut_compactSpace : CompactSpace K :=
  isCompact_iff_compactSpace.1 h.isClosed.isCompact

/-- The incoming end of a cut: the points of which it is no neighbourhood. -/
theorem exists_cutEnd :
    letI := cutCharts h
    haveI := cut_isManifold h
    ∃ (Y : PointedClosedManifold.{0} 2) (i : Y.M → K), IsClosedEmbedding i ∧
      ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i ∧ range i = {q : K | K ∉ 𝓝 (q : W.W)} ∧
      ∀ m, ((((cutOrientation h).sign (i m) * Y.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
        boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i m) < 0 := by
  let _ := cutCharts h
  have := cut_isManifold h
  have := cut_compactSpace h
  refine exists_boundaryEnd (cutOrientation h) ?_
    (fun q hq => ((cut_spec h).2.2 q).2 (Or.inr hq)) ?_
  · have : {q : K | K ∉ 𝓝 (q : W.W)} = Subtype.val ⁻¹' (interior K)ᶜ := by
      ext q
      simp [mem_interior_iff_mem_nhds]
    rw [this]
    exact isOpen_interior.isClosed_compl.preimage continuous_subtype_val
  · have : (𝓡∂ (2 + 1)).boundary K \ {q : K | K ∉ 𝓝 (q : W.W)} =
        Subtype.val ⁻¹' range W.incl₁ := by
      ext q
      refine ⟨fun hq => (((cut_spec h).2.2 q).1 hq.1).resolve_right hq.2, fun hq => ?_⟩
      obtain ⟨m, hm⟩ := hq
      exact ⟨((cut_spec h).2.2 q).2 (Or.inl ⟨m, hm⟩), not_not.2 (hm ▸ h.incl₁_nhds m)⟩
    rw [this]
    exact W.isClosedEmbedding₁.isClosed_range.preimage continuous_subtype_val

/-- The outgoing end of a cut. -/
def cutIncl₁ (m : W.base₁.M) : K :=
  ⟨W.incl₁ m, mem_of_mem_nhds (h.incl₁_nhds m)⟩

/-- The outgoing end of a cut obeys the sign rule. -/
theorem cut_orientation₁ (m : W.base₁.M) :
    letI := cutCharts h
    haveI := cut_isManifold h
    0 < ((((cutOrientation h).sign (cutIncl₁ h m) * W.base₁.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cutIncl₁ h) m) := by
  let _ := cutCharts h
  have := cut_isManifold h
  have hi : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cutIncl₁ h) m :=
    (cut_contMDiff_of_comp h (f := cutIncl₁ h) W.contMDiff₁ m).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : K → W.W)
      (cutIncl₁ h m) := ((cut_spec h).1 _).mdifferentiableAt (by simp)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cutIncl₁ h) m
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Subtype.val : K → W.W) (cutIncl₁ h m)
  have hcomp : mfderiv (𝓡 2) (𝓡∂ (2 + 1)) W.incl₁ m = D.comp A := mfderiv_comp m hv hi
  have hb : W.incl₁ m ∈ (𝓡∂ (2 + 1)).boundary W.W :=
    W.range_union ▸ Or.inr (mem_range_self m)
  have h0 : ∀ v, D (A v) 0 = 0 := fun v => by
    have hv0 := Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary (hv.comp m hi) hb v
    rw [show Subtype.val ∘ cutIncl₁ h = W.incl₁ from rfl, hcomp] at hv0
    exact hv0
  have ha := HQFT.mfderiv_single_zero_nonneg hv hb
  have hdet : 0 < (((((cutOrientation h).sign (cutIncl₁ h m) *
      W.orientation.sign (W.incl₁ m) : ℤˣ) : ℤ) : ℝ)) * LinearMap.det D.toLinearMap :=
    cut_isPreserving h (cutIncl₁ h m)
  have hW := W.orientation₁ m
  rw [hcomp] at hW
  have hkey := boundaryOrientationDet_comp_left D h0
  set a := D (EuclideanSpace.single 0 1) 0
  set p := boundaryOrientationDet A
  set q := boundaryOrientationDet (D.comp A)
  set d := LinearMap.det D.toLinearMap
  change 0 ≤ a at ha
  rw [Units.val_mul, Int.cast_mul] at hdet hW ⊢
  set σ : ℝ := (((cutOrientation h).sign (cutIncl₁ h m) : ℤ) : ℝ)
  set τ : ℝ := ((W.orientation.sign (W.incl₁ m) : ℤ) : ℝ)
  set s : ℝ := ((W.base₁.orientation.sign m : ℤ) : ℝ)
  change 0 < σ * s * p
  have hττ : τ * τ = 1 := ManifoldOrientation.coe_sign_mul_self _
  have h1 : a * (τ * s * q) = σ * τ * d * (σ * s * p) := by
    have hσσ : σ * σ = 1 := ManifoldOrientation.coe_sign_mul_self _
    linear_combination (τ * s) * hkey - (τ * s * d * p) * hσσ
  have h2 : a ≠ 0 := fun h2 => by
    rw [h2, zero_mul] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact hdet.ne' h3
    · have hq0 : σ * s * p ≠ 0 := mul_ne_zero (mul_ne_zero
        (Int.cast_ne_zero.2 (Units.ne_zero _)) (Int.cast_ne_zero.2 (Units.ne_zero _)))
        (boundaryOrientationDet_ne_zero_of_injective A
          (Function.Injective.of_comp (f := D) (by
            rw [← ContinuousLinearMap.coe_comp, ← hcomp]
            exact Bordism.HQFTBridge.injective_mfderiv_incl₁ W m))
          fun v => Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hi
            (((cut_spec h).2.2 _).2 (Or.inl (mem_range_self m))) v)
      exact hq0 h3
  have h4 : 0 < a * (τ * s * q) := mul_pos (ha.lt_of_ne' h2) hW
  rw [h1] at h4
  exact pos_of_mul_pos_right h4 hdet.le

/-- A regular cut as a cobordism with the same outgoing end. -/
def cutCobordism : HQFT.Cobordism.{0} 2 :=
  letI := cutCharts h
  haveI := cut_isManifold h
  haveI := cut_compactSpace h
  { W := K
    orientation := cutOrientation h
    base₀ := (exists_cutEnd h).choose
    base₁ := W.base₁
    incl₀ := (exists_cutEnd h).choose_spec.choose
    incl₁ := cutIncl₁ h
    isClosedEmbedding₀ := (exists_cutEnd h).choose_spec.choose_spec.1
    isClosedEmbedding₁ := (W.isClosedEmbedding₁.continuous.subtype_mk _).isClosedEmbedding
      fun a b hab => W.isClosedEmbedding₁.injective (congrArg Subtype.val hab)
    contMDiff₀ := (exists_cutEnd h).choose_spec.choose_spec.2.1
    contMDiff₁ := cut_contMDiff_of_comp h (f := cutIncl₁ h) W.contMDiff₁
    disjoint_range := by
      rw [(exists_cutEnd h).choose_spec.choose_spec.2.2.1, disjoint_left]
      rintro _ hq ⟨m, rfl⟩
      exact hq (h.incl₁_nhds m)
    range_union := by
      rw [(exists_cutEnd h).choose_spec.choose_spec.2.2.1]
      ext q
      refine Iff.trans ?_ ((cut_spec h).2.2 q).symm
      rw [or_comm]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m, rfl⟩
      · rintro ⟨m, hm⟩
        exact ⟨m, Subtype.ext hm⟩
    orientation₀ := (exists_cutEnd h).choose_spec.choose_spec.2.2.2
    orientation₁ := cut_orientation₁ h }

/-- The inclusion of a cut. -/
def cutPlace : C((cutCobordism h).W, W.W) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The incoming end of a cut consists of the points of which it is no neighbourhood. -/
theorem cutPlace_image_incl₀ :
    cutPlace h '' range (cutCobordism h).incl₀ = {q | q ∈ K ∧ K ∉ 𝓝 q} := by
  let _ := cutCharts h
  have := cut_isManifold h
  ext q
  have hr := (exists_cutEnd h).choose_spec.choose_spec.2.2.1
  refine ⟨?_, fun ⟨hq, hn⟩ => ⟨⟨q, hq⟩, hr.symm ▸ hn, rfl⟩⟩
  rintro ⟨p, hp, rfl⟩
  exact ⟨p.2, (hr ▸ hp : p ∈ {q : K | K ∉ 𝓝 (q : W.W)})⟩

end HQFTExterior

end

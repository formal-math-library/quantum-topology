/-
Atlases of a closed half-space of hyperbolic 3-space.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Lemmas.GeodesicBoundary.Atlas
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# Atlases of a closed half-space

The closed half-space `Re z ≥ 0` of hyperbolic 3-space has hyperbolic structures with totally
geodesic boundary whose charts are restrictions of the inclusion.  What a chart does off its domain
is free, and can be used to test definitions.

## Main definitions

* `ComparisonTheorems.GeodesicBoundary.inclusionChart V c`: the inclusion on the open subset `V`, with the
  value `c` off `V`.
* `ComparisonTheorems.GeodesicBoundary.inclusionAtlas`: an atlas of such charts.
-/

open MeasureTheory Set Topology Hyperbolic

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

open Classical in
/-- The inclusion of the half-space on the subset `V`, with the value `c` off `V`. -/
def inclusionChart (V : Set side) (c : side) : PartialEquiv side H3 where
  toFun x := if x ∈ V then x else c
  invFun y := if h : y ∈ side then ⟨y, h⟩ else c
  source := V
  target := Subtype.val '' V
  map_source' x hx := by
    rw [if_pos hx]
    exact mem_image_of_mem _ hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [dif_pos x.2]
  left_inv' x hx := by
    simp only [if_pos hx, x.2, dite_true]
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [dif_pos x.2, if_pos hx]

/-- On its domain the chart is the inclusion. -/
theorem inclusionChart_apply {V : Set side} {c x : side} (hx : x ∈ V) : inclusionChart V c x = x :=
  if_pos hx

/-- Off its domain the chart is constant. -/
theorem inclusionChart_apply_of_notMem {V : Set side} {c x : side} (hx : x ∉ V) :
    inclusionChart V c x = c :=
  if_neg hx

/-- The atlas of the half-space whose charts belong to the pairs in `A`, open sets that cover it. -/
def inclusionAtlas (A : Set (Set side × side)) (hA : ∀ V ∈ A, IsOpen V.1)
    (hc : ∀ x, ∃ V ∈ A, x ∈ V.1) : Atlas side :=
  have key : ∀ V ∈ A, ∃ U, IsOpen U ∧ Subtype.val '' V.1 = U ∩ ((1 : H3 ≃ᵢ H3) '' side) := by
    intro V hV
    obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.1 (hA V hV)
    refine ⟨U, hU, ?_⟩
    rw [← hUV, Subtype.image_preimage_coe, inter_comm]
    exact congrArg _ (image_id _).symm
  { atlas := (fun V => inclusionChart V.1 V.2) '' A
    isOpen_source := by
      rintro _ ⟨V, hV, rfl⟩
      exact hA V hV
    continuousOn := by
      rintro _ ⟨V, -, rfl⟩
      exact continuous_subtype_val.continuousOn.congr fun x hx => inclusionChart_apply hx
    continuousOn_symm := by
      rintro _ ⟨V, -, rfl⟩
      have h : ∀ y : Subtype.val '' V.1, (y : H3) ∈ side := by
        rintro ⟨_, x, -, rfl⟩
        exact x.2
      exact continuousOn_iff_continuous_domRestrict.2
        ((continuous_subtype_val.subtype_mk h).congr fun y => (dif_pos (h y)).symm)
    exists_mem_source := fun x => by
      obtain ⟨V, hV, hx⟩ := hc x
      exact ⟨_, mem_image_of_mem _ hV, hx⟩
    transition := by
      rintro _ ⟨V, hV, rfl⟩ _ ⟨W, hW, rfl⟩ x hx
      refine ⟨1, ?_⟩
      filter_upwards [((hA V hV).inter (hA W hW)).mem_nhds hx] with y hy
      exact (inclusionChart_apply hy.2).trans (inclusionChart_apply hy.1).symm
    exists_halfSpace := by
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨_, ⟨1, rfl⟩, key V hV⟩ }

/-- The hyperbolic volume on the half-space. -/
def sideVolume : @Measure side (borel side) :=
  letI := borel side
  (volume : Measure H3).comap Subtype.val

/-- The volume of a set in the half-space is that of the same set in hyperbolic space. -/
theorem sideVolume_apply (B : Set side) : sideVolume B = volume (Subtype.val '' B : Set H3) := by
  let := borel side
  have : BorelSpace side := ⟨rfl⟩
  exact isClosed_side.isClosedEmbedding_subtypeVal.measurableEmbedding.comap_apply _ B

/-- The half-space has infinite volume. -/
theorem volume_side : volume side = ⊤ :=
  top_unique (volume_strip.ge.trans (measure_mono fun _ hp => hp.1.le))

/-- A point of the half-space. -/
def sidePoint : side :=
  ⟨UpperHalfSpace.mk 0 1 one_pos, le_rfl (a := (0 : ℝ))⟩

/-- The ball about the point, in the half-space. -/
def sideBall : Set side :=
  Metric.ball sidePoint 1

/-- The atlas with the inclusion as its only chart. -/
def oneChart : Atlas side :=
  inclusionAtlas {(univ, sidePoint)} (fun _ hV => hV ▸ isOpen_univ) fun x => ⟨_, rfl, mem_univ x⟩

/-- The atlas with the inclusion and its restriction to a ball as charts; off the ball the second
chart is constant. -/
def twoCharts : Atlas side :=
  inclusionAtlas {(univ, sidePoint), (sideBall, sidePoint)}
    (by
      rintro _ (rfl | rfl)
      exacts [isOpen_univ, Metric.isOpen_ball])
    fun x => ⟨_, .inl rfl, mem_univ x⟩

/-- The ball has finite volume. -/
theorem volume_sideBall_lt_top : volume (Subtype.val '' sideBall : Set H3) < ⊤ := by
  refine (measure_mono ?_).trans_lt
    (isCompact_closedBall (sidePoint : UpperHalfSpace) 1).measure_lt_top
  rintro _ ⟨x, hx, rfl⟩
  exact (Metric.mem_ball.1 hx).le

/-- The ball has positive volume. -/
theorem volume_sideBall_pos : 0 < volume (Subtype.val '' sideBall : Set H3) := by
  have h := inter_image_side_subset_closure_interior
    (Metric.isOpen_ball (x := (sidePoint : UpperHalfSpace)) (ε := 1)) 1
  have e : Metric.ball (sidePoint : UpperHalfSpace) 1 ∩
      (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' side = Subtype.val '' sideBall := by
    rw [show (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' side = side from image_id _, inter_comm]
    exact (Subtype.image_preimage_coe _ _).symm
  rw [e] at h
  have hne := closure_nonempty_iff.1 ⟨_, h ⟨_, Metric.mem_ball_self one_pos, rfl⟩⟩
  exact (isOpen_interior.measure_pos volume hne).trans_le (measure_mono interior_subset)

/-- The inclusion of the half-space is a development of the half-space. -/
theorem isDevelopment_oneChart : oneChart.IsDevelopment (.id side) Subtype.val := by
  rintro x _ ⟨V, rfl, rfl⟩ -
  exact ⟨1, Filter.Eventually.of_forall fun y => (inclusionChart_apply (mem_univ y)).symm⟩

end ComparisonTheorems.GeodesicBoundary

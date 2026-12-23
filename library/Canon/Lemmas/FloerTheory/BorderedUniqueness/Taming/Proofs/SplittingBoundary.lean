/-
The pieces of the splitting on the boundary and in the column over the crossing.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingSetup
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.TorusMap

/-!
# The pieces on the boundary and at the crossing

The boundary torus is the bottom of the product over the closed unit disc in square coordinates:
the marked disc is the bottom of the tube, and the outside is the rest.  In the column over the
crossing the upper piece is what is below the surface or in the tube.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.torusParametrisation_polar`: the polar coordinates.
* `FloerTheory.BorderedUniqueness.SplittingSetup.lowerPiece_inter_boundary`,
  `FloerTheory.BorderedUniqueness.SplittingSetup.upperPiece_inter_boundary`: the boundary parts.
* `FloerTheory.BorderedUniqueness.SplittingSetup.column_mem_upperPiece_iff`,
  `FloerTheory.BorderedUniqueness.SplittingSetup.column_mem_lowerPiece_iff`: the column.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The point at the radius `r` and the turn `t` of the polygon, read in square coordinates. -/
theorem squareMap_polar {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    squareMap ((r : ℂ) * Complex.exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * Complex.I)) =
      torusCoord ((r : ℂ) * Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)) := by
  rw [squareMap_exp r hr t, torusCoord, torusCoord, squareCoord_ofReal_mul hr]
  ext <;> simp

theorem norm_ofReal_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]

/-- Every point of the plane in these polar coordinates. -/
theorem exists_eq_polar (z : ℂ) :
    ∃ t : ℝ, z = (‖z‖ : ℂ) * Complex.exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * Complex.I) := by
  refine ⟨(π / 4 - Complex.arg z) / (2 * π), ?_⟩
  rw [show π / 4 - 2 * π * ((π / 4 - Complex.arg z) / (2 * π)) = Complex.arg z by field_simp; ring]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {φ : ℝ × ℝ → M}
  {g : ℕ} {C U : Set M} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The parametrisation in polar coordinates. -/
theorem torusParametrisation_polar {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    torusParametrisation φ (Surface.polar torusCircle r t) =
      d.point ((r : ℂ) * Complex.exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * Complex.I)) 0 := by
  rw [point, squareMap_polar hr.1, d.prod_zero, torusCircle.polar_eq_planePoint hr,
    torusParametrisation_planePoint d.isBorderedStructure
      ((norm_ofReal_mul_exp hr.1 _).le.trans hr.2)]

/-- The images of the parts of the polygon given by the radius. -/
theorem image_polar {A : Set ℝ} (hA : A ⊆ Icc 0 1) :
    torusParametrisation φ '' {x | ∃ r t, r ∈ A ∧ x = Surface.polar torusCircle r t} =
      (fun z => d.point z 0) '' {z | ‖z‖ ∈ A} := by
  ext q
  constructor
  · rintro ⟨_, ⟨r, t, hr, rfl⟩, rfl⟩
    exact ⟨_, by rwa [mem_ofPred_eq, norm_ofReal_mul_exp (hA hr).1],
      (d.torusParametrisation_polar (hA hr) t).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_polar z
    refine ⟨_, ⟨‖z‖, t, hz, rfl⟩, ?_⟩
    rw [d.torusParametrisation_polar (hA hz) t, ← ht]

theorem markedDisc_eq :
    torusParametrisation φ '' Surface.markedDisc torusCircle =
      (fun z => d.point z 0) '' closedBall 0 (1 / 2) := by
  rw [Surface.markedDisc, d.image_polar (A := Icc 0 (1 / 2)) (Icc_subset_Icc_right (by norm_num))]
  congr 1
  ext z
  simp

theorem markedComplement_eq :
    torusParametrisation φ '' Surface.markedComplement torusCircle =
      (fun z => d.point z 0) '' {z | ‖z‖ ∈ Icc (1 / 2 : ℝ) 1} :=
  d.image_polar (Icc_subset_Icc_left (by norm_num))

theorem range_markedCircle :
    (range fun t => torusParametrisation φ (Surface.markedCircle torusCircle t)) =
      (fun z => d.point z 0) '' sphere 0 (1 / 2) := by
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨_, mem_sphere_zero_iff_norm.2 (norm_ofReal_mul_exp (by norm_num) _),
      (d.torusParametrisation_polar ⟨by norm_num, by norm_num⟩ t).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_polar z
    refine ⟨t, ?_⟩
    show torusParametrisation φ (Surface.polar torusCircle (1 / 2) t) = d.point z 0
    rw [d.torusParametrisation_polar ⟨by norm_num, by norm_num⟩ t]
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hz] at ht
    exact congrArg (fun w => d.point w 0) ht.symm

theorem range_eq_image : range φ = (fun z => d.point z 0) '' closedBall 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, e⟩ := d.exists_prod_eq (r := 0) ⟨le_rfl, zero_le_one⟩ (x := x)
    refine ⟨squareMap.symm y, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have := norm_squareMap (squareMap.symm y)
      rw [squareMap.apply_symm_apply] at this
      linarith
    · show d.prod (squareMap (squareMap.symm y), 0) = φ x
      rw [squareMap.apply_symm_apply, e, d.prod_zero]
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨squareMap z, (d.prod_zero _).symm⟩

/-- The product is on the boundary at the height zero alone. -/
theorem point_mem_boundary_iff {z : ℂ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    d.point z r ∈ range φ ↔ r = 0 := by
  refine ⟨?_, fun h => ⟨squareMap z, by rw [h, point, d.prod_zero]⟩⟩
  rintro ⟨x, hx⟩
  rw [← d.prod_zero] at hx
  exact ((d.prod_eq_iff ⟨le_rfl, zero_le_one⟩ hr).1 hx).1.symm

include d in
theorem range_subset : range φ ⊆ C := by
  rintro _ ⟨x, rfl⟩
  exact d.prod_zero x ▸ d.prod_mem ⟨le_rfl, zero_le_one⟩

include d in
theorem disjoint_range : Disjoint U (range φ) := by
  rw [d.boundary_eq]
  exact d.isTameDiagram.disjoint_boundary

/-- The lower piece has the outside of the marked disc. -/
theorem lowerPiece_inter_boundary :
    d.lowerPiece ∩ range φ =
      torusParametrisation φ '' Surface.markedComplement torusCircle := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [d.markedComplement_eq]
  ext q
  constructor
  · rintro ⟨⟨-, hT⟩, hq⟩
    obtain ⟨z, hz, rfl⟩ := d.range_eq_image.le hq
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨z, ⟨not_lt.1 fun h => hT ?_, hz⟩, rfl⟩
    rw [d.mem_openTube_iff h0 hz, tubeRadius_zero]
    exact h
  · rintro ⟨z, hz, rfl⟩
    have hq : d.point z 0 ∈ range φ := (d.point_mem_boundary_iff h0).2 rfl
    refine ⟨⟨d.range_subset hq, ?_⟩, hq⟩
    show d.point z 0 ∉ d.openTube
    rw [d.mem_openTube_iff h0 hz.2, tubeRadius_zero]
    exact not_lt.2 hz.1

/-- The upper piece has the marked disc. -/
theorem upperPiece_inter_boundary :
    d.upperPiece ∩ range φ = torusParametrisation φ '' Surface.markedDisc torusCircle := by
  rw [d.markedDisc_eq]
  ext q
  constructor
  · rintro ⟨hU | ⟨⟨z, r⟩, hz, rfl⟩, hq⟩
    · exact absurd hq (disjoint_left.1 d.disjoint_range hU)
    · obtain rfl : r = 0 := (d.point_mem_boundary_iff hz.1).1 hq
      exact ⟨z, mem_closedBall_zero_iff.2 (hz.2.trans_eq (tubeRadius_zero _)), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨.inr ⟨(z, 0), ⟨⟨le_rfl, zero_le_one⟩, ?_⟩, rfl⟩,
      (d.point_mem_boundary_iff ⟨le_rfl, zero_le_one⟩).2 rfl⟩
    rw [tubeRadius_zero]
    exact mem_closedBall_zero_iff.1 hz

section Column

variable {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1)

include hq

theorem norm_smul_lt : ‖d.σ • q.1‖ < 4 * d.σ := by
  rw [norm_smul, Real.norm_of_nonneg d.σ_pos.le]
  nlinarith [d.σ_pos, mem_ball_zero_iff.1 hq.1]

theorem column_mem_iff : (d.column q ∈ C ↔ 0 ≤ q.2) ∧ (d.column q ∈ U ↔ q.2 ≤ 0) := by
  have hn : ‖q.1‖ < 4 := (mem_ball_zero_iff.1 hq.1).trans (by norm_num)
  rcases le_or_gt q.2 0 with h | h
  · rw [d.column_of_nonpos hn h]
    exact ⟨d.collar_spec.2.2.2.2 _, d.collar_spec.2.2.2.1 _⟩
  · have hr : 1 - q.2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith⟩
    rw [d.column_of_nonneg h.le]
    exact ⟨iff_of_true (d.point_mem (Ico_subset_Icc_self hr)) h.le,
      iff_of_false (d.prod_notMem hr) (not_le.2 h)⟩

theorem norm_tubeRadius_smul (h : 0 ≤ q.2) :
    ‖tubeRadius d.σ (1 - q.2) • q.1‖ = tubeRadius d.σ (1 - q.2) * ‖q.1‖ ∧
      0 < tubeRadius d.σ (1 - q.2) ∧ 1 - q.2 ∈ Icc (0 : ℝ) 1 ∧
      ‖tubeRadius d.σ (1 - q.2) • q.1‖ < 1 := by
  have hr : 1 - q.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith⟩
  have hk := tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr
  have hk0 := d.σ_pos.trans_le hk.1
  have he : ‖tubeRadius d.σ (1 - q.2) • q.1‖ = tubeRadius d.σ (1 - q.2) * ‖q.1‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk0.le]
  refine ⟨he, hk0, hr, ?_⟩
  rw [he]
  nlinarith [mem_ball_zero_iff.1 hq.1, hk.2, norm_nonneg q.1]

theorem column_mem_openTube_iff : d.column q ∈ d.openTube ↔ 0 ≤ q.2 ∧ ‖q.1‖ < 1 := by
  rcases le_or_gt 0 q.2 with h | h
  · obtain ⟨he, hk0, hr, hlt⟩ := d.norm_tubeRadius_smul hq h
    rw [d.column_of_nonneg h, d.mem_openTube_iff hr hlt.le, he, and_iff_right h,
      mul_lt_iff_lt_one_right hk0]
  · exact iff_of_false (fun hm => h.not_ge ((d.column_mem_iff hq).1.1
      (d.tube_subset (d.openTube_subset_tube hm)))) fun hm => h.not_ge hm.1

theorem column_mem_tube_iff : d.column q ∈ d.tube ↔ 0 ≤ q.2 ∧ ‖q.1‖ ≤ 1 := by
  rcases le_or_gt 0 q.2 with h | h
  · obtain ⟨he, hk0, hr, hlt⟩ := d.norm_tubeRadius_smul hq h
    rw [d.column_of_nonneg h, d.mem_tube_iff hr hlt.le, he, and_iff_right h,
      mul_le_iff_le_one_right hk0]
  · exact iff_of_false (fun hm => h.not_ge ((d.column_mem_iff hq).1.1 (d.tube_subset hm)))
      fun hm => h.not_ge hm.1

/-- The upper piece in the column. -/
theorem column_mem_upperPiece_iff : d.column q ∈ d.upperPiece ↔ q.2 ≤ 0 ∨ ‖q.1‖ ≤ 1 := by
  show d.column q ∈ U ∪ d.tube ↔ _
  rw [mem_union, (d.column_mem_iff hq).2, d.column_mem_tube_iff hq]
  refine or_congr_right' fun h => ?_
  exact ⟨fun h' => h'.2, fun h' => ⟨(not_le.1 h).le, h'⟩⟩

/-- The lower piece in the column. -/
theorem column_mem_lowerPiece_iff : d.column q ∈ d.lowerPiece ↔ 0 ≤ q.2 ∧ 1 ≤ ‖q.1‖ := by
  show d.column q ∈ C \ d.openTube ↔ _
  rw [Set.mem_sdiff, (d.column_mem_iff hq).1, d.column_mem_openTube_iff hq]
  refine and_congr_right fun h => ?_
  rw [and_iff_right h, not_lt]

/-- The boundary is met by the top of the column alone. -/
theorem column_mem_boundary_iff : d.column q ∈ range φ ↔ q.2 = 1 := by
  rcases le_or_gt 0 q.2 with h | h
  · rw [d.column_of_nonneg h, d.point_mem_boundary_iff (d.norm_tubeRadius_smul hq h).2.2.1]
    constructor <;> intro h' <;> linarith
  · refine iff_of_false (fun hm => ?_) (by linarith)
    exact h.not_ge ((d.column_mem_iff hq).1.1 (d.range_subset hm))

end Column

end SplittingSetup

end FloerTheory.BorderedUniqueness

end

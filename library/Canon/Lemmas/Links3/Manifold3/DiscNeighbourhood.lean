import Canon.Manifold3.SeifertFibred
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Discs around the points of a surface

Every point of a surface, possibly with boundary, has a neighbourhood homeomorphic to the closed
unit disc (`Published3.exists_disc_mem_nhds`); for a point off the boundary the disc can be centred
at the point (`Published3.exists_disc_centred`). In the product with the circle a disc gives a
trivially fibred solid torus (`Published3.exists_solidTorus_over_disc`).
-/

open Set Metric Topology
open scoped Manifold

namespace Published3

/-- A bounded closed convex set of the plane with an interior point is a closed disc. -/
theorem nonempty_homeomorph_disc_of_convex {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hi : (interior K).Nonempty) (hb : Bornology.IsBounded K)
    (hc : IsClosed K) : Nonempty (K ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hi hb
  rw [hc.closure_eq] at h₂
  have h₃ : Complex.orthonormalBasisOneI.repr.symm '' closedBall 0 1 = closedBall (0 : ℂ) 1 := by
    rw [LinearIsometryEquiv.image_closedBall, map_zero]
  exact ⟨((h.image K).trans (Homeomorph.setCongr h₂)).trans
    ((Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.image (closedBall 0 1)).trans
      (Homeomorph.setCongr h₃))⟩

/-- A round disc of the plane is homeomorphic to the closed unit disc, its centre to `0`. -/
theorem exists_homeomorph_disc_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∃ e : closedBall c r ≃ₜ closedBall (0 : ℂ) 1, ∀ y, (e y : ℂ) = 0 ↔ y.1 = c := by
  let g : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := ((Homeomorph.addRight (-c)).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have hg : ∀ y, ‖g y‖ = r⁻¹ * dist y c := fun y => by
    change ‖Complex.orthonormalBasisOneI.repr.symm (r⁻¹ • (y + -c))‖ = _
    rw [LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      ← sub_eq_add_neg, dist_eq_norm]
  have h₁ : g '' closedBall c r = closedBall (0 : ℂ) 1 := by
    rw [g.image_eq_preimage_symm]
    ext z
    rw [mem_preimage, mem_closedBall, mem_closedBall_zero_iff, ← g.apply_symm_apply z, hg,
      g.symm_apply_apply, inv_mul_le_one₀ hr]
  refine ⟨(g.image _).trans (Homeomorph.setCongr h₁), fun y => ?_⟩
  change g y.1 = 0 ↔ _
  rw [← norm_eq_zero, hg, mul_eq_zero, inv_eq_zero, or_iff_right hr.ne', dist_eq_zero]

variable {F : Type*} [TopologicalSpace F]

/-- A set of points of the half-plane that lies in the image of a chart of the surface is
homeomorphic to the set of the points of the surface that the chart sends to it. -/
theorem exists_homeomorph_of_subset_chart (φ : OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (h₀ : ∀ y ∈ K, 0 ≤ y 0)
    (h : ∀ y : EuclideanHalfSpace 2, y.1 ∈ K → y ∈ φ.target) :
    ∃ e : {x | x ∈ φ.source ∧ (φ x).1 ∈ K} ≃ₜ K, ∀ x, (e x).1 = (φ x.1).1 := by
  have h₁ : φ '' {x | x ∈ φ.source ∧ (φ x).1 ∈ K} = {y | y.1 ∈ K} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      refine ⟨φ.symm y, ⟨φ.map_target (h y hy), ?_⟩, φ.right_inv (h y hy)⟩
      rw [φ.right_inv (h y hy)]
      exact hy
  have h₂ : Subtype.val '' {y : EuclideanHalfSpace 2 | y.1 ∈ K} = K := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · exact fun hy => ⟨⟨y, h₀ y hy⟩, hy, rfl⟩
  exact ⟨(φ.homeomorphOfImageSubsetSource (fun x hx => hx.1) h₁).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h₂)), fun _ => rfl⟩

/-- A small disc of the plane around the image of a point of the surface meets the half-plane
within the image of the chart; off the boundary it lies in the half-plane. -/
theorem exists_closedBall_chart (φ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) {x : F}
    (hx : x ∈ φ.source) :
    ∃ r > 0, (∀ y : EuclideanHalfSpace 2, y.1 ∈ closedBall (φ x).1 r → y ∈ φ.target) ∧
      (0 < (φ x).1 0 → ∀ y ∈ closedBall (φ x).1 r, 0 < y 0) ∧
      {a | a ∈ φ.source ∧ (φ a).1 ∈ closedBall (φ x).1 r} ∈ 𝓝 x := by
  obtain ⟨U, hU, hUφ⟩ := isOpen_induced_iff.mp φ.open_target
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 := by fun_prop
  have hV : {y : EuclideanSpace ℝ (Fin 2) | y ∈ U ∧ (0 < (φ x).1 0 → 0 < y 0)} ∈ 𝓝 (φ x).1 := by
    have hxU : (φ x).1 ∈ U := by
      change φ x ∈ Subtype.val ⁻¹' U
      rw [hUφ]
      exact φ.map_source hx
    refine Filter.inter_mem (hU.mem_nhds hxU) ?_
    by_cases h : 0 < (φ x).1 0
    · filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h] with y hy _ using hy
    · exact Filter.univ_mem' fun y h' => absurd h' h
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨r, hr, fun y hy => ?_, fun h y hy => (hball hy).2 h, ?_⟩
  · rw [← hUφ]
    exact (hball hy).1
  · have hn : (fun a => (φ a).1) ⁻¹' closedBall (φ x).1 r ∈ 𝓝 x :=
      (continuous_subtype_val.continuousAt.comp (φ.continuousAt hx)).preimage_mem_nhds
        (closedBall_mem_nhds _ hr)
    filter_upwards [hn, φ.open_source.mem_nhds hx] with y hy hys using ⟨hys, hy⟩

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Every point of a surface, possibly with boundary, has a neighbourhood that is a closed
disc. -/
theorem exists_disc_mem_nhds (x : F) :
    ∃ D ∈ 𝓝 x, Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) := by
  let φ := chartAt (EuclideanHalfSpace 2) x
  obtain ⟨r, hr, hball, -, hn⟩ := exists_closedBall_chart φ (mem_chart_source _ x)
  let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (φ x).1 r ∩ {y | 0 ≤ y 0}
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin 2) => y 0 := by fun_prop
  have hKc : IsClosed K := isClosed_closedBall.inter (isClosed_le continuous_const hcont)
  have hK : Convex ℝ K := (convex_closedBall _ _).inter
    (convex_halfSpace_ge (f := fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
  have hi : (interior K).Nonempty := by
    have hsub : ball (φ x).1 r ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0} ⊆ interior K :=
      interior_maximal (inter_subset_inter ball_subset_closedBall fun y (hy : 0 < y 0) => hy.le)
        (isOpen_ball.inter (isOpen_lt continuous_const hcont))
    refine ⟨(φ x).1 + PiLp.single 2 (0 : Fin 2) (r / 2), hsub ⟨?_, ?_⟩⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · have := (φ x).2
      change 0 < (φ x).1 0 + (PiLp.single 2 (0 : Fin 2) (r / 2) : EuclideanSpace ℝ (Fin 2)) 0
      rw [PiLp.single_apply, if_pos rfl]
      linarith
  obtain ⟨e, -⟩ := exists_homeomorph_of_subset_chart φ (K := K) (fun y hy => hy.2)
    fun y hy => hball y hy.1
  obtain ⟨g⟩ := nonempty_homeomorph_disc_of_convex hK hi (isBounded_closedBall.subset
    inter_subset_left) hKc
  refine ⟨_, ?_, ⟨e.trans g⟩⟩
  filter_upwards [hn] with y hy using ⟨hy.1, hy.2, (φ y).2⟩

/-- A point of a surface off the boundary is the centre of a closed disc in the surface that is a
neighbourhood of it. -/
theorem exists_disc_centred {x : F} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ D ∈ 𝓝 x, ∃ e : D ≃ₜ closedBall (0 : ℂ) 1, ∀ y, (e y : ℂ) = 0 ↔ y.1 = x := by
  let φ := chartAt (EuclideanHalfSpace 2) x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  obtain ⟨r, hr, hball, hpos, hn⟩ := exists_closedBall_chart φ hxs
  have h₀ : 0 < (φ x).1 0 := by
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at hx
    exact hx
  obtain ⟨e, he⟩ := exists_homeomorph_of_subset_chart φ (fun y hy => (hpos h₀ y hy).le) hball
  obtain ⟨g, hg⟩ := exists_homeomorph_disc_closedBall (φ x).1 hr
  refine ⟨_, hn, e.trans g, fun y => ?_⟩
  change ((g (e y) : closedBall (0 : ℂ) 1) : ℂ) = 0 ↔ _
  rw [hg, he]
  exact ⟨fun h => φ.injOn y.2.1 hxs (Subtype.ext h), fun h => by rw [h]⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A disc in the surface gives a solid torus in the product, fibred by the circles over the
points of the disc. -/
theorem exists_solidTorus_over_disc {D : Set F} (e : D ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ g : (Prod.fst ⁻¹' D : Set (F × Circle)) ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, g x = (e ⟨x.1.1, x.2⟩, x.1.2)) ∧
      ∀ x y, x.1.1 = y.1.1 ↔ Manifold3.fibredSolidTorus 0 1 (g x) (g y) := by
  let g : (Prod.fst ⁻¹' D : Set (F × Circle)) ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => (e ⟨x.1.1, x.2⟩, x.1.2)
      invFun := fun x => ⟨(e.symm x.1, x.2), (e.symm x.1).2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨g, fun _ => rfl, fun x y => ?_⟩
  constructor
  · intro h
    refine ⟨y.1.2 / x.1.2, ?_, ?_⟩
    · have : (⟨y.1.1, y.2⟩ : D) = ⟨x.1.1, x.2⟩ := Subtype.ext h.symm
      change ((e ⟨y.1.1, y.2⟩ : closedBall (0 : ℂ) 1) : ℂ) = _
      rw [this, zpow_zero, Circle.coe_one, one_mul]
      rfl
    · change y.1.2 = (y.1.2 / x.1.2) ^ (1 : ℤ) * x.1.2
      rw [zpow_one, div_mul_cancel]
  · rintro ⟨θ, h, -⟩
    rw [zpow_zero, Circle.coe_one, one_mul] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h)).symm

end Published3

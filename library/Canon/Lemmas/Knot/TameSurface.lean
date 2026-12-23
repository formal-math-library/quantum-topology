/-
Smooth surfaces in a 3-manifold are locally flat, and flat points are not edge points.
-/
import Canon.Knot.Seifert
import Canon.TopManifold.Submanifold
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Lemmas.TopManifold.SubmanifoldBoundary

/-!
# Smooth surfaces are locally flat

The smooth charts of `Knot.IsSurfaceAt` and `Knot.IsSurfaceWithEdgeAt` flatten a surface onto the
plane `y₀ = 0` and onto the half-plane `y₀ = 0`, `y₁ ≥ 0`; the topological charts of
`TopManifold.HasFlatChartAt 3 2` and `TopManifold.HasInteriorBoundaryChartAt 3 2` flatten it onto
the plane `y₂ = 0` and onto the half-plane `y₂ = 0`, `y₀ ≥ 0`.  A cyclic permutation of the
coordinates leads from the first to the second.

## Main results

* `Knot.IsSurfaceAt.hasFlatChartAt`: a smooth surface without boundary is locally flat.
* `Knot.IsSurfaceWithEdgeAt.hasInteriorBoundaryChartAt`: a smooth surface is locally flat along
  its boundary curve.
* `TopManifold.mem_coordPlane_three_two`: the model plane of `ℝ³` is the plane `y₂ = 0`.
* `TopManifold.HasFlatChartAt.mem_interior`,
  `TopManifold.HasInteriorBoundaryChartAt.interior_nonempty`: a set with a chart of the full
  dimension has interior points.
* `TopManifold.interior_eq_empty_of_forall_apply_two_eq_zero`: a subset of a plane of `ℝ³` has
  no interior point.
* `TopManifold.HasInteriorBoundaryChartAt.exists_ne_hasInteriorBoundaryChartAt`: an edge point
  of a surface in a 3-dimensional space is not the only one.
-/

open Set

namespace Knot

/-- The cyclic permutation `(y₀, y₁, y₂) ↦ (y₁, y₂, y₀)` of the coordinates of `ℝ³`, as a
homeomorphism. -/
noncomputable def rotateCoord : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3).symm).toHomeomorph

/-- The coordinates of the image of a point under the cyclic permutation of the coordinates. -/
theorem rotateCoord_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotateCoord y i = y (finRotate 3 i) := by
  simp [rotateCoord, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The coordinate of index `0` of the image is the coordinate of index `1`. -/
theorem rotateCoord_apply_zero (y : EuclideanSpace ℝ (Fin 3)) : rotateCoord y 0 = y 1 :=
  rotateCoord_apply y 0

/-- The coordinate of index `2` of the image is the coordinate of index `0`. -/
theorem rotateCoord_apply_two (y : EuclideanSpace ℝ (Fin 3)) : rotateCoord y 2 = y 0 :=
  rotateCoord_apply y 2

/-- The cyclic permutation of the coordinates carries the plane `y₀ = 0` onto the model plane
`y₂ = 0`. -/
theorem rotateCoord_mem_coordPlane_iff (y : EuclideanSpace ℝ (Fin 3)) :
    rotateCoord y ∈ TopManifold.coordPlane 3 2 ↔ y 0 = 0 := by
  constructor
  · intro h
    have := h 2 le_rfl
    rwa [rotateCoord_apply_two] at this
  · intro h i hi
    have hi2 : i = 2 := by
      ext
      have := i.2
      simp only [Fin.val_two]
      omega
    rw [hi2, rotateCoord_apply_two, h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth surface without boundary is locally flat: a smooth chart that carries the set `F`
onto the plane `y₀ = 0`, followed by the cyclic permutation of the coordinates, is a chart of
type (α) of dimension `2`. -/
theorem IsSurfaceAt.hasFlatChartAt {F : Set M} {p : M} (h : IsSurfaceAt F p) :
    TopManifold.HasFlatChartAt 3 2 F p := by
  obtain ⟨φ, -, hp, hφ⟩ := h
  refine ⟨φ.transHomeomorph rotateCoord, hp,
    (TopManifold.image_source_inter_eq_iff _ _ _).2 fun x hx => ?_⟩
  have hx' : x ∈ φ.source := hx
  rw [TopManifold.mem_iff_of_image_source_inter_eq φ hφ hx']
  exact (rotateCoord_mem_coordPlane_iff (φ x)).symm

/-- A smooth surface is locally flat along its boundary curve: a smooth chart that carries the
set `F` onto the half-plane `y₀ = 0`, `y₁ ≥ 0` and the curve `C` onto its edge, followed by the
cyclic permutation of the coordinates, is a chart of type (γ) of dimension `2` at every point of
`C` in its domain. -/
theorem IsSurfaceWithEdgeAt.hasInteriorBoundaryChartAt {F C : Set M} {p : M}
    (h : IsSurfaceWithEdgeAt F C p) (hp : p ∈ C) :
    TopManifold.HasInteriorBoundaryChartAt 3 2 F p := by
  obtain ⟨φ, -, hps, hφ, hφC⟩ := h
  refine ⟨two_pos, φ.transHomeomorph rotateCoord, hps, ?_,
    (TopManifold.image_source_inter_eq_iff _ _ _).2 fun x hx => ?_⟩
  · have h1 : φ p ∈ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} :=
      (TopManifold.mem_iff_of_image_source_inter_eq φ hφC hps).1 hp
    change rotateCoord (φ p) 0 = 0
    rw [rotateCoord_apply_zero]
    exact h1.2
  · have hx' : x ∈ φ.source := hx
    rw [TopManifold.mem_iff_of_image_source_inter_eq φ hφ hx']
    change φ x 0 = 0 ∧ 0 ≤ φ x 1 ↔
      rotateCoord (φ x) ∈ TopManifold.coordPlane 3 2 ∧ 0 ≤ rotateCoord (φ x) 0
    rw [rotateCoord_mem_coordPlane_iff, rotateCoord_apply_zero]

end Knot

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- A vector of `ℝ³` lies in the model plane of dimension `2` exactly when its coordinate of
index `2` vanishes. -/
theorem mem_coordPlane_three_two {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ coordPlane 3 2 ↔ y 2 = 0 := by
  constructor
  · intro h
    exact h 2 le_rfl
  · intro h i hi
    have hi2 : i = 2 := by
      ext
      have := i.isLt
      change 2 ≤ (i : ℕ) at hi
      change (i : ℕ) = 2
      omega
    rw [hi2]
    exact h

/-- A set with a chart of type (α) of the full dimension at a point contains a neighbourhood of
the point: the model plane of dimension `n` of `ℝⁿ` is the whole space. -/
theorem HasFlatChartAt.mem_interior {n : ℕ} {S : Set M} {x : M} (h : HasFlatChartAt n n S x) :
    x ∈ interior S := by
  obtain ⟨Φ, hxs, hΦ⟩ := h
  refine _root_.mem_interior.2 ⟨Φ.source, fun y hy => ?_, Φ.open_source, hxs⟩
  have hy' : Φ y ∈ Φ '' (Φ.source ∩ S) := by
    rw [hΦ]
    exact ⟨Φ.map_source hy, fun i hi => absurd i.isLt (not_lt.2 hi)⟩
  obtain ⟨y', ⟨hy's, hy'S⟩, he⟩ := hy'
  rwa [← Φ.injOn hy's hy he]

/-- A set with a chart of type (γ) of the full dimension at a point contains a nonempty open
set: the part `y₀ > 0` of the chart. -/
theorem HasInteriorBoundaryChartAt.interior_nonempty {n : ℕ} [NeZero n] {S : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt n n S x) : (interior S).Nonempty := by
  obtain ⟨-, Φ, hxs, hx0, hΦ⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hxs)
  set z : EuclideanSpace ℝ (Fin n) := Φ x + EuclideanSpace.single (0 : Fin n) (ε / 2) with hz
  have hzt : z ∈ Φ.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hz, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hz0 : 0 < z 0 := by
    have : z 0 = ε / 2 := by simp [hz, hx0]
    rw [this]
    exact half_pos hε
  have hO : IsOpen (Φ.target ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y 0}) :=
    Φ.open_target.inter (isOpen_lt continuous_const (by fun_prop))
  refine ⟨Φ.symm z, _root_.mem_interior.2
    ⟨Φ.symm '' (Φ.target ∩ {y : EuclideanSpace ℝ (Fin n) | 0 < y 0}), ?_, ?_,
      ⟨z, ⟨hzt, hz0⟩, rfl⟩⟩⟩
  · rintro _ ⟨y, ⟨hyt, hy0⟩, rfl⟩
    have hy' : y ∈ Φ '' (Φ.source ∩ S) := by
      rw [hΦ]
      exact ⟨hyt, fun i hi => absurd i.isLt (not_lt.2 hi), le_of_lt hy0⟩
    obtain ⟨y', ⟨hy's, hy'S⟩, rfl⟩ := hy'
    rwa [Φ.left_inv hy's]
  · exact Φ.symm.isOpen_image_of_subset_source hO Set.inter_subset_left

/-- A subset of the plane `x₂ = 0` of `ℝ³` has empty interior. -/
theorem interior_eq_empty_of_forall_apply_two_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ x ∈ S, x 2 = 0) : interior S = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hz : x + EuclideanSpace.single (2 : Fin 3) (ε / 2) ∈ interior S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 := hS _ (interior_subset hz)
  have h2 := hS _ (interior_subset hx)
  simp [h2] at h1
  linarith

/-- An edge point of a surface in a 3-dimensional space is not the only one: a chart of type (γ)
at a point `x` of the set `S` is a chart of type (γ) at a further point of `S`, on the edge of
the half-plane. -/
theorem HasInteriorBoundaryChartAt.exists_ne_hasInteriorBoundaryChartAt {S : Set M} {x : M}
    (h : HasInteriorBoundaryChartAt 3 2 S x) (hx : x ∈ S) :
    ∃ q ∈ S, q ≠ x ∧ HasInteriorBoundaryChartAt 3 2 S q := by
  obtain ⟨hk, Φ, hxs, hx0, hΦ⟩ := h
  have hxT : Φ x ∈ coordPlane 3 2 ∧ 0 ≤ Φ x 0 :=
    (mem_iff_of_image_source_inter_eq Φ hΦ hxs).1 hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hxs)
  set z : EuclideanSpace ℝ (Fin 3) := Φ x + EuclideanSpace.single (1 : Fin 3) (ε / 2) with hz
  have hzt : z ∈ Φ.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hz, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hz0 : z 0 = 0 := by
    simp [hz, hx0]
  have hz1 : z 1 = Φ x 1 + ε / 2 := by
    simp [hz]
  have hzP : z ∈ coordPlane 3 2 := by
    intro i hi
    have hi2 : i = 2 := by
      ext
      have := i.2
      simp only [Fin.val_two]
      omega
    rw [hi2]
    have := hxT.1 2 le_rfl
    simp [hz, this]
  have hq : Φ (Φ.symm z) = z := Φ.right_inv hzt
  have hqs : Φ.symm z ∈ Φ.source := Φ.map_target hzt
  refine ⟨Φ.symm z, ?_, ?_, hk, Φ, hqs, by rw [hq, hz0], hΦ⟩
  · rw [mem_iff_of_image_source_inter_eq Φ hΦ hqs, hq]
    exact ⟨hzP, hz0.ge⟩
  · intro hne
    have h1 : z 1 = Φ x 1 := by rw [← hq, hne]
    rw [hz1] at h1
    linarith

end TopManifold

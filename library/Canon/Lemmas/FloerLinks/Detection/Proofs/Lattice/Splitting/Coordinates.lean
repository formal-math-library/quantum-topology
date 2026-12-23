/-
Lemmas only: the cubes of a refined lattice in space.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineRegular
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position
import Canon.Lemmas.FloerLinks.Detection.Sampling.BadVertex

/-!
# The refined lattice in space

The coordinates of the lattice of mesh `1 / N` carry the closed cube of an octant to its box.
After refining `M` times the centre of a cube is strictly inside its coarse cube, so it is in the
open region of that cube, and a fine vertex and the centres of its cubes are in the boxes of the
coarse octants over its octants.

## Main results

* `FloerLinks.Lattice.latticeSpace_mem_octantBox_iff`: boxes in coordinates.
* `FloerLinks.Lattice.point_mem_closedCube_octantCube`: centres in the coarse boxes.
* `FloerLinks.Lattice.latticeSpace_point_mem_openRegion`: centres in the open region.
-/

noncomputable section

open Set Grid.Cubical
open FloerLinks.Sampling (point vertexVector)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ}

/-- The point of space with given coordinates in the lattice of mesh `1 / N`. -/
def latticeSpace (N : ℕ) (x : ℝ × ℝ × ℝ) : Space :=
  !₂[x.2.1 / N, x.1 / N, x.2.2 / N]

/-- A coordinate of a point given in the lattice. -/
theorem latticeSpace_apply (x : ℝ × ℝ × ℝ) (q : Plane) :
    latticeSpace N x (axisIndex q) = pointCoord q x / N := by
  cases q <;> simp [latticeSpace, axisIndex, pointCoord]

/-- Lattice coordinates invert. -/
theorem latticeCoords_latticeSpace (hN : 0 < N) (x : ℝ × ℝ × ℝ) :
    latticeCoords N (latticeSpace N x) = x := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp [latticeCoords, latticeSpace, div_mul_cancel₀ _ h]

/-- Points given in the lattice depend smoothly on the coordinates. -/
theorem contDiff_latticeSpace : ContDiff ℝ ∞ (latticeSpace N) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [latticeSpace] <;> fun_prop

/-- The box of an octant is its closed cube. -/
theorem latticeSpace_mem_octantBox_iff (hN : 0 < N) {x : ℝ × ℝ × ℝ} {v : Vertex} {o : Octant} :
    latticeSpace N x ∈ octantBox N v o ↔ x ∈ closedCube (octantCube v o) := by
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [octantBox, closedCube, mem_ofPred_eq, latticeSpace_apply, div_mul_cancel₀ _ h,
    normalCoord_octantCube]
  refine forall_congr' fun q => ?_
  cases o.side q <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Icc] <;> push_cast <;>
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The lattice positions of the fine vertices are in mesh `1 / M`. -/
theorem pointCoord_smul_vertexVector (v : Vertex) (q : Plane) :
    pointCoord q ((M : ℝ)⁻¹ • vertexVector v) = normalCoord q v / M := by
  cases q <;> simp [pointCoord, vertexVector, normalCoord, div_eq_inv_mul]

/-- The centre of a fine cube in coordinates. -/
theorem pointCoord_point (c : Vertex) (q : Plane) :
    pointCoord q (point (M : ℝ)⁻¹ c) = (normalCoord q c + 1 / 2) / M := by
  cases q <;> simp [pointCoord, point, centre, normalCoord, div_eq_inv_mul]

/-- The coordinates of a coarse cube. -/
theorem normalCoord_coarseCube (c : Vertex) (q : Plane) :
    normalCoord q (coarseCube M c) = normalCoord q c / M := by
  cases q <;> rfl

/-- The centre of a fine cube is strictly inside its coarse cube. -/
theorem lt_pointCoord_point (hM : 0 < M) (c : Vertex) (q : Plane) :
    (normalCoord q (coarseCube M c) : ℝ) < pointCoord q (point (M : ℝ)⁻¹ c) ∧
      pointCoord q (point (M : ℝ)⁻¹ c) < normalCoord q (coarseCube M c) + 1 := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  rw [pointCoord_point, normalCoord_coarseCube, lt_div_iff₀ (by exact_mod_cast hM),
    div_lt_iff₀ (by exact_mod_cast hM)]
  set a := normalCoord q c
  have h₁ : (M : ℤ) * (a / M) ≤ a := Int.mul_ediv_self_le hM'.ne'
  have h₂ : a + 1 ≤ (M : ℤ) * (a / M) + M := Int.lt_mul_ediv_self_add hM'
  have h₁' : ((M : ℝ)) * ((a / M : ℤ) : ℝ) ≤ a := by exact_mod_cast h₁
  have h₂' : (a : ℝ) + 1 ≤ (M : ℝ) * ((a / M : ℤ) : ℝ) + M := by exact_mod_cast h₂
  constructor <;> nlinarith

/-- The centre of a fine cube is in its coarse cube only. -/
theorem eq_coarseCube_of_point_mem (hM : 0 < M) {c C : Vertex}
    (h : point (M : ℝ)⁻¹ c ∈ closedCube C) : C = coarseCube M c :=
  ext_normalCoord fun q => by
    obtain ⟨h₁, h₂⟩ := h q
    obtain ⟨k₁, k₂⟩ := lt_pointCoord_point hM c q
    have a : (normalCoord q C : ℝ) < normalCoord q (coarseCube M c) + 1 := by linarith
    have b : (normalCoord q (coarseCube M c) : ℝ) < normalCoord q C + 1 := by linarith
    exact le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast a))
      (Int.lt_add_one_iff.1 (by exact_mod_cast b))

/-- The centre of a fine cube is in its coarse cube. -/
theorem point_mem_closedCube (hM : 0 < M) (c : Vertex) :
    point (M : ℝ)⁻¹ c ∈ closedCube (coarseCube M c) :=
  fun q => ⟨(lt_pointCoord_point hM c q).1.le, (lt_pointCoord_point hM c q).2.le⟩

/-- The centre of a cube at a fine vertex is in the box of the coarse octant over it. -/
theorem point_mem_closedCube_octantCube (hM : 0 < M) (v : Vertex) (o : Octant) :
    point (M : ℝ)⁻¹ (octantCube v o) ∈
      closedCube (octantCube (coarseCube M v) (coarseOctant M v o)) :=
  coarseCube_octantCube hM ▸ point_mem_closedCube hM _

/-- A corner of a fine cube is in its coarse cube. -/
theorem vertexVector_mem_closedCube (hM : 0 < M) (v : Vertex) (o : Octant) :
    (M : ℝ)⁻¹ • vertexVector v ∈
      closedCube (octantCube (coarseCube M v) (coarseOctant M v o)) := fun q => by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  rw [← coarseCube_octantCube hM, normalCoord_coarseCube, normalCoord_octantCube,
    pointCoord_smul_vertexVector, le_div_iff₀ (by exact_mod_cast hM),
    div_le_iff₀ (by exact_mod_cast hM)]
  set a := normalCoord q v
  have key : ∀ d : ℤ, 0 ≤ d → d ≤ 1 →
      (M : ℤ) * ((a - d) / M) ≤ a ∧ a ≤ (M : ℤ) * ((a - d) / M) + M := fun d h₀ h₁ => by
    have := Int.mul_ediv_self_le (x := a - d) hM'.ne'
    have := Int.lt_mul_ediv_self_add (x := a - d) hM'
    constructor <;> linarith
  obtain ⟨k₁, k₂⟩ := key (if o.side q then 0 else 1) (by split <;> norm_num) (by split <;> norm_num)
  have k₁' : (M : ℝ) * (((a - if o.side q then 0 else 1) / M : ℤ) : ℝ) ≤ a := by exact_mod_cast k₁
  have k₂' : (a : ℝ) ≤ (M : ℝ) * (((a - if o.side q then 0 else 1) / M : ℤ) : ℝ) + M := by
    exact_mod_cast k₂
  constructor <;> linarith

/-- **Centres over a region lie in its open part.** -/
theorem latticeSpace_point_mem_openRegion (hN : 0 < N) (hM : 0 < M) {sheets : Set Square}
    {c₀ c : Vertex} (hc : SameRegion sheets c₀ (coarseCube M c)) :
    latticeSpace N (point (M : ℝ)⁻¹ c) ∈ openRegion N sheets c₀ := by
  intro v o h
  have e := eq_coarseCube_of_point_mem hM ((latticeSpace_mem_octantBox_iff hN).1 h)
  refine ⟨e ▸ hc, fun o' h' => ?_⟩
  rw [octantCube_injective v (e.trans
    (eq_coarseCube_of_point_mem hM ((latticeSpace_mem_octantBox_iff hN).1 h')).symm)]
  exact .refl

end FloerLinks.Lattice

end

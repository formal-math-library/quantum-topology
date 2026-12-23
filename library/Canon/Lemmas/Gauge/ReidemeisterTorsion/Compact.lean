/-
Compact groups of unitary matrices.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Compact groups of unitary matrices

The unitary group and the special unitary group are compact sets of matrices, and a set of
unitary matrices is compact exactly when it is closed.  The group of all invertible matrices of
positive size is not a group of unitary matrices.  A compact set of unitary matrices that is
closed under products and contains the identity matrix is a group.
-/

namespace Gauge

open scoped Matrix Matrix.Norms.L2Operator

/-- The unitary group is a closed set of matrices. -/
theorem isClosed_unitaryGroup (n : ℕ) :
    IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have h : (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
      {U | Uᴴ * U = 1} := by
    ext U
    exact Matrix.mem_unitaryGroup_iff'
  rw [h]
  exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)
    continuous_const

/-- The unitary group is a compact set of matrices: it is closed and the entries of a unitary
matrix have absolute value at most `1`. -/
theorem isCompact_unitaryGroup (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix
    (isClosed_unitaryGroup n) fun U hU i j => ?_
  rw [mem_closedBall_zero_iff]
  exact entry_norm_bound_of_unitary hU i j

/-- A set of unitary matrices is compact exactly when it is closed. -/
theorem isCompact_iff_isClosed_of_subset_unitaryGroup {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hS : S ⊆ (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ))) :
    IsCompact S ↔ IsClosed S :=
  ⟨fun h => h.isClosed, fun h => (isCompact_unitaryGroup n).of_isClosed_subset h hS⟩

/-- The special unitary group is a group of unitary matrices. -/
theorem specialUnitaryGroup_le_unitaryGroup (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ ≤ Matrix.unitaryGroup (Fin n) ℂ :=
  fun _ hU => (Matrix.mem_specialUnitaryGroup_iff.1 hU).1

/-- The special unitary group is a compact set of matrices. -/
theorem isCompact_specialUnitaryGroup (n : ℕ) :
    IsCompact (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  refine (isCompact_iff_isClosed_of_subset_unitaryGroup
    (specialUnitaryGroup_le_unitaryGroup n)).2 ?_
  have h : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ∩ {U | U.det = 1} := by
    ext U
    exact Matrix.mem_specialUnitaryGroup_iff
  rw [h]
  exact (isClosed_unitaryGroup n).inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- For `n ≥ 1` the group of all invertible matrices of size `n` is not a group of unitary
matrices: twice the identity matrix is invertible and not unitary. -/
theorem not_isUnit_submonoid_le_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsUnit.submonoid (Matrix (Fin n) (Fin n) ℂ) ≤ Matrix.unitaryGroup (Fin n) ℂ := by
  intro h
  have h2 : IsUnit ((2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.2 (pow_ne_zero _ two_ne_zero)
  have h3 := Matrix.mem_unitaryGroup_iff'.1 (h h2)
  have h4 := congrFun (congrFun h3 ⟨0, hn⟩) ⟨0, hn⟩
  simp [Matrix.mul_apply, Matrix.one_apply] at h4
  norm_num at h4

open Filter Topology in
/-- **A compact monoid of unitary matrices is a group.**  A compact set of unitary matrices that
contains the identity matrix and the products of its elements contains the inverse `aᴴ` of each
of its elements `a`: some powers `a ^ m`, `m ≥ 1`, tend to the identity matrix, and then the
powers `a ^ (m - 1)` tend to `aᴴ`. -/
theorem conjTranspose_mem_of_isCompact {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) {a : Matrix (Fin n) (Fin n) ℂ}
    (ha : a ∈ G) : aᴴ ∈ G := by
  have hU : ∀ {U : Matrix (Fin n) (Fin n) ℂ}, U ∈ G → Uᴴ * U = 1 := fun hU =>
    Matrix.mem_unitaryGroup_iff'.1 (hG hU)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := fun k : ℕ => a ^ (k + 1))
    fun k => pow_mem ha _
  have hlim' : Tendsto (fun i => a ^ (φ (i + 1) + 1)) atTop (𝓝 b) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim
  have hcont : Tendsto (fun i => aᴴ * ((a ^ (φ i + 1))ᴴ * a ^ (φ (i + 1) + 1))) atTop
      (𝓝 (aᴴ * (bᴴ * b))) :=
    (tendsto_const_nhds.mul ((continuous_id.matrix_conjTranspose.tendsto b).comp hlim |>.mul
      hlim'))
  rw [hU hb, mul_one] at hcont
  refine hc.isClosed.mem_of_tendsto hcont (Eventually.of_forall fun i => ?_)
  have hlt : φ i < φ (i + 1) := hφ (Nat.lt_succ_self i)
  obtain ⟨m, hm⟩ : ∃ m, φ (i + 1) + 1 = (φ i + 1) + (m + 1) := ⟨φ (i + 1) - φ i - 1, by omega⟩
  have e : a ^ (φ (i + 1) + 1) = a ^ (φ i + 1) * (a * a ^ m) := by
    rw [hm, pow_add, pow_succ' a m]
  have h1 : aᴴ * ((a ^ (φ i + 1))ᴴ * a ^ (φ (i + 1) + 1)) = a ^ m := by
    rw [e, ← mul_assoc (a ^ (φ i + 1))ᴴ, hU (pow_mem ha _), one_mul, ← mul_assoc, hU ha,
      one_mul]
  change aᴴ * ((a ^ (φ i + 1))ᴴ * a ^ (φ (i + 1) + 1)) ∈ G
  rw [h1]
  exact pow_mem ha m

end Gauge

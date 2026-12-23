/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.OrientationUnique

/-!
# The adjoint representation of the rotation group has no spinors

The half-turns about two perpendicular axes commute, but their lifts to the spinors of the space
anticommute.  So a representation in which two commuting elements act in this way has no
equivariant spinors, and the rotation group, acting on itself by conjugation, has no orientation in
any degree.

## Main results

* `FurtherNotions.Rotations.isEmpty_spinorModule_of_halfTurns`: the criterion.
* `FurtherNotions.Rotations.isEmpty_spinOrientation`: the rotation group.
-/

open Matrix KTheory

noncomputable section

namespace FurtherNotions.Rotations

section criterion

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- The Clifford multiplications by orthogonal vectors anticommute. -/
theorem clifford_mul_clifford_of_orthogonal (S : SpinorModule G V q) {v w : V}
    (h : q (v + w) = q v + q w) :
    S.clifford v * S.clifford w = -(S.clifford w * S.clifford v) := by
  have h1 := S.clifford_mul_self (v + w)
  rw [map_add, add_mul, mul_add, mul_add, S.clifford_mul_self, S.clifford_mul_self, h,
    Complex.ofReal_add, add_smul] at h1
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← sub_eq_zero.2 h1]
  abel

/-- **Half-turns do not lift.**  Let `a` and `b` commute, let `a` turn the plane of the orthogonal
vectors `x` and `y` by a half-turn and fix its orthogonal complement, and let `b` fix `x` and
reverse `y`.  Then the representation has no equivariant spinors. -/
theorem isEmpty_spinorModule_of_halfTurns {a b : G} (hab : Commute a b) {x y : V} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : q (x + y) = q x + q y)
    (ha : ∀ v, ∃ (r s : ℝ) (w : V), v = r • x + s • y + w ∧ a • v = -(r • x + s • y) + w ∧
      q (x + w) = q x + q w ∧ q (y + w) = q y + q w)
    (hbx : b • x = x) (hby : b • y = -y) : IsEmpty (SpinorModule G V q) := by
  refine ⟨fun S => ?_⟩
  have hc := clifford_mul_clifford_of_orthogonal S hxy
  have hx2 := S.clifford_mul_self x
  have hy2 := S.clifford_mul_self y
  have hB1 := S.rep_clifford b x
  have hB2 := S.rep_clifford b y
  rw [hbx] at hB1
  rw [hby, map_neg, neg_mul] at hB2
  have hAB : S.rep a * S.rep b = S.rep b * S.rep a := (hab.map S.rep).eq
  -- the lift of `a` is a multiple of the product of the two vectors
  obtain ⟨c, hr⟩ :=
    QuantisationTheory.SurfaceCorrespondence.exists_smul_one_of_commute_clifford S
      (X := S.clifford x * S.clifford y * S.rep a) fun v => by
    obtain ⟨r, s, w, hv, hav, hxw, hyw⟩ := ha v
    have h1 := clifford_mul_clifford_of_orthogonal S hxw
    have h2 := clifford_mul_clifford_of_orthogonal S hyw
    have h3 : S.clifford x * S.clifford y * S.clifford (a • v) =
        S.clifford v * (S.clifford x * S.clifford y) := by
      rw [hav, hv]
      simp only [map_add, map_neg, map_smul]
      generalize S.clifford x = X at *
      generalize S.clifford y = Y at *
      generalize S.clifford w = W at *
      have e1 : X * Y * X = -(X * (X * Y)) := by rw [mul_assoc, hc, mul_neg, neg_neg]
      have e2 : X * Y * Y = -(Y * (X * Y)) := by rw [← mul_assoc Y, ← neg_mul, ← hc]
      have e3 : X * Y * W = W * (X * Y) := by
        rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
      rw [mul_add, mul_neg, mul_add, mul_smul_comm, mul_smul_comm, e1, e2, e3, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_neg, smul_neg, neg_add, neg_neg, neg_neg]
    rw [Commute, SemiconjBy, mul_assoc, S.rep_clifford, ← mul_assoc, h3, mul_assoc]
  have hxy0 : S.clifford x * S.clifford y ≠ 0 := fun h => by
    have h1 : S.clifford x * (S.clifford x * S.clifford y) * S.clifford y = 0 := by
      rw [h, mul_zero, zero_mul]
    rw [← mul_assoc, hx2, mul_assoc, hy2, smul_mul_smul_comm, mul_one, smul_eq_zero] at h1
    have : Nonempty (Fin (2 ^ S.m)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
    have h2 := S.form_pos x hx
    have h3 := S.form_pos y hy
    rcases h1 with h1 | h1
    · exact (mul_pos h2 h3).ne' (by exact_mod_cast h1)
    · exact one_ne_zero h1
  -- but it anticommutes with the lift of `b`
  have h1 : S.rep b * (S.clifford x * S.clifford y * S.rep a) =
      -(S.clifford x * S.clifford y * S.rep a * S.rep b) := by
    rw [← mul_assoc, ← mul_assoc, hB1, mul_assoc (S.clifford x), hB2, mul_neg, neg_mul,
      ← mul_assoc, mul_assoc _ (S.rep b), ← hAB, ← mul_assoc]
  rw [hr, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, eq_neg_iff_add_eq_zero, ← add_smul,
    ← two_mul] at h1
  have hb : IsUnit (S.rep b) := (Group.isUnit b).map S.rep
  have ha' : IsUnit (S.rep a) := (Group.isUnit a).map S.rep
  have : Nonempty (Fin (2 ^ S.m)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hc := (smul_eq_zero.1 h1).resolve_right hb.ne_zero
  rw [(mul_eq_zero.1 hc).resolve_left two_ne_zero, zero_smul] at hr
  exact hxy0 (ha'.mul_left_eq_zero.1 hr)

end criterion

/-! ### The rotation group -/

open scoped Matrix.Norms.L2Operator

/-- The rotations of the space, as a group of unitary matrices. -/
def rotationGroup : Subgroup (unitaryGroup (Fin 3) ℂ) where
  toSubmonoid := ((specialOrthogonalGroup (Fin 3) ℝ).map
    (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)).comap
      (unitaryGroup (Fin 3) ℂ).subtype
  inv_mem' {U} := by
    rintro ⟨R, hR, hU⟩
    obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hR
    refine ⟨star R, mem_specialOrthogonalGroup_iff.2 ⟨Unitary.star_mem h1, ?_⟩, ?_⟩
    · rw [star_eq_conjTranspose, det_conjTranspose, h2, star_one]
    · rw [show (unitaryGroup (Fin 3) ℂ).subtype U⁻¹ = star ((unitaryGroup (Fin 3) ℂ).subtype U)
        from rfl, ← hU]
      ext i j
      simp

/-- The matrices of the rotations. -/
theorem matrixSubmonoid_rotationGroup : matrixSubmonoid rotationGroup =
    (specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) := by
  refine le_antisymm Submonoid.map_comap_le fun U hU =>
    ⟨⟨U, Gauge.map_specialOrthogonalGroup_three_le_unitaryGroup hU⟩, hU, rfl⟩

/-- The Lie algebra of the rotation group is the space of the infinitesimal rotations. -/
theorem mem_adjointSubspace_iff {A : MatrixConj rotationGroup} :
    A ∈ adjointSubspace rotationGroup ↔ ∃ x y z : ℝ, A.out = Gauge.so3Mat x y z := by
  rw [KTheory.Spinors.mem_adjointSubspace_iff, matrixSubmonoid_rotationGroup,
    Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists]
  rw [matrixSubmonoid_rotationGroup]
  exact Gauge.isCompact_map_specialOrthogonalGroup_three.isClosed

/-- The half-turn about an axis. -/
def halfTurn (i : Fin 3) : rotationGroup :=
  ⟨⟨diagonal fun j => if j = i then 1 else -1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]⟩,
    ⟨diagonal fun j => if j = i then 1 else -1, mem_specialOrthogonalGroup_iff.2
      ⟨(mem_orthogonalGroup_iff _ _).2 (by
        rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext j
        by_cases h : j = i <;> simp [h]), by
      rw [det_diagonal]
      fin_cases i <;> simp [Fin.prod_univ_three]⟩, by
      ext j k
      by_cases h : j = k
      · subst h
        by_cases h : j = i <;> simp [h]
      · simp [h]⟩⟩

/-- Two half-turns commute. -/
theorem commute_halfTurn (i j : Fin 3) : Commute (halfTurn i) (halfTurn j) :=
  Subtype.ext (Subtype.ext (by
    change diagonal _ * diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]))

variable {d : ℕ}

/-- An infinitesimal rotation with a vector of `ℝ^d`. -/
def rotationVector (x y z : ℝ) (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    ThomSpace rotationGroup d :=
  (⟨MatrixConj.mk (Gauge.so3Mat x y z), mem_adjointSubspace_iff.2 ⟨x, y, z, rfl⟩⟩, t)

/-- These are all vectors. -/
theorem exists_eq_rotationVector (v : ThomSpace rotationGroup d) :
    ∃ x y z t, v = rotationVector x y z t := by
  obtain ⟨x, y, z, h⟩ := mem_adjointSubspace_iff.1 v.1.2
  exact ⟨x, y, z, v.2, Prod.ext (Subtype.ext h) rfl⟩

/-- Their square length. -/
theorem thomForm_rotationVector (x y z : ℝ)
    (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    thomForm (rotationVector x y z t) =
      2 * (x ^ 2 + y ^ 2 + z ^ 2) + ‖WithTrivialAction.out t‖ ^ 2 := by
  change (∑ i, ∑ j, Complex.normSq (Gauge.so3Mat x y z i j)) + ‖WithTrivialAction.out t‖ ^ 2 = _
  simp [Fin.sum_univ_three, Gauge.so3Mat]
  ring

/-- Their sum. -/
theorem rotationVector_add (x y z x' y' z' : ℝ)
    (t t' : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    rotationVector x y z t + rotationVector x' y' z' t' =
      rotationVector (x + x') (y + y') (z + z') (t + t') := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change Gauge.so3Mat x y z + Gauge.so3Mat x' y' z' = Gauge.so3Mat _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat] <;> ring

/-- The half-turn about the third axis. -/
theorem halfTurn_two_smul (x y z : ℝ)
    (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    halfTurn 2 • rotationVector x y z t = rotationVector (-x) (-y) z t := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change diagonal _ * Gauge.so3Mat x y z * star (diagonal _) = Gauge.so3Mat _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat, star_eq_conjTranspose]

/-- The half-turn about the first axis. -/
theorem halfTurn_zero_smul (x y z : ℝ)
    (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    halfTurn 0 • rotationVector x y z t = rotationVector x (-y) (-z) t := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change diagonal _ * Gauge.so3Mat x y z * star (diagonal _) = Gauge.so3Mat _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat, star_eq_conjTranspose]

/-- A real multiple. -/
theorem smul_rotationVector (r x y z : ℝ)
    (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
    r • rotationVector x y z t = rotationVector (r * x) (r * y) (r * z) (r • t) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change r • Gauge.so3Mat x y z = Gauge.so3Mat _ _ _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gauge.so3Mat]

/-- **The adjoint representation of the rotation group is not spin**: in no degree does the rotation
group, acting on itself by conjugation, have an orientation. -/
theorem isEmpty_spinOrientation (d : ℕ) :
    IsEmpty (ConjugationTwisting.SpinOrientation rotationGroup d) := by
  have h0 : (0 : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))).out = 0 := rfl
  have hneg (x y z : ℝ) (t : WithTrivialAction rotationGroup (EuclideanSpace ℝ (Fin d))) :
      -rotationVector x y z t = rotationVector (-x) (-y) (-z) (-t) := by
    rw [← neg_one_smul ℝ, smul_rotationVector]
    simp only [neg_one_mul, neg_one_smul]
  have hne (i j : Fin 3) (x y : ℝ) (h : Gauge.so3Mat x y 0 i j ≠ 0) :
      rotationVector (d := d) x y 0 0 ≠ 0 := fun h' =>
    h (congrFun (congrFun (congrArg (fun v : ThomSpace rotationGroup d => v.1.out.out) h') i) j)
  refine ⟨fun S => (isEmpty_spinorModule_of_halfTurns (commute_halfTurn 2 0)
    (x := rotationVector 1 0 0 0) (y := rotationVector 0 1 0 0)
    (hne 2 1 1 0 (by simp [Gauge.so3Mat])) (hne 0 2 0 1 (by simp [Gauge.so3Mat]))
    ?_ (fun v => ?_) ?_ ?_).false S.lie⟩
  · simp [rotationVector_add, thomForm_rotationVector, h0]
    norm_num
  · obtain ⟨x, y, z, t, rfl⟩ := exists_eq_rotationVector v
    refine ⟨x, y, rotationVector 0 0 z t, ?_, ?_, ?_, ?_⟩
    · simp [smul_rotationVector, rotationVector_add]
    · simp [halfTurn_two_smul, smul_rotationVector, rotationVector_add, hneg]
    · simp [rotationVector_add, thomForm_rotationVector, h0]
      ring
    · simp [rotationVector_add, thomForm_rotationVector, h0]
      ring
  · rw [halfTurn_zero_smul, neg_zero]
  · rw [halfTurn_zero_smul, hneg, neg_zero, neg_zero]

end FurtherNotions.Rotations

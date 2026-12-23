/-
The topology of the groups of special unitary two-by-two matrices and of rotations of space.
-/
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The groups `SU(2)` and `SO(3)` as spaces

The embedding of the quaternions in the complex `2 × 2` matrices carries the sphere of unit
quaternions homeomorphically onto `SU(2)`; hence `SU(2)` is simply connected.

A unit quaternion `q` acts on the quaternions with zero real part by `v ↦ q v q̄`; its matrix is
a rotation, every rotation of space arises in this way, and two unit quaternions give the same
rotation exactly when they are equal or opposite.  Hence the group `SO(3)` is real projective
three-space, and is not simply connected.

## Main definitions

* `Gauge.sphereHomeomorphSpecialUnitaryGroup`: the homeomorphism from the unit quaternions to
  `SU(2)`.
* `Gauge.rotationMatrix`: the rotation matrix of a quaternion.

## Main results

* `Gauge.exists_toMatrix_eq_of_mem_specialUnitaryGroup`: every matrix of `SU(2)` is the matrix of
  a unit quaternion.
* `Gauge.simplyConnectedSpace_specialUnitaryGroup_two`: `SU(2)` is simply connected.
* `Gauge.rotationMatrix_eq_iff`: two unit quaternions have the same rotation matrix exactly when
  they are equal or opposite.
* `Gauge.exists_rotationMatrix_eq`: every special orthogonal `3 × 3` matrix is the rotation
  matrix of a unit quaternion.
* `Gauge.not_simplyConnectedSpace_map_specialOrthogonalGroup_three`: the group `SO(3)`, as a
  group of complex matrices, is not simply connected.
-/

open Matrix Metric
open scoped Quaternion Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- Every matrix of `SU(2)` is the matrix of a quaternion of norm one. -/
theorem exists_toMatrix_eq_of_mem_specialUnitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ Quaternion.toMatrix q = U := by
  obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 hU
  have hmul : U * star U = 1 := mem_unitaryGroup_iff.1 hu
  have hadj : star U = U.adjugate := by
    have h1 : U.adjugate * U = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
    calc star U = 1 * star U := (one_mul _).symm
      _ = U.adjugate * U * star U := by rw [h1]
      _ = U.adjugate := by rw [mul_assoc, hmul, mul_one]
  have h00 := congrFun (congrFun hadj 1) 1
  have h01 := congrFun (congrFun hadj 0) 1
  rw [Matrix.adjugate_fin_two] at h00 h01
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.star_def] at h00 h01
  -- `U 1 1 = conj (U 0 0)` and `U 1 0 = -conj (U 0 1)`
  have h11 : U 1 1 = (starRingEnd ℂ) (U 0 0) := by
    rw [← h00, Complex.conj_conj]
  have h10 : U 1 0 = -(starRingEnd ℂ) (U 0 1) := by
    have := congrArg (starRingEnd ℂ) h01
    rw [Complex.conj_conj] at this
    rw [this, map_neg]
  have hdet' : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by rw [← Matrix.det_fin_two, hdet]
  obtain ⟨q, hre, hi, hj, hk⟩ : ∃ q : ℍ[ℝ], q.re = (U 0 0).re ∧ q.imI = (U 0 0).im ∧
      q.imJ = (U 0 1).re ∧ q.imK = (U 0 1).im := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨q, ?_, ?_⟩
  · have hn : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_def', hre, hi, hj, hk]
      rw [h11, h10] at hdet'
      have h := congrArg Complex.re hdet'
      simp at h
      nlinarith [h]
    rw [← Real.sqrt_one, ← hn, Quaternion.normSq_eq_norm_mul_self,
      Real.sqrt_mul_self (norm_nonneg _)]
  · rw [Quaternion.toMatrix_apply, hre, hi, hj, hk]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp [h10]
      apply Complex.ext <;> simp
    · simp [h11]
      apply Complex.ext <;> simp

/-- The matrix of a unit quaternion, as a map from the sphere of unit quaternions to `SU(2)`. -/
def sphereToSpecialUnitaryGroup (q : sphere (0 : ℍ[ℝ]) 1) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Quaternion.toMatrix q, Quaternion.toMatrix_mem_specialUnitaryGroup (by simp)⟩

/-- The map from the unit quaternions to `SU(2)` is continuous. -/
theorem continuous_sphereToSpecialUnitaryGroup : Continuous sphereToSpecialUnitaryGroup :=
  (Quaternion.toMatrixCLM.continuous.comp continuous_subtype_val).subtype_mk _

/-- The map from the unit quaternions to `SU(2)` is a bijection. -/
theorem bijective_sphereToSpecialUnitaryGroup :
    Function.Bijective sphereToSpecialUnitaryGroup := by
  refine ⟨fun p q h => ?_, fun U => ?_⟩
  · exact Subtype.ext (Quaternion.toMatrix_injective (congrArg Subtype.val h))
  · obtain ⟨q, hq, hqU⟩ := exists_toMatrix_eq_of_mem_specialUnitaryGroup U.2
    exact ⟨⟨q, by simp [hq]⟩, Subtype.ext hqU⟩

/-- The group `SU(2)` is homeomorphic to the sphere of unit quaternions, by the map which sends
a unit quaternion to its matrix. -/
def sphereHomeomorphSpecialUnitaryGroup :
    sphere (0 : ℍ[ℝ]) 1 ≃ₜ specialUnitaryGroup (Fin 2) ℂ :=
  continuous_sphereToSpecialUnitaryGroup.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ bijective_sphereToSpecialUnitaryGroup)

/-- The group `SU(2)` is simply connected. -/
theorem simplyConnectedSpace_specialUnitaryGroup_two :
    SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
  haveI := Quaternion.simplyConnectedSpace_sphere
  sphereHomeomorphSpecialUnitaryGroup.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The rotation matrix of a quaternion `q`: the matrix, in the basis `i`, `j`, `k`, of the
map `v ↦ q v q̄` of the space of quaternions with zero real part. -/
def rotationMatrix (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- The rotation matrix of a product is the product of the rotation matrices. -/
theorem rotationMatrix_mul (p q : ℍ[ℝ]) :
    rotationMatrix (p * q) = rotationMatrix p * rotationMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- The rotation matrix of the conjugate quaternion is the transpose. -/
theorem rotationMatrix_star (q : ℍ[ℝ]) : rotationMatrix (star q) = (rotationMatrix q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [rotationMatrix]
    try ring

/-- The rotation matrix of a real quaternion is a multiple of the identity. -/
theorem rotationMatrix_coe (r : ℝ) :
    rotationMatrix (r : ℍ[ℝ]) = (r ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- The determinant of the rotation matrix. -/
theorem det_rotationMatrix (q : ℍ[ℝ]) : (rotationMatrix q).det = Quaternion.normSq q ^ 3 := by
  rw [Matrix.det_fin_three, Quaternion.normSq_def']
  simp [rotationMatrix]
  ring

/-- The rotation matrix of a unit quaternion is a special orthogonal matrix. -/
theorem rotationMatrix_mem_specialOrthogonalGroup {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    rotationMatrix q ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  refine mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩
  · rw [← rotationMatrix_star, ← rotationMatrix_mul, Quaternion.self_mul_star, hn,
      rotationMatrix_coe]
    simp
  · rw [det_rotationMatrix, hn, one_pow]

/-- A unit quaternion whose rotation matrix is the identity is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_rotationMatrix_eq_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1)
    (h : rotationMatrix q = 1) : q = 1 ∨ q = -1 := by
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
  rw [Quaternion.normSq_def'] at hn
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h22 := congrFun (congrFun h 2) 2
  simp [rotationMatrix] at h00 h11 h22
  have hi : q.imI = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hj : q.imJ = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hk : q.imK = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hre : q.re = 1 ∨ q.re = -1 := by
    have : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  rcases hre with h1 | h1
  · left
    apply Quaternion.ext <;> simp [h1, hi, hj, hk]
  · right
    apply Quaternion.ext <;> simp [h1, hi, hj, hk]

/-- Two unit quaternions have the same rotation matrix exactly when they are equal or
opposite. -/
theorem rotationMatrix_eq_iff {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    rotationMatrix p = rotationMatrix q ↔ q = p ∨ q = -p := by
  have hpn : Quaternion.normSq p = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hp, mul_one]
  constructor
  · intro h
    have h1 : rotationMatrix (star p * q) = 1 := by
      rw [rotationMatrix_mul, ← h, ← rotationMatrix_mul, Quaternion.star_mul_self, hpn,
        rotationMatrix_coe]
      simp
    have h2 : ‖star p * q‖ = 1 := by rw [norm_mul, norm_star, hp, hq, mul_one]
    have h3 : p * (star p * q) = q := by
      rw [← mul_assoc, Quaternion.self_mul_star, hpn]
      simp
    rcases eq_one_or_eq_neg_one_of_rotationMatrix_eq_one h2 h1 with h4 | h4
    · left
      rw [← h3, h4, mul_one]
    · right
      rw [← h3, h4, mul_neg, mul_one]
  · rintro (rfl | rfl)
    · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationMatrix]

/-- A quaternion with squared norm one has norm one. -/
theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  rw [← Real.sqrt_one, ← h, Quaternion.normSq_eq_norm_mul_self,
    Real.sqrt_mul_self (norm_nonneg _)]

/-- Every unit vector of space is the third column of the rotation matrix of a unit
quaternion. -/
theorem exists_rotationMatrix_col_two {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ rotationMatrix p 0 2 = x ∧ rotationMatrix p 1 2 = y ∧
      rotationMatrix p 2 2 = z := by
  by_cases hz : z = -1
  · have hx : x = 0 := by
      rw [hz] at h
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by
      rw [hz] at h
      nlinarith [sq_nonneg x, sq_nonneg y]
    obtain ⟨p, hre, hi, hj, hk⟩ : ∃ p : ℍ[ℝ], p.re = 0 ∧ p.imI = 1 ∧ p.imJ = 0 ∧ p.imK = 0 :=
      ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨p, norm_eq_one_of_normSq_eq_one ?_, ?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def', hre, hi, hj, hk]
      norm_num
    · simp [rotationMatrix, hre, hi, hj, hk, hx]
    · simp [rotationMatrix, hre, hi, hj, hk, hy]
    · simp [rotationMatrix, hre, hi, hj, hk, hz]
  · have hz1 : 0 < 1 + z := by
      have h1 : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
      rcases h1.lt_or_eq with h2 | h2
      · linarith
      · exact absurd h2.symm hz
    have hs2 : Real.sqrt (2 * (1 + z)) ^ 2 = 2 * (1 + z) := Real.sq_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt (2 * (1 + z)) := Real.sqrt_pos.2 (by linarith)
    generalize Real.sqrt (2 * (1 + z)) = s at hs2 hs0
    obtain ⟨p, hre, hi, hj, hk⟩ : ∃ p : ℍ[ℝ], p.re = 0 ∧ p.imI = x / s ∧ p.imJ = y / s ∧
        p.imK = (1 + z) / s := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
    have hs : s ≠ 0 := hs0.ne'
    refine ⟨p, norm_eq_one_of_normSq_eq_one ?_, ?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def', hre, hi, hj, hk]
      field_simp
      nlinarith
    · simp only [rotationMatrix, hre, hi, hj, hk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp
      linear_combination (-x) * hs2
    · simp only [rotationMatrix, hre, hi, hj, hk, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
      field_simp
      linear_combination (-y) * hs2
    · simp only [rotationMatrix, hre, hi, hj, hk, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      field_simp
      nlinarith

/-- A special orthogonal matrix which fixes the third basis vector is the rotation matrix of a
unit quaternion. -/
theorem exists_rotationMatrix_eq_of_col_two {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (h0 : R 0 2 = 0) (h1 : R 1 2 = 0)
    (h2 : R 2 2 = 1) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ rotationMatrix q = R := by
  obtain ⟨hO, hdet⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have hRRt : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  have e22 := congrFun (congrFun hRRt 2) 2
  have c00 := congrFun (congrFun hRtR 0) 0
  have c11 := congrFun (congrFun hRtR 1) 1
  have c01 := congrFun (congrFun hRtR 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq,
    h2] at e22 c00 c11
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at c01
  rw [Matrix.one_apply_ne (by decide)] at c01
  have h20 : R 2 0 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h21 : R 2 1 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  rw [Matrix.det_fin_three, h0, h1, h2, h20, h21] at hdet
  rw [h20] at c00 c01
  rw [h21] at c11 c01
  have h11 : R 1 1 = R 0 0 := by
    nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
  have h01 : R 0 1 = -R 1 0 := by
    nlinarith [sq_nonneg (R 0 0 - R 1 1), sq_nonneg (R 0 1 + R 1 0)]
  -- the angle of the rotation
  have hw : ‖(⟨R 0 0, R 1 0⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← Real.sqrt_one]
    congr 1
    nlinarith
  have hw0 : (⟨R 0 0, R 1 0⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  have hcos := Complex.cos_arg hw0
  have hsin := Complex.sin_arg (⟨R 0 0, R 1 0⟩ : ℂ)
  rw [hw, div_one] at hcos hsin
  generalize Complex.arg (⟨R 0 0, R 1 0⟩ : ℂ) = θ at hcos hsin
  replace hcos : Real.cos (2 * (θ / 2)) = R 0 0 := by
    rw [mul_div_cancel₀ θ two_ne_zero]
    exact hcos
  replace hsin : Real.sin (2 * (θ / 2)) = R 1 0 := by
    rw [mul_div_cancel₀ θ two_ne_zero]
    exact hsin
  rw [Real.cos_two_mul] at hcos
  rw [Real.sin_two_mul] at hsin
  have hc1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  generalize Real.cos (θ / 2) = c at hcos hsin hc1
  generalize Real.sin (θ / 2) = s at hcos hsin hc1
  obtain ⟨q, hre, hi, hj, hk⟩ : ∃ q : ℍ[ℝ], q.re = c ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = s :=
    ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨q, norm_eq_one_of_normSq_eq_one ?_, ?_⟩
  · rw [Quaternion.normSq_def', hre, hi, hj, hk]
    linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationMatrix, hre, hi, hj, hk]
    all_goals linarith

/-- Every special orthogonal `3 × 3` matrix is the rotation matrix of a unit quaternion. -/
theorem exists_rotationMatrix_eq {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ rotationMatrix q = R := by
  obtain ⟨hO, -⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have hRtR : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  have c22 := congrFun (congrFun hRtR 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
    Matrix.one_apply_eq] at c22
  obtain ⟨p, hp, hp0, hp1, hp2⟩ :=
    exists_rotationMatrix_col_two (x := R 0 2) (y := R 1 2) (z := R 2 2) (by linarith)
  have hps : ‖star p‖ = 1 := by rw [norm_star, hp]
  have hP := rotationMatrix_mem_specialOrthogonalGroup hp
  obtain ⟨hPO, -⟩ := mem_specialOrthogonalGroup_iff.1 hP
  have hPtP : (rotationMatrix p)ᵀ * rotationMatrix p = 1 :=
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hPO
  have hPPt : rotationMatrix p * (rotationMatrix p)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin 3) ℝ).1 hPO
  have hR' : rotationMatrix (star p) * R ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (rotationMatrix_mem_specialOrthogonalGroup hps) hR
  have key : ∀ i, (rotationMatrix (star p) * R) i 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
    intro i
    rw [← hPtP, rotationMatrix_star]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hp0, hp1, hp2]
  obtain ⟨q, hq, hqR⟩ := exists_rotationMatrix_eq_of_col_two hR'
    ((key 0).trans (Matrix.one_apply_ne (by decide)))
    ((key 1).trans (Matrix.one_apply_ne (by decide))) ((key 2).trans (Matrix.one_apply_eq 2))
  refine ⟨p * q, by rw [norm_mul, hp, hq, mul_one], ?_⟩
  rw [rotationMatrix_mul, hqR, rotationMatrix_star, ← Matrix.mul_assoc, hPPt, Matrix.one_mul]

/-- A Hausdorff space which is the image of the sphere of unit quaternions under a continuous
map whose fibres are the pairs of opposite points is not simply connected: it is real projective
three-space. -/
theorem not_simplyConnectedSpace_of_sphere_map {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {F : sphere (0 : ℍ[ℝ]) 1 → Y} (hF : Continuous F) (hsurj : Function.Surjective F)
    (hfib : ∀ p q, F p = F q ↔ q = p ∨ q = -p) : ¬ SimplyConnectedSpace Y := by
  intro hY
  let π : C(sphere (0 : ℍ[ℝ]) 1, Manifold3.SphereQuotient Quaternion.signSubgroup) :=
    ⟨Manifold3.SphereQuotient.mk Quaternion.signSubgroup,
      Manifold3.SphereQuotient.continuous_mk Quaternion.signSubgroup⟩
  have hπ : Topology.IsQuotientMap π :=
    Manifold3.SphereQuotient.isQuotientMap_mk Quaternion.signSubgroup
  have hfac : Function.FactorsThrough (⟨F, hF⟩ : C(sphere (0 : ℍ[ℝ]) 1, Y)) π := fun a b h =>
    (hfib a b).2 (Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.1 h)
  have hcomp : ∀ a, hπ.lift ⟨F, hF⟩ hfac (Manifold3.SphereQuotient.mk Quaternion.signSubgroup a)
      = F a := fun a => congrArg (fun k : C(sphere (0 : ℍ[ℝ]) 1, Y) => k a) (hπ.lift_comp _ hfac)
  have hbij : Function.Bijective (hπ.lift ⟨F, hF⟩ hfac) := by
    constructor
    · intro P Q h
      obtain ⟨a, rfl⟩ := Manifold3.SphereQuotient.mk_surjective _ P
      obtain ⟨b, rfl⟩ := Manifold3.SphereQuotient.mk_surjective _ Q
      rw [hcomp, hcomp] at h
      exact Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.2 ((hfib a b).1 h)
    · intro y
      obtain ⟨a, rfl⟩ := hsurj y
      exact ⟨_, hcomp a⟩
  have e : Manifold3.SphereQuotient Quaternion.signSubgroup ≃ₜ Y :=
    (hπ.lift ⟨F, hF⟩ hfac).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have h1 : SimplyConnectedSpace (Manifold3.SphereQuotient Quaternion.signSubgroup) :=
    e.toHomotopyEquiv.simplyConnectedSpace
  have h2 := (Manifold3.SphereQuotient.simplyConnectedSpace_iff Quaternion.signSubgroup).1 h1
  exact (Subgroup.nontrivial_iff_ne_bot _).1 Quaternion.nontrivial_signSubgroup h2

/-- The rotation matrix depends continuously on the quaternion. -/
theorem continuous_rotationMatrix : Continuous rotationMatrix := by
  have hr : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
  have hi : Continuous fun q : ℍ[ℝ] => q.imI := Quaternion.continuous_imI
  have hj : Continuous fun q : ℍ[ℝ] => q.imJ := Quaternion.continuous_imJ
  have hk : Continuous fun q : ℍ[ℝ] => q.imK := Quaternion.continuous_imK
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [rotationMatrix] <;> fun_prop

/-- The group `SO(3)` of rotations of space, as a group of complex matrices, is not simply
connected. -/
theorem not_simplyConnectedSpace_map_specialOrthogonalGroup_three :
    ¬ SimplyConnectedSpace ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine not_simplyConnectedSpace_of_sphere_map
    (F := fun q : sphere (0 : ℍ[ℝ]) 1 => ⟨Complex.ofRealHom.mapMatrix (rotationMatrix q),
      Submonoid.mem_map_of_mem _ (rotationMatrix_mem_specialOrthogonalGroup (by simp))⟩) ?_ ?_ ?_
  · exact ((continuous_rotationMatrix.comp continuous_subtype_val).matrix_map
      Complex.continuous_ofReal).subtype_mk _
  · rintro ⟨U, hU⟩
    obtain ⟨R, hR, rfl⟩ := Submonoid.mem_map.1 hU
    obtain ⟨q, hq, rfl⟩ := exists_rotationMatrix_eq hR
    exact ⟨⟨q, by simp [hq]⟩, rfl⟩
  · intro p q
    have h := rotationMatrix_eq_iff (p := (p : ℍ[ℝ])) (q := (q : ℍ[ℝ])) (by simp) (by simp)
    constructor
    · intro hpq
      have h0 : rotationMatrix p = rotationMatrix q :=
        Matrix.map_injective Complex.ofReal_injective (congrArg Subtype.val hpq)
      rcases h.1 h0 with h1 | h1
      · exact Or.inl (Subtype.ext h1)
      · exact Or.inr (Subtype.ext h1)
    · rintro (rfl | rfl)
      · rfl
      · exact Subtype.ext (congrArg (fun R : Matrix (Fin 3) (Fin 3) ℝ =>
          Complex.ofRealHom.mapMatrix R) (h.2 (Or.inr rfl)))

end Gauge

end

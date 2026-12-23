/-
The rotation group as a group of complex matrices.
-/
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.Su2Triple

/-!
# The rotation group `SO(3)` as a group of complex matrices

The rotation group is the image of the group of real special orthogonal `3 × 3` matrices in the
complex matrices.

* `Gauge.mem_map_specialOrthogonalGroup_three_iff`: its elements are the special unitary matrices
  with real entries.
* `Gauge.isCompact_map_specialOrthogonalGroup_three`: it is compact.
* `Gauge.mem_lieAlgebra_map_specialOrthogonalGroup_three_iff`: its Lie algebra consists of the
  real skew-symmetric matrices, the matrices `Gauge.so3Mat x y z`.
* `Gauge.so3Mat_commutator`: the commutator of these matrices is the cross product of the
  coordinates.
* `Gauge.exists_mul_ne_mul_lieAlgebra_map_specialOrthogonalGroup_three`,
  `Gauge.eq_bot_or_eq_of_ideal_lieAlgebra_map_specialOrthogonalGroup_three`: the Lie algebra is
  not abelian and has no ideals other than zero and itself.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Gauge

/-- A complex matrix is in the rotation group exactly when it is special unitary and has real
entries. -/
theorem mem_map_specialOrthogonalGroup_three_iff (U : Matrix (Fin 3) (Fin 3) ℂ) :
    U ∈ (specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) ↔
      U ∈ specialUnitaryGroup (Fin 3) ℂ ∧
        ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R.map Complex.ofRealHom = U := by
  have hstar : ∀ R : Matrix (Fin 3) (Fin 3) ℝ,
      star (R.map Complex.ofRealHom) = (star R).map Complex.ofRealHom := by
    intro R
    ext i j
    simp [Matrix.star_apply]
  have hinj : Function.Injective
      (fun R : Matrix (Fin 3) (Fin 3) ℝ => R.map Complex.ofRealHom) :=
    Matrix.map_injective Complex.ofReal_injective
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨hRu, hRd⟩ := mem_specialOrthogonalGroup_iff.mp hR
    have hRR : R * star R = 1 := mem_unitaryGroup_iff.mp hRu
    refine ⟨?_, R, rfl⟩
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · change R.map Complex.ofRealHom * star (R.map Complex.ofRealHom) = 1
      rw [hstar, ← Matrix.map_mul, hRR]
      simp
    · change (Complex.ofRealHom.mapMatrix R).det = 1
      rw [← RingHom.map_det, hRd, map_one]
  · rintro ⟨hU, R, rfl⟩
    refine ⟨R, ?_, rfl⟩
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hU
    change R ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [mem_specialOrthogonalGroup_iff]
    refine ⟨mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · apply hinj
      change (R * star R).map Complex.ofRealHom = (1 : Matrix (Fin 3) (Fin 3) ℝ).map _
      rw [Matrix.map_mul, ← hstar, hU.1]
      simp
    · have h := hU.2
      change (Complex.ofRealHom.mapMatrix R).det = 1 at h
      rw [← RingHom.map_det] at h
      exact Complex.ofReal_injective (by simpa using h)

/-- The matrices of the rotation group are unitary. -/
theorem map_specialOrthogonalGroup_three_le_unitaryGroup :
    (specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) ≤
      unitaryGroup (Fin 3) ℂ := fun U hU =>
  (mem_specialUnitaryGroup_iff.mp ((mem_map_specialOrthogonalGroup_three_iff U).mp hU).1).1

/-- The matrices of the rotation group are invertible. -/
theorem isUnit_of_mem_map_specialOrthogonalGroup_three {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ (specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) :
    IsUnit U :=
  isUnit_of_mem_unitaryGroup (map_specialOrthogonalGroup_three_le_unitaryGroup hU)

/-- The rotation group is compact. -/
theorem isCompact_map_specialOrthogonalGroup_three :
    IsCompact (((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) :
        Submonoid (Matrix (Fin 3) (Fin 3) ℂ)) : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hreal : ∀ U : Matrix (Fin 3) (Fin 3) ℂ,
      (∃ R : Matrix (Fin 3) (Fin 3) ℝ, R.map Complex.ofRealHom = U) ↔
        U.map (starRingEnd ℂ) = U := by
    intro U
    constructor
    · rintro ⟨R, rfl⟩
      ext i j
      simp
    · intro h
      refine ⟨U.map Complex.re, ?_⟩
      ext i j
      exact Complex.conj_eq_iff_re.mp (congrFun (congrFun h i) j)
  have hset : (((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) :
        Submonoid (Matrix (Fin 3) (Fin 3) ℂ)) : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      (specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) ∩
        {U | U.map (starRingEnd ℂ) = U} := by
    ext U
    rw [SetLike.mem_coe, mem_map_specialOrthogonalGroup_three_iff, hreal]
    rfl
  rw [hset]
  refine isCompact_specialUnitaryGroup.inter_right (isClosed_eq ?_ continuous_id)
  exact Continuous.matrix_map continuous_id Complex.continuous_conj

/-- The Lie algebra of the rotation group consists of the real skew-symmetric matrices. -/
theorem mem_lieAlgebra_map_specialOrthogonalGroup_three_iff (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) ↔
      ∃ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ = -R ∧ R.map Complex.ofRealHom = X := by
  constructor
  · intro hX
    have hSU : X ∈ lieAlgebra (specialUnitaryGroup (Fin 3) ℂ) :=
      fun t => ((mem_map_specialOrthogonalGroup_three_iff _).mp (hX t)).1
    have hskew := ((mem_lieAlgebra_specialUnitaryGroup_iff X).mp hSU).1
    have hreal : X.map (starRingEnd ℂ) = X := by
      apply map_conj_eq_self_of_forall_exp
      intro t
      obtain ⟨-, R, hR⟩ := (mem_map_specialOrthogonalGroup_three_iff _).mp (hX t)
      rw [← hR]
      ext i j
      simp
    have hre : ∀ i j, ((X i j).re : ℂ) = X i j := fun i j =>
      Complex.conj_eq_iff_re.mp (congrFun (congrFun hreal i) j)
    refine ⟨X.map Complex.re, ?_, ?_⟩
    · ext i j
      have h1 : star (X j i) = -X i j := congrFun (congrFun hskew i) j
      have h2 : star (X j i) = X j i := congrFun (congrFun hreal j) i
      rw [h2] at h1
      simp [h1]
    · ext i j
      exact hre i j
  · rintro ⟨R, hR, rfl⟩ t
    have hR' : ∀ i j, R j i = -R i j := fun i j => congrFun (congrFun hR i) j
    rw [mem_map_specialOrthogonalGroup_three_iff]
    refine ⟨(mem_lieAlgebra_specialUnitaryGroup_iff _).mpr ⟨?_, ?_⟩ t,
      NormedSpace.exp (t • R), ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, hR' i j]
    · have hdiag : ∀ i, R i i = 0 := fun i => by linarith [hR' i i]
      simp [Matrix.trace, hdiag]
    · have hcont : Continuous (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) :=
        Continuous.matrix_map continuous_id Complex.continuous_ofReal
      have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) hcont (t • R)
        ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin 3) (Fin 3) ℝ)).symm ▸
          edist_lt_top _ _)
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
      rw [h]
      congr 1
      ext i j
      simp

/-- The real skew-symmetric `3 × 3` matrix with coordinates `x`, `y`, `z`, as a complex matrix:
the infinitesimal rotation about the axis `(x, y, z)`. -/
def so3Mat (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -z, y; z, 0, -x; -y, x, 0]

/-- The Lie algebra of the rotation group consists of the matrices `so3Mat x y z`. -/
theorem mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) ↔
      ∃ x y z : ℝ, X = so3Mat x y z := by
  rw [mem_lieAlgebra_map_specialOrthogonalGroup_three_iff]
  constructor
  · rintro ⟨R, hR, rfl⟩
    have h : ∀ i j, R j i = -R i j := fun i j => congrFun (congrFun hR i) j
    have h00 : R 0 0 = 0 := by linarith [h 0 0]
    have h11 : R 1 1 = 0 := by linarith [h 1 1]
    have h22 : R 2 2 = 0 := by linarith [h 2 2]
    refine ⟨R 2 1, R 0 2, R 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3Mat, h00, h11, h22, h 1 0, h 0 2, h 2 1]
  · rintro ⟨x, y, z, rfl⟩
    refine ⟨!![0, -z, y; z, 0, -x; -y, x, 0], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [so3Mat]

/-- The commutator of two matrices `so3Mat` is the cross product of the coordinates. -/
theorem so3Mat_commutator (x y z u v w : ℝ) :
    so3Mat x y z * so3Mat u v w - so3Mat u v w * so3Mat x y z =
      so3Mat (1 * (y * w - z * v)) (1 * (z * u - x * w)) (1 * (x * v - y * u)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat] <;> ring

/-- The Lie algebra of the rotation group is not abelian. -/
theorem exists_mul_ne_mul_lieAlgebra_map_specialOrthogonalGroup_three :
    ∃ X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
      ∃ Y ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
        X * Y ≠ Y * X := by
  refine ⟨so3Mat 1 0 0, (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr
    ⟨1, 0, 0, rfl⟩, so3Mat 0 1 0, (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr
    ⟨0, 1, 0, rfl⟩, fun h => ?_⟩
  have h1 := so3Mat_commutator 1 0 0 0 1 0
  rw [h, sub_self] at h1
  have h2 := congrFun (congrFun h1 1) 0
  simp [so3Mat] at h2

/-- The Lie algebra of the rotation group has no ideals other than zero and itself. -/
theorem eq_bot_or_eq_of_ideal_lieAlgebra_map_specialOrthogonalGroup_three
    (I : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ))
    (hI : (I : Set (Matrix (Fin 3) (Fin 3) ℂ)) ⊆ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))
    (hid : ∀ X ∈ lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)),
      ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨ (I : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
      lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
  refine eq_bot_or_eq_of_ideal_of_cross _ so3Mat 1 one_ne_zero
    mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists ?_ so3Mat_commutator I hI hid
  intro x y z
  ext i j
  fin_cases i <;> fin_cases j <;> simp [so3Mat]

end Gauge

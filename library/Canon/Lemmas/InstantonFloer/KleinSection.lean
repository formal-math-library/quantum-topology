/-
Maps of the plane into the rotation group twisted by two half-turns about orthogonal axes.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.Quaternion.KleinTwist

/-!
# No equivariant map of the plane into the rotation group for two anticommuting half-turns

The half-turns `diag(1, -1, -1)` and `diag(-1, 1, -1)` about the first two coordinate axes
commute in `SO(3)`, but the unit quaternions `i` and `j` over them anticommute.  Hence no
continuous map `s` of the plane into `SO(3)` satisfies `s (x + 1, y) = diag(1, -1, -1) s (x, y)`
and `s (x, y + 1) = diag(-1, 1, -1) s (x, y)`: the flat `SO(3)` bundle over the two-torus whose
holonomies along the two circles are these half-turns has no section.  This is the bundle with
non-zero second Stiefel–Whitney class.

## Main definitions and results

* `InstantonFloer.colPair`: the first two columns of a rotation as imaginary quaternions, a pair
  of anticommuting square roots of `-1`.
* `InstantonFloer.not_exists_continuous_klein_equivariant`: there is no continuous map `s` of
  the plane into `SO(3)` with `s (x + 1, y) = a * s (x, y)` and `s (x, y + 1) = b * s (x, y)`,
  where `a = diag(1, -1, -1)` and `b = diag(-1, 1, -1)`.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace InstantonFloer

/-- The first two columns of a rotation, as imaginary quaternions. -/
def colPair (g : SO3) : ℍ[ℝ] × ℍ[ℝ] :=
  (⟨0, (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0, (g : Matrix (Fin 3) (Fin 3) ℝ) 1 0,
      (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0⟩,
    ⟨0, (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1, (g : Matrix (Fin 3) (Fin 3) ℝ) 1 1,
      (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1⟩)

/-- The columns of a rotation are orthonormal. -/
theorem sum_mul_col (g : SO3) (k l : Fin 3) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) 0 k * (g : Matrix (Fin 3) (Fin 3) ℝ) 0 l +
      (g : Matrix (Fin 3) (Fin 3) ℝ) 1 k * (g : Matrix (Fin 3) (Fin 3) ℝ) 1 l +
      (g : Matrix (Fin 3) (Fin 3) ℝ) 2 k * (g : Matrix (Fin 3) (Fin 3) ℝ) 2 l =
        if k = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.1
    (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1) k) l
  simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h

/-- An imaginary quaternion of norm one is a square root of `-1`. -/
theorem imaginary_mul_self {a b c : ℝ} (h : a * a + b * b + c * c = 1) :
    (⟨0, a, b, c⟩ : ℍ[ℝ]) * ⟨0, a, b, c⟩ = -1 := by
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> linarith

/-- Orthogonal imaginary quaternions anticommute. -/
theorem imaginary_mul_anticomm {a b c a' b' c' : ℝ} (h : a * a' + b * b' + c * c' = 0) :
    (⟨0, a, b, c⟩ : ℍ[ℝ]) * ⟨0, a', b', c'⟩ = -((⟨0, a', b', c'⟩ : ℍ[ℝ]) * ⟨0, a, b, c⟩) := by
  ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> linarith

/-- Conjugation by the quaternion `i` reverses the second and third imaginary coordinates. -/
theorem imI_conj_imaginary (a b c : ℝ) :
    (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, a, b, c⟩ * star (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = ⟨0, a, -b, -c⟩ := by
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]

/-- Conjugation by the quaternion `j` reverses the first and third imaginary coordinates. -/
theorem imJ_conj_imaginary (a b c : ℝ) :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, a, b, c⟩ * star (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = ⟨0, -a, b, -c⟩ := by
  ext <;> simp [QuaternionAlgebra.mk_mul_mk]

/-- The first two columns of a rotation are anticommuting square roots of `-1`. -/
theorem colPair_mem (g : SO3) : colPair g ∈ Quaternion.ImPairs := by
  have h00 := sum_mul_col g 0 0
  have h11 := sum_mul_col g 1 1
  have h01 := sum_mul_col g 0 1
  simp only [if_true, Fin.isValue, zero_ne_one, if_false] at h00 h11 h01
  exact ⟨imaginary_mul_self h00, imaginary_mul_self h11, imaginary_mul_anticomm h01⟩

/-- An imaginary quaternion as a combination of `i`, `j` and `k`. -/
theorem imaginary_eq_smul_add (a b c : ℝ) :
    (⟨0, a, b, c⟩ : ℍ[ℝ]) =
      a • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + b • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) + c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
  ext <;> simp

/-- An imaginary quaternion depends continuously on its three coordinates. -/
theorem continuous_imaginary {X : Type*} [TopologicalSpace X] {a b c : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    @Continuous X ℍ[ℝ] _ _ fun x => ⟨0, a x, b x, c x⟩ := by
  have key : ∀ e₁ e₂ e₃ : ℍ[ℝ], Continuous fun x => a x • e₁ + b x • e₂ + c x • e₃ :=
    fun _ _ _ => ((ha.smul continuous_const).add (hb.smul continuous_const)).add
      (hc.smul continuous_const)
  exact (key ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ⟨0, 0, 0, 1⟩).congr fun x =>
    (imaginary_eq_smul_add _ _ _).symm

/-- The first two columns depend continuously on the rotation. -/
theorem continuous_colPair : Continuous colPair := by
  have h : ∀ i j : Fin 3, Continuous fun g : SO3 => (g : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (continuous_imaginary (h 0 0) (h 1 0) (h 2 0)).prodMk
    (continuous_imaginary (h 0 1) (h 1 1) (h 2 1))

/-- Multiplying a rotation on the left by the half-turn about the first axis conjugates its
columns by the quaternion `i`. -/
theorem colPair_mul_of_eq_diagonal_fst {a : SO3}
    (ha : (a : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1]) (g : SO3) :
    colPair (a * g) = Quaternion.conjPair ⟨0, 1, 0, 0⟩ (colPair g) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (imI_conj_imaginary _ _ _).symm
    simp [colPair, ha, Matrix.diagonal_mul]
    rfl
  · refine Eq.trans ?_ (imI_conj_imaginary _ _ _).symm
    simp [colPair, ha, Matrix.diagonal_mul]
    rfl

/-- Multiplying a rotation on the left by the half-turn about the second axis conjugates its
columns by the quaternion `j`. -/
theorem colPair_mul_of_eq_diagonal_snd {b : SO3}
    (hb : (b : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1]) (g : SO3) :
    colPair (b * g) = Quaternion.conjPair ⟨0, 0, 1, 0⟩ (colPair g) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (imJ_conj_imaginary _ _ _).symm
    simp [colPair, hb, Matrix.diagonal_mul]
    rfl
  · refine Eq.trans ?_ (imJ_conj_imaginary _ _ _).symm
    simp [colPair, hb, Matrix.diagonal_mul]
    rfl

/-- A quaternion whose coordinates are `0` and `1`, with a single `1`, has norm one. -/
theorem norm_eq_one_of_coordinates (q : ℍ[ℝ])
    (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : ‖q‖ = 1 := by
  have h1 := Quaternion.normSq_eq_norm_mul_self q
  rw [Quaternion.normSq_def', h] at h1
  nlinarith [norm_nonneg q]

/-- The quaternion `i` as a unit quaternion. -/
def unitI : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨⟨0, 1, 0, 0⟩, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_coordinates _ (by norm_num))⟩

/-- The quaternion `j` as a unit quaternion. -/
def unitJ : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨⟨0, 0, 1, 0⟩, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_coordinates _ (by norm_num))⟩

/-- **The flat `SO(3)`-bundle over the two-torus with holonomy the Klein four-group has no
section.**  Let `a` and `b` be the half-turns `diag(1, -1, -1)` and `diag(-1, 1, -1)` of
three-space.  There is no continuous map `s` of the plane into the rotation group with
`s (x + 1, y) = a * s (x, y)` and `s (x, y + 1) = b * s (x, y)` for all `x` and `y`: a lift of
`s` to the unit quaternions would be multiplied by `± i` and by `± j` under the two translations,
and `i` and `j` do not commute. -/
theorem not_exists_continuous_klein_equivariant (a b : SO3)
    (ha : (a : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1])
    (hb : (b : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1]) :
    ¬ ∃ s : ℝ × ℝ → SO3, Continuous s ∧ (∀ x y, s (x + 1, y) = a * s (x, y)) ∧
      ∀ x y, s (x, y + 1) = b * s (x, y) := by
  rintro ⟨s, hs, hx, hy⟩
  refine Quaternion.not_exists_continuous_conjPair_twist (u := unitI) (v := unitJ)
    Quaternion.imI_mul_imJ ⟨fun q => colPair (s q), continuous_colPair.comp hs,
      fun q => colPair_mem _, fun x y => ?_, fun x y => ?_⟩
  · change colPair (s (x + 1, y)) = _
    rw [hx, colPair_mul_of_eq_diagonal_fst ha]
    rfl
  · change colPair (s (x, y + 1)) = _
    rw [hy, colPair_mul_of_eq_diagonal_snd hb]
    rfl

end InstantonFloer

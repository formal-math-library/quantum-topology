/-
Rotations of three-space about an axis.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.AbelianForm
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift

/-!
# Rotations about an axis

The rotation of the imaginary quaternions about a unit vector `a` by an angle `θ` is the conjugation
by a square root of the unit quaternion `cos θ + a * sin θ`.  Its matrix is a smooth function of the
axis and of the point `z` of the circle with the angle `θ`, although the square root is not.

## Main definitions

* `FurtherProofs.PropertyP.axisTurn z a`: the matrix of the rotation.

## Main results

* `FurtherProofs.PropertyP.axisTurn_sq`: the rotation as a conjugation.
* `FurtherProofs.PropertyP.sum_axisTurn`: the rows of the matrix.
-/

open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation about the unit vector `a` by the angle of `z`. -/
def axisTurn (z : ℂ) (a : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 + z.re) / 2) • 1 + (z.im / 2) • (pairTurn a 1 + pairTurn 1 a) +
    ((1 - z.re) / 2) • pairTurn a a

/-- The rotation is the conjugation by a unit quaternion. -/
theorem axisTurn_sq {a : ℍ[ℝ]} (ha : a * a = -1) (w : Circle) :
    axisTurn ((w ^ 2 : Circle) : ℂ) a = pairTurn (circleUnit ha w) (circleUnit ha w) := by
  have h0 : (1 + ((w ^ 2 : Circle) : ℂ).re) / 2 = (w : ℂ).re ^ 2 ∧
      ((w ^ 2 : Circle) : ℂ).im / 2 = (w : ℂ).re * (w : ℂ).im ∧
        (1 - ((w ^ 2 : Circle) : ℂ).re) / 2 = (w : ℂ).im ^ 2 := by
    have h := Circle.normSq_coe w
    rw [Complex.normSq_apply] at h
    simp only [sq, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have key (k : Fin 4) : matrixColumn (axisTurn ((w ^ 2 : Circle) : ℂ) a) k =
      matrixColumn (pairTurn (circleUnit ha w) (circleUnit ha w)) k := by
    have h1 (z : ℂ) : matrixColumn (axisTurn z a) k = ((1 + z.re) / 2) • matrixColumn 1 k +
        (z.im / 2) • (matrixColumn (pairTurn a 1) k + matrixColumn (pairTurn 1 a) k) +
          ((1 - z.re) / 2) • matrixColumn (pairTurn a a) k := by
      ext <;> simp [axisTurn]
    rw [h1, h0.1, h0.2.1, h0.2.2]
    simp only [matrixColumn_pairTurn, coe_circleUnit, one_mul, star_one, mul_one, star_add,
      Quaternion.star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  ext i k
  fin_cases i
  exacts [congrArg QuaternionAlgebra.re (key k), congrArg QuaternionAlgebra.imI (key k),
    congrArg QuaternionAlgebra.imJ (key k), congrArg QuaternionAlgebra.imK (key k)]

/-- Every rotation about the axis is the conjugation by a unit quaternion. -/
theorem axisTurn_exp {a : ℍ[ℝ]} (ha : a * a = -1) (θ : ℝ) : axisTurn (Circle.exp θ) a =
    pairTurn (circleUnit ha (Circle.exp (θ / 2))) (circleUnit ha (Circle.exp (θ / 2))) := by
  rw [← axisTurn_sq ha, sq, ← Circle.exp_add, add_halves]

/-- A rotation of four-space as a map of the quaternions. -/
theorem pairTurn_mulVec (u v x : ℍ[ℝ]) :
    pairTurn u v *ᵥ Quaternion.equivTuple ℝ x = Quaternion.equivTuple ℝ (u * x * star v) := by
  ext i
  fin_cases i <;>
    simp [pairTurn, leftMatrix, rightMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- The rotation fixes what commutes with the axis. -/
theorem axisTurn_mulVec {a x : ℍ[ℝ]} (ha : a * a = -1) (hx : a * x = x * a) (z : Circle) :
    axisTurn z a *ᵥ Quaternion.equivTuple ℝ x = Quaternion.equivTuple ℝ x := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have h : (circleUnit ha (Circle.exp (θ / 2)) : ℍ[ℝ]) * x =
      x * circleUnit ha (Circle.exp (θ / 2)) := by
    rw [coe_circleUnit, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, one_mul, mul_one, hx]
  rw [axisTurn_exp ha, pairTurn_mulVec, h, mul_assoc,
    (Unitary.mem_iff.1 (circleUnit ha (Circle.exp (θ / 2))).2).2, mul_one]

/-- The matrix of the rotation. -/
theorem axisTurn_eq (z : ℂ) {x : Fin 3 → ℝ} (hx : ∑ i, x i * x i = 1) :
    axisTurn z ⟨0, x 0, x 1, x 2⟩ = !![1, 0, 0, 0;
      0, z.re + (1 - z.re) * (x 0 * x 0), (1 - z.re) * (x 0 * x 1) - z.im * x 2,
        (1 - z.re) * (x 0 * x 2) + z.im * x 1;
      0, (1 - z.re) * (x 1 * x 0) + z.im * x 2, z.re + (1 - z.re) * (x 1 * x 1),
        (1 - z.re) * (x 1 * x 2) - z.im * x 0;
      0, (1 - z.re) * (x 2 * x 0) - z.im * x 1, (1 - z.re) * (x 2 * x 1) + z.im * x 0,
        z.re + (1 - z.re) * (x 2 * x 2)] := by
  rw [Fin.sum_univ_three] at hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisTurn, pairTurn, leftMatrix, rightMatrix, -mul_eq_mul_left_iff, -mul_eq_zero] <;>
    first
    | ring1
    | linear_combination ((1 - z.re) / 2) * hx
    | linear_combination (-(1 - z.re) / 2) * hx

/-- The rows of the matrix of the rotation. -/
theorem sum_axisTurn (z : ℂ) {x : Fin 3 → ℝ} (hx : ∑ i, x i * x i = 1) {V : Type*} [AddCommGroup V]
    [Module ℝ V] {v : Fin 3 → V} (hv : ∑ i, x i • v i = 0) (i : Fin 3) :
    axisTurn z ⟨0, x 0, x 1, x 2⟩ i.succ 0 = 0 ∧
      ∑ j : Fin 3, axisTurn z ⟨0, x 0, x 1, x 2⟩ i.succ j.succ * x j = x i ∧
        ∑ j : Fin 3, axisTurn z ⟨0, x 0, x 1, x 2⟩ i.succ j.succ • v j =
          z.re • v i + z.im • (x (i + 1) • v (i + 2) - x (i + 2) • v (i + 1)) := by
  rw [axisTurn_eq z hx]
  rw [Fin.sum_univ_three] at hx hv
  simp only [Fin.sum_univ_three]
  fin_cases i <;> refine ⟨rfl, ?_, ?_⟩ <;> simp
  · linear_combination (1 - z.re) * x 0 * hx
  · linear_combination (norm := module) ((1 - z.re) * x 0) • hv
  · linear_combination (1 - z.re) * x 1 * hx
  · linear_combination (norm := module) ((1 - z.re) * x 1) • hv
  · linear_combination (1 - z.re) * x 2 * hx
  · linear_combination (norm := module) ((1 - z.re) * x 2) • hv

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The rotation depends smoothly on the angle and the axis. -/
theorem contMDiff_axisTurn {z : M → ℂ} (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z) {a : M → ℍ[ℝ]}
    (ha : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a) (i j : Fin 4) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => axisTurn (z x) (a x) i j := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => (z x).re := Complex.reCLM.contDiff.comp_contMDiff hz
  have h2 : ContMDiff I 𝓘(ℝ) ∞ fun x => (z x).im := Complex.imCLM.contDiff.comp_contMDiff hz
  have h3 {u v : M → ℍ[ℝ]} (hu : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) :
      ContMDiff I 𝓘(ℝ) ∞ fun x => pairTurn (u x) (v x) i j :=
    fun x => contMDiffAt_pairTurn (hu x) (hv x) i j
  have h4 := (h3 ha (contMDiff_const (c := 1))).add (h3 (contMDiff_const (c := 1)) ha)
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => (1 + p.1) / 2 *
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j + p.2.1 / 2 * p.2.2.1 + (1 - p.1) / 2 * p.2.2.2 := by
    fun_prop
  exact h5.comp_contMDiff (h1.prodMk_space (h2.prodMk_space (h4.prodMk_space (h3 ha ha))))

end Smooth

end FurtherProofs.PropertyP

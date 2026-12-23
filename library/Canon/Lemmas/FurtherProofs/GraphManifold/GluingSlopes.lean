/-
The action of gluings of tori on slopes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes

/-!
# Slopes under gluings

The slope of the meridian of a solid torus, seen on the torus to which it is glued, is a rational
number or the fibre.  It is an integer if the meridian meets the fibre once.

## Main results

* `Gluing.smul_coe_eq_zero_iff`, `Gluing.smul_infty_eq_zero_iff`: the slope of the meridian.
* `Gluing.two_le_abs_iff`: the slopes of exceptional fibres.
* `Gluing.exists_smul_eq_zero`, `Gluing.exists_smul_eq`: gluings with given slopes.
-/

open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {A : Gluing}

/-- The entries of the matrix of a gluing have no common divisor. -/
theorem Gluing.det_eq (A : Gluing) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = -1 := by
  rw [← Matrix.det_fin_two, A.2]

/-- The real number `x` is the slope of the meridian of the solid torus. -/
theorem Gluing.smul_coe_eq_zero_iff {x : ℝ} :
    A.toGL • (x : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ↔ A.1 0 0 * x + A.1 1 0 = 0 := by
  have hd : (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 : ℝ) = -1 := mod_cast A.det_eq
  have h : A.toGL • (x : OnePoint ℝ) = if (A.1 0 1 : ℝ) * x + A.1 1 1 = 0 then ∞ else
      (((A.1 0 0 * x + A.1 1 0) / (A.1 0 1 * x + A.1 1 1) : ℝ) : OnePoint ℝ) :=
    OnePoint.smul_some_eq_ite
  rw [h]
  split_ifs with h0
  · simp only [OnePoint.infty_ne_coe, false_iff]
    intro h1
    have : (A.1 0 1 * (A.1 0 0 * x + A.1 1 0) - A.1 0 0 * (A.1 0 1 * x + A.1 1 1) : ℝ) = 1 := by
      linarith
    rw [h0, h1] at this
    simp at this
  · rw [OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left h0]

/-- The meridian of the solid torus is the fibre. -/
theorem Gluing.smul_infty_eq_zero_iff :
    A.toGL • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ↔ A.1 0 0 = 0 := by
  have hd := A.det_eq
  have h : A.toGL • (∞ : OnePoint ℝ) = if (A.1 0 1 : ℝ) = 0 then ∞ else
      ((A.1 0 0 / A.1 0 1 : ℝ) : OnePoint ℝ) := OnePoint.smul_infty_eq_ite _
  rw [h]
  split_ifs with h0
  · simp only [OnePoint.infty_ne_coe, false_iff]
    intro h1
    rw [h1, Int.cast_eq_zero.1 h0] at hd
    simp at hd
  · rw [OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left h0, Int.cast_eq_zero]

/-- The fibre winds around the core of the solid torus if the slope of the meridian is a number. -/
theorem Gluing.apply_ne_zero {x : ℝ} (h : A.toGL • (x : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ)) :
    A.1 0 0 ≠ 0 := fun h0 => OnePoint.infty_ne_coe x
  (smul_left_cancel A.toGL ((Gluing.smul_infty_eq_zero_iff.2 h0).trans h.symm))

/-- The fibre winds at least twice around the core of the solid torus exactly when the slope of the
meridian is a number that is no integer. -/
theorem Gluing.two_le_abs_iff {x : OnePoint ℝ} (h : A.toGL • x = ((0 : ℝ) : OnePoint ℝ)) :
    2 ≤ |A.1 0 0| ↔ x ≠ ∞ ∧ ∀ n : ℤ, x ≠ ((n : ℝ) : OnePoint ℝ) := by
  have hd := A.det_eq
  constructor
  · intro h2
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [Gluing.smul_infty_eq_zero_iff.1 h] at h2
      simp at h2
    · rintro n rfl
      rw [Gluing.smul_coe_eq_zero_iff] at h
      have h' : A.1 0 0 * n + A.1 1 0 = 0 := mod_cast h
      have h1 : A.1 0 0 ∣ 1 := ⟨-(A.1 1 1 + A.1 0 1 * n), by linear_combination hd + A.1 0 1 * h'⟩
      rw [Int.isUnit_iff_abs_eq.1 (isUnit_of_dvd_one h1)] at h2
      simp at h2
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    by_contra! h3
    have h0 := Gluing.apply_ne_zero h
    rw [Gluing.smul_coe_eq_zero_iff] at h
    have h4 : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
      rw [abs_lt] at h3
      omega
    rcases h4 with h4 | h4
    · refine h2 (-A.1 1 0) (congrArg _ ?_)
      rw [h4] at h
      push_cast at h ⊢
      linarith
    · refine h2 (A.1 1 0) (congrArg _ ?_)
      rw [h4] at h
      push_cast at h
      linarith

/-- Every rational number is the slope of the meridian of a solid torus. -/
theorem Gluing.exists_smul_eq_zero (q : ℚ) :
    ∃ A : Gluing, A.toGL • ((q : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  obtain ⟨u, v, h⟩ : IsCoprime q.num q.den := q.isCoprime_num_den
  refine ⟨⟨!![(q.den : ℤ), -u; -q.num, -v], ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination -h
  · rw [Gluing.smul_coe_eq_zero_iff]
    have h' : (q.den : ℝ) * q = q.num := mod_cast Rat.den_mul_eq_num q
    simp [h']

/-- If the fibre winds at least twice around the core of the solid torus, the slope of the meridian
is a rational number. -/
theorem Gluing.exists_rat_smul_eq_zero (hA : 2 ≤ |A.1 0 0|) :
    ∃ q : ℚ, A.toGL • ((q : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  refine ⟨-A.1 1 0 / A.1 0 0, Gluing.smul_coe_eq_zero_iff.2 ?_⟩
  have h : (A.1 0 0 : ℝ) ≠ 0 := by
    rw [Int.cast_ne_zero]
    rintro h0
    simp [h0] at hA
  push_cast
  rw [mul_div_cancel₀ _ h, neg_add_cancel]

/-- The fibres match, and the slopes change their signs. -/
theorem fibreGluing_smul (x : ℝ) :
    fibreGluing.toGL • (x : OnePoint ℝ) = ((-x : ℝ) : OnePoint ℝ) := by
  have h : fibreGluing.toGL • (x : OnePoint ℝ) = if ((0 : ℤ) : ℝ) * x + (1 : ℤ) = 0 then ∞ else
      (((((-1 : ℤ) : ℝ) * x + (0 : ℤ)) / (((0 : ℤ) : ℝ) * x + (1 : ℤ)) : ℝ) : OnePoint ℝ) :=
    OnePoint.smul_some_eq_ite
  rw [h]
  simp

/-- The action of gluings on slopes reverses products. -/
theorem Gluing.toGL_mul {B C D : Gluing} (h : A.1 * B.1 = C.1 * D.1) :
    B.toGL * A.toGL = D.toGL * C.toGL := by
  have h' : ∀ A B : Gluing, (B.toGL * A.toGL : Matrix (Fin 2) (Fin 2) ℝ) =
      (A.1 * B.1).transpose.map (Int.cast : ℤ → ℝ) := fun A B => by
    rw [Matrix.transpose_mul]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  refine Units.ext ((h' A B).trans ?_)
  rw [h]
  exact (h' C D).symm

/-- The inverse of the inverse gluing. -/
theorem Gluing.symm_symm (A : Gluing) : A.symm.symm = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Gluing.symm, Matrix.adjugate_fin_two]

/-- The inverse gluing acts on slopes by the inverse. -/
theorem Gluing.symm_smul_smul (A : Gluing) (x : OnePoint ℝ) : A.symm.toGL • A.toGL • x = x := by
  have hd : (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 : ℝ) = -1 := mod_cast A.det_eq
  have h : A.symm.toGL * A.toGL = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Gluing.toGL, Gluing.symm, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.adjugate_fin_two] <;> linarith
  rw [smul_smul, h, one_smul]

/-- There is a gluing that carries one given rational slope to another. -/
theorem Gluing.exists_smul_eq {B : Gluing} {x y : OnePoint ℝ}
    (hx : A.toGL • x = ((0 : ℝ) : OnePoint ℝ)) (hy : B.toGL • y = ((0 : ℝ) : OnePoint ℝ)) :
    ∃ G : Gluing, G.toGL • x = y := by
  refine ⟨⟨A.1 * fibreGluing.1 * B.symm.1, by simp [A.2, B.symm.2, fibreGluing.2]⟩,
    smul_left_cancel B.toGL ?_⟩
  rw [← mul_smul, Gluing.toGL_mul (C := A) (D := fibreGluing), mul_smul, hx, fibreGluing_smul,
    neg_zero, hy]
  have h : B.symm.1 * B.1 = 1 := by
    simp [Gluing.symm, Matrix.adjugate_mul, B.2]
  simp only [mul_assoc, h, mul_one]

end FurtherProofs.GraphManifold

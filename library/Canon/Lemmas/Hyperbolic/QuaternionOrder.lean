/-
A cocompact group of Möbius transformations: the congruence group of level 3 of the units of
norm 1 of an order of the rational quaternion algebra with `i² = -1` and `j² = 3`.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A cocompact arithmetic group of matrices of `SL(2, ℝ)`

The rational quaternion algebra with `i² = -1` and `j² = 3` is a division algebra, since the form
`x² + y² - 3 z² - 3 w²` has no rational zero, and it embeds into the real matrices of size 2 by
`i ↦ !![0, 1; -1, 0]` and `j ↦ !![√3, 0; 0, -√3]`. The quaternions with integral coordinates are
an order, and the elements of norm 1 of the order that are congruent to 1 modulo 3 are a
subgroup `gamma` of `SL(2, ℝ)`. This file shows that `gamma` is discrete, that its elements
other than 1 have a trace of absolute value at least 2 and are not `-1`, and, by Minkowski's
theorem on lattice points in convex bodies, that it is cocompact: every matrix of `SL(2, ℝ)` has
a left multiple by an element of `gamma` whose entries are bounded by a constant.

## Main definitions and results

* `Hyperbolic.QuaternionOrder.qmat`: the real matrix of a quaternion.
* `Hyperbolic.QuaternionOrder.order`: the order, a ring of real matrices.
* `Hyperbolic.QuaternionOrder.gamma`: the congruence group of level 3, a subgroup of `SL(2, ℝ)`.
* `Hyperbolic.QuaternionOrder.eq_zero_of_sq_add_sq_eq`: the norm form has no integral zero.
* `Hyperbolic.QuaternionOrder.exists_int_abs_le`: Minkowski's theorem for the order.
* `Hyperbolic.QuaternionOrder.exists_forall_exists_mem_gamma_abs_le`: `gamma` is cocompact.
* `Hyperbolic.QuaternionOrder.finite_setOf_mem_gamma`: `gamma` is discrete.
-/

open Matrix
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.QuaternionOrder

/-- The square of `√3` is 3. -/
theorem sqrt_three_mul_self : (√3 : ℝ) * √3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- The real matrix of the quaternion `x + y i + z j + w k` of the quaternion algebra with
`i² = -1` and `j² = 3`, for `i ↦ !![0, 1; -1, 0]` and `j ↦ !![√3, 0; 0, -√3]`. -/
def qmat (x y z w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x + z * √3, y - w * √3; -(y + w * √3), x - z * √3]

/-- The matrices of quaternions multiply as the quaternions do. -/
theorem qmat_mul (x y z w x' y' z' w' : ℝ) :
    qmat x y z w * qmat x' y' z' w' =
      qmat (x * x' - y * y' + 3 * z * z' + 3 * w * w')
        (x * y' + y * x' - 3 * z * w' + 3 * w * z')
        (x * z' + z * x' - y * w' + w * y') (x * w' + w * x' + y * z' - z * y') := by
  have h := sqrt_three_mul_self
  ext i j
  fin_cases i <;> fin_cases j
  · simp [qmat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (z * z' + w * w') * h
  · simp [qmat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (w * z' - z * w') * h
  · simp [qmat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (z * w' - w * z') * h
  · simp [qmat, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (z * z' + w * w') * h

/-- The matrix of a sum of quaternions. -/
theorem qmat_add (x y z w x' y' z' w' : ℝ) :
    qmat x y z w + qmat x' y' z' w' = qmat (x + x') (y + y') (z + z') (w + w') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- The matrix of the opposite of a quaternion. -/
theorem qmat_neg (x y z w : ℝ) : -qmat x y z w = qmat (-x) (-y) (-z) (-w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- The matrix of a real multiple of a quaternion. -/
theorem qmat_smul (c x y z w : ℝ) : c • qmat x y z w = qmat (c * x) (c * y) (c * z) (c * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- The matrix of the quaternion 0. -/
theorem qmat_zero : qmat 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat]

/-- The matrix of the quaternion 1. -/
theorem qmat_one : qmat 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat]

/-- The determinant of the matrix of a quaternion is its norm `x² + y² - 3 z² - 3 w²`. -/
theorem det_qmat (x y z w : ℝ) : (qmat x y z w).det = x ^ 2 + y ^ 2 - 3 * z ^ 2 - 3 * w ^ 2 := by
  have h := sqrt_three_mul_self
  rw [Matrix.det_fin_two]
  simp [qmat]
  linear_combination (-(z ^ 2) - w ^ 2) * h

/-- The adjugate of the matrix of a quaternion is the matrix of its conjugate. -/
theorem adjugate_qmat (x y z w : ℝ) : (qmat x y z w).adjugate = qmat x (-y) (-z) (-w) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- Modulo 3 a sum of two squares vanishes only if both terms do. -/
theorem zmod_three_sq_add_sq : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

/-- The form `x² + y² - 3 z² - 3 w²` has no integral zero other than `0`. -/
theorem eq_zero_of_sq_add_sq_eq (x y z w : ℤ) (h : x ^ 2 + y ^ 2 = 3 * (z ^ 2 + w ^ 2)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  induction hn : x.natAbs + y.natAbs + z.natAbs + w.natAbs using Nat.strong_induction_on
    generalizing x y z w with
  | _ n ih =>
    have h3 : ((x : ZMod 3)) ^ 2 + (y : ZMod 3) ^ 2 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod 3) h
      push_cast at this
      rw [this]
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30, zero_mul]
    obtain ⟨hx, hy⟩ := zmod_three_sq_add_sq _ _ h3
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).1 hy
    simp only [Nat.cast_ofNat] at h hn
    have h' : z ^ 2 + w ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linarith
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      have hz : z = 0 := by nlinarith [sq_nonneg z, sq_nonneg w]
      have hw : w = 0 := by nlinarith [sq_nonneg z, sq_nonneg w]
      simp [hz, hw]
    · have hlt : z.natAbs + w.natAbs + a.natAbs + b.natAbs < n := by
        rw [← hn]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ hlt z w a b h' rfl
      simp


/-- The order of the quaternions with integral coordinates, as a ring of real matrices. -/
def order : Subring (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {A | ∃ x y z w : ℤ, A = qmat x y z w}
  mul_mem' := by
    rintro _ _ ⟨x, y, z, w, rfl⟩ ⟨x', y', z', w', rfl⟩
    refine ⟨x * x' - y * y' + 3 * z * z' + 3 * w * w', x * y' + y * x' - 3 * z * w' + 3 * w * z',
      x * z' + z * x' - y * w' + w * y', x * w' + w * x' + y * z' - z * y', ?_⟩
    rw [qmat_mul]
    push_cast
    rfl
  one_mem' := ⟨1, 0, 0, 0, by simp [qmat_one]⟩
  add_mem' := by
    rintro _ _ ⟨x, y, z, w, rfl⟩ ⟨x', y', z', w', rfl⟩
    exact ⟨x + x', y + y', z + z', w + w', by rw [qmat_add]; push_cast; rfl⟩
  zero_mem' := ⟨0, 0, 0, 0, by simp [qmat_zero]⟩
  neg_mem' := by
    rintro _ ⟨x, y, z, w, rfl⟩
    exact ⟨-x, -y, -z, -w, by rw [qmat_neg]; push_cast; rfl⟩

/-- The order is stable under conjugation, the adjugate of matrices. -/
theorem adjugate_mem_order {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ order) :
    A.adjugate ∈ order := by
  obtain ⟨x, y, z, w, rfl⟩ := hA
  exact ⟨x, -y, -z, -w, by rw [adjugate_qmat]; push_cast; rfl⟩

/-- The order is stable under multiplication by integers. -/
theorem intCast_smul_mem_order (n : ℤ) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A ∈ order) :
    (n : ℝ) • A ∈ order := by
  obtain ⟨x, y, z, w, rfl⟩ := hA
  exact ⟨n * x, n * y, n * z, n * w, by rw [qmat_smul]; push_cast; rfl⟩

/-- The congruence group of level 3 of the group of the elements of norm 1 of the order. -/
def gamma : Subgroup SL(2, ℝ) where
  carrier := {g | ∃ D ∈ order, (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 + (3 : ℝ) • D}
  mul_mem' := by
    rintro g g' ⟨D, hD, hg⟩ ⟨D', hD', hg'⟩
    refine ⟨D + D' + (3 : ℝ) • (D * D'), ?_, ?_⟩
    · exact add_mem (add_mem hD hD') (by simpa using intCast_smul_mem_order 3 (mul_mem hD hD'))
    · rw [Matrix.SpecialLinearGroup.coe_mul, hg, hg']
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul]
      abel
  one_mem' := ⟨0, zero_mem _, by simp⟩
  inv_mem' := by
    rintro g ⟨D, hD, hg⟩
    refine ⟨D.adjugate, adjugate_mem_order hD, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv, hg, Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The elements of `gamma` are the matrices of determinant 1 of the quaternions
`(1 + 3 p) + 3 q i + 3 r j + 3 t k` with `p`, `q`, `r`, `t` integers. -/
theorem mem_gamma_iff {g : SL(2, ℝ)} :
    g ∈ gamma ↔ ∃ p q r t : ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ) = qmat (1 + 3 * p) (3 * q) (3 * r) (3 * t) := by
  have key : ∀ p q r t : ℝ, 1 + (3 : ℝ) • qmat p q r t = qmat (1 + 3 * p) (3 * q) (3 * r) (3 * t) := by
    intro p q r t
    rw [qmat_smul, ← qmat_one, qmat_add]
    simp
  constructor
  · rintro ⟨_, ⟨p, q, r, t, rfl⟩, hg⟩
    exact ⟨p, q, r, t, by rw [hg, key]⟩
  · rintro ⟨p, q, r, t, hg⟩
    exact ⟨_, ⟨p, q, r, t, rfl⟩, by rw [hg, key]⟩

/-- The matrix, in the coordinates `(x, y, z, w)` and the four entries of a matrix, of the linear
map `(x, y, z, w) ↦ qmat x y z w * h`. -/
def actMatrix (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![h 0 0, h 1 0, √3 * h 0 0, -(√3 * h 1 0);
     h 0 1, h 1 1, √3 * h 0 1, -(√3 * h 1 1);
     h 1 0, -h 0 0, -(√3 * h 1 0), -(√3 * h 0 0);
     h 1 1, -h 0 1, -(√3 * h 1 1), -(√3 * h 0 1)]

/-- The determinant of `actMatrix h` is `-12 (det h)²`. -/
theorem det_actMatrix (h : Matrix (Fin 2) (Fin 2) ℝ) : (actMatrix h).det = -12 * h.det ^ 2 := by
  have hs := sqrt_three_mul_self
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
  rw [Matrix.det_fin_two]
  simp [actMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, e12, e22, e32]
  linear_combination (-4 * (h 0 0 * h 1 1 - h 0 1 * h 1 0) ^ 2) * hs

/-- The matrix `actMatrix h` sends the coordinates of a quaternion to the entries of the product
of its matrix with `h`. -/
theorem actMatrix_mulVec (h : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 4 → ℝ) :
    (actMatrix h).mulVec v =
      ![(qmat (v 0) (v 1) (v 2) (v 3) * h) 0 0, (qmat (v 0) (v 1) (v 2) (v 3) * h) 0 1,
        (qmat (v 0) (v 1) (v 2) (v 3) * h) 1 0, (qmat (v 0) (v 1) (v 2) (v 3) * h) 1 1] := by
  ext k
  fin_cases k <;>
    simp [actMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, qmat, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring


open MeasureTheory in
/-- Minkowski's theorem for the order: for every real matrix `h` of determinant 1 there is a
non-zero quaternion with integral coordinates whose matrix, multiplied by `h`, has entries of
absolute value at most 2. -/
theorem exists_int_abs_le (h : Matrix (Fin 2) (Fin 2) ℝ) (hdet : h.det = 1) :
    ∃ x y z w : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
      ∀ i j, |(qmat x y z w * h) i j| ≤ 2 := by
  classical
  set b := Pi.basisFun ℝ (Fin 4) with hb
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have fund : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) (volume : Measure (Fin 4 → ℝ)) :=
    ZSpan.isAddFundamentalDomain b volume
  have hF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [hb, ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  set f : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.toLin' (actMatrix h) with hf
  have hdetf : LinearMap.det f = -12 := by
    rw [hf, LinearMap.det_toLin', det_actMatrix, hdet]
    norm_num
  set s : Set (Fin 4 → ℝ) := f ⁻¹' Set.Icc (fun _ => -2) (fun _ => 2) with hs
  have hvol : volume s = ENNReal.ofReal (64 / 3) := by
    rw [hs, Measure.addHaar_preimage_linearMap _ (by rw [hdetf]; norm_num), hdetf,
      Real.volume_Icc_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    norm_num
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) < volume s := by
    rw [hF, hvol, Module.finrank_fin_fun, one_mul]
    rw [show (2 : ENNReal) ^ 4 = ENNReal.ofReal 16 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (s := s) (fun v hv => by
      rw [hs, Set.mem_preimage, map_neg]
      rw [hs, Set.mem_preimage] at hv
      exact ⟨fun i => by have := hv.2 i; simp only [Pi.neg_apply]; linarith,
        fun i => by have := hv.1 i; simp only [Pi.neg_apply]; linarith⟩)
    ((convex_Icc _ _).linear_preimage f) hlt
  have hint : ∀ i, ∃ n : ℤ, (n : ℝ) = (x : Fin 4 → ℝ) i := by
    have hx := x.2
    have := (b.mem_span_iff_repr_mem ℤ (x : Fin 4 → ℝ)).1 hx
    intro i
    obtain ⟨n, hn⟩ := this i
    exact ⟨n, by simpa [hb] using hn⟩
  obtain ⟨n0, h0⟩ := hint 0
  obtain ⟨n1, h1⟩ := hint 1
  obtain ⟨n2, h2⟩ := hint 2
  obtain ⟨n3, h3⟩ := hint 3
  refine ⟨n0, n1, n2, n3, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    apply hx0
    ext i
    fin_cases i <;> simp [← h0, ← h1, ← h2, ← h3]
  · have hmem : f (x : Fin 4 → ℝ) ∈ Set.Icc (fun _ => (-2 : ℝ)) (fun _ => 2) := hxs
    rw [hf, Matrix.toLin'_apply, actMatrix_mulVec, ← h0, ← h1, ← h2, ← h3] at hmem
    intro i j
    rw [abs_le]
    fin_cases i <;> fin_cases j
    · exact ⟨by simpa using hmem.1 0, by simpa using hmem.2 0⟩
    · exact ⟨by simpa using hmem.1 1, by simpa using hmem.2 1⟩
    · exact ⟨by simpa using hmem.1 2, by simpa using hmem.2 2⟩
    · exact ⟨by simpa using hmem.1 3, by simpa using hmem.2 3⟩


/-- The norm form `x² + y² - 3 z² - 3 w²` of a quaternion with integral coordinates. -/
def intNorm (v : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  v.1 ^ 2 + v.2.1 ^ 2 - 3 * v.2.2.1 ^ 2 - 3 * v.2.2.2 ^ 2

/-- The matrix of a quaternion with integral coordinates. -/
def intMat (v : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  qmat v.1 v.2.1 v.2.2.1 v.2.2.2

/-- The determinant of the matrix of a quaternion with integral coordinates is its norm. -/
theorem det_intMat (v : ℤ × ℤ × ℤ × ℤ) : (intMat v).det = intNorm v := by
  rw [intMat, det_qmat, intNorm]
  push_cast
  rfl

/-- The matrix of a quaternion with integral coordinates is in the order. -/
theorem intMat_mem_order (v : ℤ × ℤ × ℤ × ℤ) : intMat v ∈ order :=
  ⟨_, _, _, _, rfl⟩

/-- The quaternions with integral coordinates and non-zero norm of absolute value at most 8 fall
into finitely many classes modulo 2520, each with one norm. -/
theorem exists_finite_reps :
    ∃ F : Set (ℤ × ℤ × ℤ × ℤ), F.Finite ∧ (∀ v ∈ F, intNorm v ≠ 0) ∧
      ∀ u : ℤ × ℤ × ℤ × ℤ, intNorm u ≠ 0 → |intNorm u| ≤ 8 →
        ∃ v ∈ F, intNorm v = intNorm u ∧ ∃ D ∈ order, intMat u = intMat v + (2520 : ℝ) • D := by
  classical
  set κ : ℤ × ℤ × ℤ × ℤ → (ZMod 2520 × ZMod 2520 × ZMod 2520 × ZMod 2520) × ℤ :=
    fun v => (((v.1 : ZMod 2520), (v.2.1 : ZMod 2520), (v.2.2.1 : ZMod 2520),
      (v.2.2.2 : ZMod 2520)), intNorm v) with hκ
  set A : Set (ℤ × ℤ × ℤ × ℤ) := {v | intNorm v ≠ 0 ∧ |intNorm v| ≤ 8} with hA
  have hfin : (κ '' A).Finite := by
    refine (Set.finite_univ.prod (Set.finite_Icc (-8 : ℤ) 8)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Set.mem_univ _, abs_le.1 hv.2⟩
  obtain ⟨F, hFA, hbij⟩ := Set.exists_subset_bijOn A κ
  refine ⟨F, ?_, fun v hv => (hFA hv).1, fun u hu0 hu8 => ?_⟩
  · exact Set.Finite.of_finite_image (by rw [hbij.image_eq]; exact hfin) hbij.injOn
  · have hu : κ u ∈ κ '' F := by
      rw [hbij.image_eq]
      exact ⟨u, ⟨hu0, hu8⟩, rfl⟩
    obtain ⟨v, hvF, hvu⟩ := hu
    have h1 : intNorm v = intNorm u := congrArg Prod.snd hvu
    have h2 := congrArg Prod.fst hvu
    simp only [hκ, Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3, e4⟩ := h2
    obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e1
    obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e2
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e3
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e4
    refine ⟨v, hvF, h1, intMat (a, b, c, d), intMat_mem_order _, ?_⟩
    have hu' : u = (v.1 + 2520 * a, v.2.1 + 2520 * b, v.2.2.1 + 2520 * c, v.2.2.2 + 2520 * d) := by
      push_cast at ha hb hc hd
      ext <;> simp <;> linarith
    rw [hu']
    simp only [intMat]
    rw [qmat_smul, qmat_add]
    push_cast
    rfl


/-- The group `gamma` is cocompact: there is a constant `C` such that every matrix of `SL(2, ℝ)`
has a left multiple by an element of `gamma` whose entries have absolute value at most `C`. -/
theorem exists_forall_exists_mem_gamma_abs_le :
    ∃ C : ℝ, ∀ h : SL(2, ℝ), ∃ g ∈ gamma,
      ∀ i j, |((g * h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ C := by
  obtain ⟨F, hFfin, hF0, hF⟩ := exists_finite_reps
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v ∈ F, ∀ i j, |intMat v i j| ≤ C := by
    obtain ⟨C, hC⟩ := (hFfin.image fun v => ∑ i, ∑ j, |intMat v i j|).bddAbove
    refine ⟨C, fun v hv i j => le_trans ?_ (hC ⟨v, hv, rfl⟩)⟩
    exact (Finset.single_le_sum (f := fun j => |intMat v i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |intMat v i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨4 * C, fun h => ?_⟩
  obtain ⟨x, y, z, w, hne, hle⟩ := exists_int_abs_le (h : Matrix (Fin 2) (Fin 2) ℝ) h.det_coe
  set u : ℤ × ℤ × ℤ × ℤ := (x, y, z, w) with hu
  have hAh : ∀ i j, |(intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 2 := hle
  have hdet : ((intNorm u : ℤ) : ℝ) = (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)).det := by
    rw [Matrix.det_mul, h.det_coe, mul_one, det_intMat]
  have hu0 : intNorm u ≠ 0 := by
    intro h0
    apply hne
    refine eq_zero_of_sq_add_sq_eq x y z w ?_
    simp only [intNorm, hu] at h0
    linarith
  have hu8 : |intNorm u| ≤ 8 := by
    have h8 : |((intNorm u : ℤ) : ℝ)| ≤ 8 := by
      rw [hdet, Matrix.det_fin_two]
      have h00 := abs_le.1 (hAh 0 0)
      have h01 := abs_le.1 (hAh 0 1)
      have h10 := abs_le.1 (hAh 1 0)
      have h11 := abs_le.1 (hAh 1 1)
      rw [abs_le]
      constructor <;> nlinarith
    exact_mod_cast h8
  obtain ⟨v, hvF, hvu, D, hD, huv⟩ := hF u hu0 hu8
  have hv0 : intNorm v ≠ 0 := hF0 v hvF
  obtain ⟨m, hm⟩ : intNorm v ∣ 840 := by
    have h2 : |intNorm v| ≤ 8 := hvu ▸ hu8
    generalize intNorm v = n at hv0 h2
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    interval_cases n <;> first | exact absurd rfl hv0 | decide
  have hvr : ((intNorm v : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hv0
  have hm' : ((intNorm v : ℤ) : ℝ) * (m : ℝ) = 840 := by exact_mod_cast hm.symm
  set B := intMat v with hB
  set D' : Matrix (Fin 2) (Fin 2) ℝ := (m : ℝ) • (B.adjugate * D) with hD'
  have hD'mem : D' ∈ order :=
    intCast_smul_mem_order m (mul_mem (adjugate_mem_order (intMat_mem_order v)) hD)
  set U : Matrix (Fin 2) (Fin 2) ℝ := 1 + (3 : ℝ) • D' with hU
  have hBU : B * U = intMat u := by
    rw [huv, hU, hD', mul_add, mul_one, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc,
      Matrix.mul_adjugate, det_intMat, Matrix.smul_mul, one_mul, smul_smul, smul_smul]
    congr 2
    linarith
  have hUdet : U.det = 1 := by
    have h1 := congrArg Matrix.det hBU
    rw [Matrix.det_mul, det_intMat, det_intMat, hvu] at h1
    have hur : ((intNorm u : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hu0
    exact mul_left_cancel₀ hur (h1.trans (mul_one _).symm)
  have hadj : ∀ i k, |B.adjugate i k| ≤ C := by
    intro i k
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases k <;> simp <;> exact hC v hvF _ _
  set g : SL(2, ℝ) := ⟨U, hUdet⟩ with hg
  refine ⟨g, ⟨D', hD'mem, rfl⟩, fun i j => ?_⟩
  have key : ((intNorm v : ℤ) : ℝ) • (U * (h : Matrix (Fin 2) (Fin 2) ℝ)) =
      B.adjugate * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [← hBU, ← mul_assoc, ← mul_assoc, Matrix.adjugate_mul, det_intMat, Matrix.smul_mul,
      Matrix.smul_mul, one_mul]
  have hentry : ((intNorm v : ℤ) : ℝ) * (U * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      B.adjugate i 0 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 0 j +
        B.adjugate i 1 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 1 j := by
    have h1 := congrFun (congrFun key i) j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := B.adjugate), Fin.sum_univ_two] at h1
    exact h1
  have hone : (1 : ℝ) ≤ |((intNorm v : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |intNorm v| := Int.one_le_abs hv0
    exact_mod_cast this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC v hvF 0 0)
  have hcoe : ((g * h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      U * (h : Matrix (Fin 2) (Fin 2) ℝ) := Matrix.SpecialLinearGroup.coe_mul g h
  rw [hcoe]
  have hprod : |((intNorm v : ℤ) : ℝ)| * |(U * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 4 * C := by
    rw [← abs_mul, hentry]
    calc |B.adjugate i 0 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 0 j +
          B.adjugate i 1 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 1 j|
        ≤ |B.adjugate i 0 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 0 j| +
          |B.adjugate i 1 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℝ)) 1 j| := abs_add_le _ _
      _ ≤ C * 2 + C * 2 := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hadj i 0) (hAh 0 j) (abs_nonneg _) hC0)
          (mul_le_mul (hadj i 1) (hAh 1 j) (abs_nonneg _) hC0)
      _ = 4 * C := by ring
  calc |(U * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j|
      = 1 * |(U * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j| := (one_mul _).symm
    _ ≤ |((intNorm v : ℤ) : ℝ)| * |(U * (h : Matrix (Fin 2) (Fin 2) ℝ)) i j| :=
        mul_le_mul_of_nonneg_right hone (abs_nonneg _)
    _ ≤ 4 * C := hprod


/-- The entries of a matrix of `SL(2, ℝ)` that is the matrix of a quaternion. -/
theorem apply_of_eq_qmat {g : SL(2, ℝ)} {x y z w : ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = qmat x y z w) :
    g 0 0 = x + z * √3 ∧ g 0 1 = y - w * √3 ∧ g 1 0 = -(y + w * √3) ∧ g 1 1 = x - z * √3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [qmat] using congrFun (congrFun hg 0) 0
  · simpa [qmat] using congrFun (congrFun hg 0) 1
  · simpa [qmat] using congrFun (congrFun hg 1) 0
  · simpa [qmat] using congrFun (congrFun hg 1) 1

/-- The trace of an element of `gamma` has absolute value at least 2. -/
theorem four_le_trace_sq_of_mem_gamma {g : SL(2, ℝ)} (hg : g ∈ gamma) :
    4 ≤ (g 0 0 + g 1 1) ^ 2 := by
  obtain ⟨p, q, r, t, hg⟩ := mem_gamma_iff.1 hg
  obtain ⟨h00, -, -, h11⟩ := apply_of_eq_qmat hg
  have htr : g 0 0 + g 1 1 = 2 * ((1 + 3 * p : ℤ) : ℝ) := by
    rw [h00, h11]
    push_cast
    ring
  rw [htr]
  have h1 : (1 : ℤ) ≤ (1 + 3 * p) ^ 2 := by
    rcases lt_trichotomy (1 + 3 * p) 0 with h | h | h
    · nlinarith
    · omega
    · nlinarith
  have h2 : (1 : ℝ) ≤ ((1 + 3 * p : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  nlinarith

/-- The matrix `-1` is not in `gamma`. -/
theorem neg_one_notMem_gamma : (-1 : SL(2, ℝ)) ∉ gamma := by
  intro hg
  obtain ⟨p, q, r, t, hg⟩ := mem_gamma_iff.1 hg
  obtain ⟨h00, -, -, h11⟩ := apply_of_eq_qmat hg
  have h1 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -1 := by simp
  have h2 : ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := by simp
  have h3 : ((3 * p : ℤ) : ℝ) = ((-2 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h4 : 3 * p = -2 := by exact_mod_cast h3
  omega

/-- The group `gamma` is discrete: for every bound, only finitely many of its elements move the
point `i` of the upper half-plane by less than the bound, as measured by their entries. -/
theorem finite_setOf_mem_gamma (B : ℝ) :
    {g : SL(2, ℝ) | g ∈ gamma ∧ (g 0 1 + g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2 ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge B
  set box : Set (ℤ × ℤ × ℤ × ℤ) :=
    Set.Icc (-(N + 2 : ℤ), -(N + 2 : ℤ), -(N + 2 : ℤ), -(N + 2 : ℤ))
      ((N + 2 : ℤ), (N + 2 : ℤ), (N + 2 : ℤ), (N + 2 : ℤ)) with hbox
  have hboxfin : box.Finite := Set.finite_Icc _ _
  set Fm : ℤ × ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun v => qmat (1 + 3 * v.1) (3 * v.2.1) (3 * v.2.2.1) (3 * v.2.2.2) with hFm
  refine Set.Finite.of_finite_image ((hboxfin.image Fm).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨g, ⟨hg, hgB⟩, rfl⟩
  obtain ⟨p, q, r, t, hgm⟩ := mem_gamma_iff.1 hg
  refine ⟨(p, q, r, t), ?_, hgm.symm⟩
  obtain ⟨h00, h01, h10, h11⟩ := apply_of_eq_qmat hgm
  have hs := sqrt_three_mul_self
  have e1 : (g 0 1 + g 1 0) ^ 2 + (g 1 1 - g 0 0) ^ 2 = 108 * ((t : ℝ) ^ 2 + (r : ℝ) ^ 2) := by
    rw [h00, h01, h10, h11]
    linear_combination (36 * (t : ℝ) ^ 2 + 36 * (r : ℝ) ^ 2) * hs
  have hdet : (1 + 3 * (p : ℝ)) ^ 2 + (3 * (q : ℝ)) ^ 2 - 3 * (3 * (r : ℝ)) ^ 2 -
      3 * (3 * (t : ℝ)) ^ 2 = 1 := by
    have h1 := g.det_coe
    rw [hgm, det_qmat] at h1
    exact h1
  have hN' : 108 * ((t : ℝ) ^ 2 + (r : ℝ) ^ 2) ≤ N := by
    rw [← e1]
    exact hgB.trans hN
  have i1 : 108 * (t ^ 2 + r ^ 2) ≤ (N : ℤ) := by exact_mod_cast hN'
  have i2 : (1 + 3 * p) ^ 2 + 9 * q ^ 2 = 1 + 27 * (r ^ 2 + t ^ 2) := by
    have h1 : (((1 + 3 * p) ^ 2 + 9 * q ^ 2 : ℤ) : ℝ) = ((1 + 27 * (r ^ 2 + t ^ 2) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1
  have ht1 := Int.le_self_sq t
  have ht2 := Int.le_self_sq (-t)
  have hr1 := Int.le_self_sq r
  have hr2 := Int.le_self_sq (-r)
  have hq1 := Int.le_self_sq q
  have hq2 := Int.le_self_sq (-q)
  have hp1 := Int.le_self_sq (1 + 3 * p)
  have hp2 := Int.le_self_sq (-(1 + 3 * p))
  rw [neg_sq] at ht2 hr2 hq2 hp2
  have ht0 := sq_nonneg t
  have hr0 := sq_nonneg r
  have hq0 := sq_nonneg q
  have hp0 := sq_nonneg (1 + 3 * p)
  simp only [hbox, Set.mem_Icc, Prod.mk_le_mk]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

end Hyperbolic.QuaternionOrder

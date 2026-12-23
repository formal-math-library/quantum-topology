/-
A cocompact group of Möbius transformations of hyperbolic 3-space: the congruence group of level 3
of the units of norm 1 of an order of a quaternion algebra over the Gaussian numbers.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.PicardAction
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# A cocompact arithmetic group of matrices of `SL(2, ℂ)`

The quaternion algebra over `ℚ(i)` with the generators `u`, `v`, where `u² = 2` and `v² = 2 + i`, is
a division algebra, since 2 is not a square modulo `2 + i`.  It embeds into the complex matrices of
size 2.  The quaternions with Gaussian integers as coordinates are an order, and the elements of
norm 1 of the order that are congruent to 1 modulo 3 are a subgroup `gamma` of `SL(2, ℂ)`.  This
file shows that `gamma` is discrete, that it has no elliptic element, and, by Minkowski's theorem on
lattice points in convex bodies, that it is cocompact: the translates of some closed ball cover
hyperbolic 3-space.

## Main definitions and results

* `Hyperbolic.GaussianQuaternion.qmat`: the complex matrix of a quaternion.
* `Hyperbolic.GaussianQuaternion.gamma`: the congruence group of level 3.
* `Hyperbolic.GaussianQuaternion.eq_zero_of_norm_eq`: the norm form has no zero.
* `Hyperbolic.GaussianQuaternion.discreteTopology_gamma`: `gamma` is discrete.
* `Hyperbolic.GaussianQuaternion.not_elliptic_of_mem_gamma`: `gamma` has no elliptic element.
* `Hyperbolic.GaussianQuaternion.exists_forall_exists_mem_gamma_dist_le`: `gamma` is cocompact.
-/

open Matrix Complex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.GaussianQuaternion

/-- The square of `√2` is 2, in the complex numbers. -/
theorem sqrt_two_mul_self : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The complex matrix of the quaternion `x + y u + (z + w u) v`, where `u² = 2`, `v² = 2 + i` and
`u v = - v u`. -/
def qmat (x y z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x + y * (√2 : ℝ), (2 + I) * (z + w * (√2 : ℝ)); z - w * (√2 : ℝ), x - y * (√2 : ℝ)]

/-- The matrices of quaternions multiply as the quaternions do. -/
theorem qmat_mul (x y z w x' y' z' w' : ℂ) :
    qmat x y z w * qmat x' y' z' w' =
      qmat (x * x' + 2 * (y * y') + (2 + I) * (z * z' - 2 * (w * w')))
        (x * y' + y * x' + (2 + I) * (w * z' - z * w'))
        (x * z' + 2 * (y * w') + z * x' - 2 * (w * y')) (x * w' + y * z' + w * x' - z * y') := by
  have h := sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, of_apply, cons_val_zero,
      cons_val_one, cons_val', cons_val_fin_one]
    linear_combination (y * y' - (2 + I) * (w * w')) * h
  · simp only [qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, of_apply,
      cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    linear_combination (2 + I) * (y * w' - w * y') * h
  · simp only [qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, of_apply,
      cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    linear_combination (y * w' - w * y') * h
  · simp only [qmat, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, of_apply,
      cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    linear_combination (y * y' - (2 + I) * (w * w')) * h

/-- The matrix of a sum of quaternions. -/
theorem qmat_add (x y z w x' y' z' w' : ℂ) :
    qmat x y z w + qmat x' y' z' w' = qmat (x + x') (y + y') (z + z') (w + w') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- The matrix of a multiple of a quaternion. -/
theorem qmat_smul (c x y z w : ℂ) : c • qmat x y z w = qmat (c * x) (c * y) (c * z) (c * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

/-- The matrix of the opposite of a quaternion. -/
theorem qmat_neg (x y z w : ℂ) : -qmat x y z w = qmat (-x) (-y) (-z) (-w) := by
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

/-- The determinant of the matrix of a quaternion is its norm. -/
theorem det_qmat (x y z w : ℂ) :
    (qmat x y z w).det = x ^ 2 - 2 * y ^ 2 - (2 + I) * (z ^ 2 - 2 * w ^ 2) := by
  have h := sqrt_two_mul_self
  rw [Matrix.det_fin_two]
  simp only [qmat, of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
  linear_combination (-(y ^ 2) + (2 + I) * w ^ 2) * h

/-- The adjugate of the matrix of a quaternion is the matrix of its conjugate. -/
theorem adjugate_qmat (x y z w : ℂ) : (qmat x y z w).adjugate = qmat x (-y) (-z) (-w) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat] <;> ring

open Picard

/-- The Gaussian prime `2 + i` of norm 5. -/
def pi5 : GaussianInt := ⟨2, 1⟩

/-- The Gaussian prime `2 + i` as a complex number. -/
theorem coe_pi5 : (pi5 : ℂ) = 2 + I := by
  rw [pi5, GaussianInt.toComplex_def']
  norm_num

/-- 2 is not a square modulo 5. -/
theorem zmod_five_sq : ∀ a b : ZMod 5, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 := by decide

/-- Modulo `2 + i` the form `x² - 2 y²` has no zero. -/
theorem exists_eq_mul_of_sq_eq {x y c : GaussianInt} (h : x ^ 2 - 2 * y ^ 2 = pi5 * c) :
    ∃ a b : GaussianInt, x = pi5 * a ∧ y = pi5 * b ∧ pi5 * (a ^ 2 - 2 * b ^ 2) = c := by
  have h0 : red5 pi5 = 0 := (red5_eq_zero_iff _).2 dvd_rfl
  have h1 := congrArg red5 h
  rw [map_mul, h0, zero_mul, map_sub, map_mul, map_pow, map_pow, map_ofNat, sub_eq_zero] at h1
  obtain ⟨hx, hy⟩ := zmod_five_sq _ _ h1
  obtain ⟨a, rfl⟩ := exists_eq_mul_of_red5_eq_zero hx
  obtain ⟨b, rfl⟩ := exists_eq_mul_of_red5_eq_zero hy
  refine ⟨a, b, rfl, rfl, ?_⟩
  have hp : pi5 ≠ 0 := by decide
  refine mul_left_cancel₀ hp ?_
  rw [← h, pi5]
  ring

/-- The norm form `x² - 2 y² - (2 + i) (z² - 2 w²)` has no zero other than `0` in the Gaussian
integers. -/
theorem eq_zero_of_norm_eq (x y z w : GaussianInt)
    (h : x ^ 2 - 2 * y ^ 2 = pi5 * (z ^ 2 - 2 * w ^ 2)) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  induction hn : (x.norm + y.norm + z.norm + w.norm).toNat using Nat.strong_induction_on
    generalizing x y z w with
  | _ n ih =>
    obtain ⟨a, b, rfl, rfl, h1⟩ := exists_eq_mul_of_sq_eq h
    obtain ⟨c, d, rfl, rfl, h2⟩ := exists_eq_mul_of_sq_eq h1.symm
    have hp : pi5.norm = 5 := rfl
    have ha := GaussianInt.norm_nonneg a
    have hb := GaussianInt.norm_nonneg b
    have hc := GaussianInt.norm_nonneg c
    have hd := GaussianInt.norm_nonneg d
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul, hp] at hn
    by_cases h0 : a.norm + b.norm + c.norm + d.norm = 0
    · have key : ∀ e : GaussianInt, e.norm = 0 → e = 0 := fun e he => GaussianInt.norm_eq_zero.1 he
      rw [key a (by omega), key b (by omega), key c (by omega), key d (by omega)]
      simp
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := ih _ (by omega) a b c d h2.symm rfl
      simp

/-- The order of the quaternions with Gaussian integers as coordinates, as a ring of matrices. -/
def order : Subring (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | ∃ x y z w : GaussianInt, A = qmat x y z w}
  mul_mem' := by
    rintro _ _ ⟨x, y, z, w, rfl⟩ ⟨x', y', z', w', rfl⟩
    refine ⟨x * x' + 2 * (y * y') + pi5 * (z * z' - 2 * (w * w')),
      x * y' + y * x' + pi5 * (w * z' - z * w'),
      x * z' + 2 * (y * w') + z * x' - 2 * (w * y'), x * w' + y * z' + w * x' - z * y', ?_⟩
    rw [qmat_mul]
    simp only [map_add, map_mul, map_sub, map_ofNat, coe_pi5]
  one_mem' := ⟨1, 0, 0, 0, by simp [qmat_one]⟩
  add_mem' := by
    rintro _ _ ⟨x, y, z, w, rfl⟩ ⟨x', y', z', w', rfl⟩
    exact ⟨x + x', y + y', z + z', w + w', by rw [qmat_add]; simp only [map_add]⟩
  zero_mem' := ⟨0, 0, 0, 0, by simp [qmat_zero]⟩
  neg_mem' := by
    rintro _ ⟨x, y, z, w, rfl⟩
    exact ⟨-x, -y, -z, -w, by rw [qmat_neg]; simp only [map_neg]⟩

/-- The order is stable under conjugation, the adjugate of matrices. -/
theorem adjugate_mem_order {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ order) :
    A.adjugate ∈ order := by
  obtain ⟨x, y, z, w, rfl⟩ := hA
  exact ⟨x, -y, -z, -w, by rw [adjugate_qmat]; simp only [map_neg]⟩

/-- The order is stable under multiplication by Gaussian integers. -/
theorem smul_mem_order (c : GaussianInt) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ order) :
    (c : ℂ) • A ∈ order := by
  obtain ⟨x, y, z, w, rfl⟩ := hA
  exact ⟨c * x, c * y, c * z, c * w, by rw [qmat_smul]; simp only [map_mul]⟩

/-- The congruence group of level 3 of the group of the elements of norm 1 of the order. -/
def gamma : Subgroup SL(2, ℂ) where
  carrier := {g | ∃ D ∈ order, (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 + (3 : ℂ) • D}
  mul_mem' := by
    rintro g g' ⟨D, hD, hg⟩ ⟨D', hD', hg'⟩
    refine ⟨D + D' + (3 : ℂ) • (D * D'), ?_, ?_⟩
    · have h3 := smul_mem_order 3 (mul_mem hD hD')
      rw [map_ofNat] at h3
      exact add_mem (add_mem hD hD') h3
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

/-- The elements of `gamma` are the matrices of determinant 1 of the quaternions that are congruent
to 1 modulo 3. -/
theorem mem_gamma_iff {g : SL(2, ℂ)} :
    g ∈ gamma ↔ ∃ p q r t : GaussianInt, (g : Matrix (Fin 2) (Fin 2) ℂ) =
      qmat (1 + 3 * p) (3 * q) (3 * r) (3 * t) := by
  have key : ∀ p q r t : ℂ,
      1 + (3 : ℂ) • qmat p q r t = qmat (1 + 3 * p) (3 * q) (3 * r) (3 * t) := by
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
def actMatrix (h : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![h 0 0, (√2 : ℝ) * h 0 0, (2 + I) * h 1 0, (2 + I) * ((√2 : ℝ) * h 1 0);
     h 0 1, (√2 : ℝ) * h 0 1, (2 + I) * h 1 1, (2 + I) * ((√2 : ℝ) * h 1 1);
     h 1 0, -((√2 : ℝ) * h 1 0), h 0 0, -((√2 : ℝ) * h 0 0);
     h 1 1, -((√2 : ℝ) * h 1 1), h 0 1, -((√2 : ℝ) * h 0 1)]

/-- The determinant of `actMatrix h` is `8 (2 + i) (det h)²`. -/
theorem det_actMatrix (h : Matrix (Fin 2) (Fin 2) ℂ) :
    (actMatrix h).det = 8 * (2 + I) * h.det ^ 2 := by
  have hs := sqrt_two_mul_self
  have e12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := rfl
  have e22 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := rfl
  have e32 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := rfl
  rw [Matrix.det_fin_two]
  simp [actMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, e12, e22, e32]
  linear_combination (4 * (2 + I) * (h 0 0 * h 1 1 - h 0 1 * h 1 0) ^ 2) * hs

/-- The matrix `actMatrix h` sends the coordinates of a quaternion to the entries of the product
of its matrix with `h`. -/
theorem actMatrix_mulVec (h : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℂ) :
    (actMatrix h).mulVec v =
      ![(qmat (v 0) (v 1) (v 2) (v 3) * h) 0 0, (qmat (v 0) (v 1) (v 2) (v 3) * h) 0 1,
        (qmat (v 0) (v 1) (v 2) (v 3) * h) 1 0, (qmat (v 0) (v 1) (v 2) (v 3) * h) 1 1] := by
  ext k
  fin_cases k <;>
    simp [actMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, qmat, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

open MeasureTheory Metric Module in
/-- Minkowski's theorem for the order: there is a bound `R` such that for every complex matrix `h`
of determinant 1 some non-zero quaternion with Gaussian integers as coordinates has a matrix whose
product with `h` has entries of absolute value at most `R`. -/
theorem exists_gaussianInt_norm_le :
    ∃ R : ℝ, ∀ h : Matrix (Fin 2) (Fin 2) ℂ, h.det = 1 →
      ∃ x y z w : GaussianInt, ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
        ∀ i j, ‖(qmat x y z w * h) i j‖ ≤ R := by
  set b : Basis (Σ _ : Fin 4, Fin 2) ℝ (Fin 4 → ℂ) := Pi.basis fun _ => basisOneI with hb
  have hrepr : ∀ (v : Fin 4 → ℂ) (i : Fin 4), b.repr v ⟨i, 0⟩ = (v i).re ∧
      b.repr v ⟨i, 1⟩ = (v i).im := fun v i => by
    simp [hb, Pi.basis_repr, coe_basisOneI_repr]
  have hcount : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have fund : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) (volume : Measure (Fin 4 → ℂ)) :=
    ZSpan.isAddFundamentalDomain b volume
  have hF : volume (ZSpan.fundamentalDomain b) < ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  -- a large ball
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal |(320 : ℝ)⁻¹| *
      volume (closedBall (0 : Fin 4 → ℂ) 1))
    (b := volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin 4 → ℂ))
    (mul_ne_zero (by simp) (measure_closedBall_pos _ _ one_pos).ne')
    (ENNReal.mul_ne_top hF.ne (by simp))
  have hn1 : (1 : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn
    · exact_mod_cast h
  refine ⟨n, fun h hdet => ?_⟩
  set f : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ) := (Matrix.toLin' (actMatrix h)).restrictScalars ℝ with hf
  have hdetf : LinearMap.det f = 320 := by
    rw [hf, LinearMap.det_restrictScalars, Algebra.norm_complex_apply, LinearMap.det_toLin',
      det_actMatrix, hdet]
    norm_num [normSq_apply]
  have hvol : volume (f ⁻¹' closedBall 0 n) =
      ENNReal.ofReal |(320 : ℝ)⁻¹| * (ENNReal.ofReal ((n : ℝ) ^ finrank ℝ (Fin 4 → ℂ)) *
        volume (closedBall (0 : Fin 4 → ℂ) 1)) := by
    rw [Measure.addHaar_preimage_linearMap _ (by rw [hdetf]; norm_num), hdetf,
      Measure.addHaar_closedBall' _ _ (Nat.cast_nonneg n)]
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (Fin 4 → ℂ) <
      volume (f ⁻¹' closedBall 0 n) := by
    refine hn.trans_le ?_
    rw [hvol, mul_left_comm]
    gcongr
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (le_self_pow₀ hn1 finrank_pos.ne')
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund
    (s := f ⁻¹' closedBall 0 n) (fun v hv => by
      rw [Set.mem_preimage, mem_closedBall_zero_iff] at hv ⊢
      rwa [map_neg, norm_neg])
    ((convex_closedBall _ _).linear_preimage f) hlt
  have hint : ∀ i, ∃ m : GaussianInt, (m : ℂ) = (x : Fin 4 → ℂ) i := by
    have := (b.mem_span_iff_repr_mem ℤ (x : Fin 4 → ℂ)).1 x.2
    intro i
    obtain ⟨r, hr⟩ := this ⟨i, 0⟩
    obtain ⟨s, hs⟩ := this ⟨i, 1⟩
    rw [(hrepr _ i).1] at hr
    rw [(hrepr _ i).2] at hs
    exact ⟨⟨r, s⟩, by rw [GaussianInt.toComplex_def₂]; exact Complex.ext hr hs⟩
  choose m hm using hint
  refine ⟨m 0, m 1, m 2, m 3, ?_, ?_⟩
  · rintro ⟨h0, h1, h2, h3⟩
    apply hx0
    ext i
    fin_cases i <;> simp [← hm, h0, h1, h2, h3]
  · have hmem := mem_closedBall_zero_iff.1 (Set.mem_preimage.1 hxs)
    rw [hf, LinearMap.restrictScalars_apply, Matrix.toLin'_apply, actMatrix_mulVec, ← hm, ← hm,
      ← hm, ← hm, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)] at hmem
    intro i j
    fin_cases i <;> fin_cases j
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3

/-- The norm of a quaternion with Gaussian integers as coordinates. -/
def intNorm (v : GaussianInt × GaussianInt × GaussianInt × GaussianInt) : GaussianInt :=
  v.1 ^ 2 - 2 * v.2.1 ^ 2 - pi5 * (v.2.2.1 ^ 2 - 2 * v.2.2.2 ^ 2)

/-- The matrix of a quaternion with Gaussian integers as coordinates. -/
def intMat (v : GaussianInt × GaussianInt × GaussianInt × GaussianInt) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  qmat v.1 v.2.1 v.2.2.1 v.2.2.2

/-- The determinant of the matrix of a quaternion is its norm. -/
theorem det_intMat (v : GaussianInt × GaussianInt × GaussianInt × GaussianInt) :
    (intMat v).det = intNorm v := by
  rw [intMat, det_qmat, intNorm]
  simp only [map_sub, map_mul, map_pow, map_ofNat, coe_pi5]

/-- The matrix of a quaternion with Gaussian integers as coordinates is in the order. -/
theorem intMat_mem_order (v : GaussianInt × GaussianInt × GaussianInt × GaussianInt) :
    intMat v ∈ order :=
  ⟨_, _, _, _, rfl⟩

/-- Gaussian integers with the same real and imaginary parts modulo `m` differ by a multiple of
`m`. -/
theorem exists_eq_add_mul {m : ℕ} {x y : GaussianInt}
    (h : ((x.re : ZMod m), (x.im : ZMod m)) = ((y.re : ZMod m), (y.im : ZMod m))) :
    ∃ d : GaussianInt, x = y + m * d := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2.symm
  refine ⟨⟨a, b⟩, ?_⟩
  ext
  · simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    linarith
  · simp only [Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    linarith

/-- The quaternions whose norm is not 0 and bounded fall into finitely many classes modulo `m`, each
with one norm. -/
theorem exists_finite_reps (m : ℕ) [NeZero m] (B : ℤ) :
    ∃ F : Set (GaussianInt × GaussianInt × GaussianInt × GaussianInt), F.Finite ∧
      (∀ v ∈ F, intNorm v ≠ 0) ∧ ∀ u, intNorm u ≠ 0 → (intNorm u).norm ≤ B →
        ∃ v ∈ F, intNorm v = intNorm u ∧ ∃ D ∈ order, intMat u = intMat v + (m : ℂ) • D := by
  classical
  let r : GaussianInt → ZMod m × ZMod m := fun x => ((x.re : ZMod m), (x.im : ZMod m))
  let κ : GaussianInt × GaussianInt × GaussianInt × GaussianInt →
      ((ZMod m × ZMod m) × (ZMod m × ZMod m) × (ZMod m × ZMod m) × (ZMod m × ZMod m)) ×
        GaussianInt := fun v => ((r v.1, r v.2.1, r v.2.2.1, r v.2.2.2), intNorm v)
  let A : Set (GaussianInt × GaussianInt × GaussianInt × GaussianInt) :=
    {v | intNorm v ≠ 0 ∧ (intNorm v).norm ≤ B}
  have hfin : (κ '' A).Finite := by
    refine (Set.finite_univ.prod (finite_gaussianInt_norm_le B)).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Set.mem_univ _, hv.2⟩
  obtain ⟨F, hFA, hbij⟩ := Set.exists_subset_bijOn A κ
  refine ⟨F, Set.Finite.of_finite_image (by rw [hbij.image_eq]; exact hfin) hbij.injOn,
    fun v hv => (hFA hv).1, fun u hu0 huB => ?_⟩
  have hu : κ u ∈ κ '' F := by
    rw [hbij.image_eq]
    exact ⟨u, ⟨hu0, huB⟩, rfl⟩
  obtain ⟨v, hvF, hvu⟩ := hu
  obtain ⟨h, h'⟩ := Prod.mk.inj hvu
  obtain ⟨e1, h⟩ := Prod.mk.inj h
  obtain ⟨e2, h⟩ := Prod.mk.inj h
  obtain ⟨e3, e4⟩ := Prod.mk.inj h
  obtain ⟨a, ha⟩ := exists_eq_add_mul e1.symm
  obtain ⟨b, hb⟩ := exists_eq_add_mul e2.symm
  obtain ⟨c, hc⟩ := exists_eq_add_mul e3.symm
  obtain ⟨d, hd⟩ := exists_eq_add_mul e4.symm
  refine ⟨v, hvF, h', intMat (a, b, c, d), intMat_mem_order _, ?_⟩
  rw [intMat, ha, hb, hc, hd, intMat, intMat, qmat_smul, qmat_add]
  simp only [map_add, map_mul, map_natCast]

/-- The group `gamma` is cocompact: there is a constant `C` such that every matrix of `SL(2, ℂ)` has
a left multiple by an element of `gamma` whose entries have absolute value at most `C`. -/
theorem exists_forall_exists_mem_gamma_norm_le :
    ∃ C : ℝ, ∀ h : SL(2, ℂ), ∃ g ∈ gamma,
      ∀ i j, ‖((g * h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ C := by
  obtain ⟨R, hR⟩ := exists_gaussianInt_norm_le
  have hR0 : 0 ≤ R := by
    obtain ⟨x, y, z, w, -, h⟩ := hR 1 Matrix.det_one
    exact (norm_nonneg _).trans (h 0 0)
  set B : ℕ := ⌊(2 * R ^ 2) ^ 2⌋₊ with hB
  have : NeZero (3 * B.factorial) := ⟨by positivity⟩
  obtain ⟨F, hFfin, hF0, hF⟩ := exists_finite_reps (3 * B.factorial) B
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v ∈ F, ∀ i j, ‖intMat v i j‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hFfin.image fun v => ∑ i, ∑ j, ‖intMat v i j‖).bddAbove
    refine ⟨C, fun v hv i j => le_trans ?_ (hC ⟨v, hv, rfl⟩)⟩
    exact (Finset.single_le_sum (f := fun j => ‖intMat v i j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖intMat v i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  refine ⟨2 * C * R, fun h => ?_⟩
  obtain ⟨x, y, z, w, hne, hle⟩ := hR (h : Matrix (Fin 2) (Fin 2) ℂ) h.det_coe
  set u : GaussianInt × GaussianInt × GaussianInt × GaussianInt := (x, y, z, w) with hu
  have hAh : ∀ i j, ‖(intMat u * (h : Matrix (Fin 2) (Fin 2) ℂ)) i j‖ ≤ R := hle
  have hdet : (intNorm u : ℂ) = (intMat u * (h : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    rw [Matrix.det_mul, h.det_coe, mul_one, det_intMat]
  have hu0 : intNorm u ≠ 0 := fun h0 => hne (eq_zero_of_norm_eq x y z w (sub_eq_zero.1 h0))
  have hnorm : ‖(intNorm u : ℂ)‖ ≤ 2 * R ^ 2 := by
    rw [hdet, Matrix.det_fin_two]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hAh 0 0) (hAh 1 1) (norm_nonneg _) hR0
    have h2 := mul_le_mul (hAh 0 1) (hAh 1 0) (norm_nonneg _) hR0
    nlinarith
  have huB : (intNorm u).norm ≤ B := by
    have h1 : ((intNorm u).norm : ℝ) ≤ (2 * R ^ 2) ^ 2 := by
      rw [GaussianInt.intCast_real_norm, normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (intNorm u).norm.toNat ≤ B := by
      rw [hB]
      refine Nat.le_floor ?_
      rwa [← Int.cast_natCast, Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)]
    exact Int.toNat_le.1 h2
  obtain ⟨v, hvF, hvu, D, hD, huv⟩ := hF u hu0 huB
  have hv0 : intNorm v ≠ 0 := hF0 v hvF
  obtain ⟨c, hc⟩ : intNorm v ∣ (B.factorial : GaussianInt) := by
    have h1 : intNorm v ∣ ((intNorm v).norm : GaussianInt) :=
      ⟨star (intNorm v), Zsqrtd.norm_eq_mul_conj _⟩
    have h2 : (intNorm v).norm.toNat ∣ B.factorial := by
      refine Nat.dvd_factorial ?_ (Int.toNat_le.2 (hvu ▸ huB))
      rw [Int.lt_toNat]
      exact GaussianInt.norm_pos.2 hv0
    refine h1.trans ?_
    have h3 : ((intNorm v).norm : GaussianInt) = ((intNorm v).norm.toNat : GaussianInt) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (GaussianInt.norm_nonneg _)]
    rw [h3]
    exact Nat.cast_dvd_cast h2
  have hvr : (intNorm v : ℂ) ≠ 0 := by rwa [Ne, GaussianInt.toComplex_eq_zero]
  have hc' : (intNorm v : ℂ) * (c : ℂ) = B.factorial := by
    rw [← map_mul, ← hc, map_natCast]
  set M := intMat v with hM
  set D' : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (M.adjugate * D) with hD'
  have hD'mem : D' ∈ order :=
    smul_mem_order c (mul_mem (adjugate_mem_order (intMat_mem_order v)) hD)
  set U : Matrix (Fin 2) (Fin 2) ℂ := 1 + (3 : ℂ) • D' with hU
  have hBU : M * U = intMat u := by
    rw [huv, hU, hD', mul_add, mul_one, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc,
      Matrix.mul_adjugate, det_intMat, Matrix.smul_mul, one_mul, smul_smul, smul_smul]
    congr 2
    push_cast
    linear_combination 3 * hc'
  have hUdet : U.det = 1 := by
    have h1 := congrArg Matrix.det hBU
    rw [Matrix.det_mul, det_intMat, det_intMat, ← hvu] at h1
    exact mul_left_cancel₀ hvr (h1.trans (mul_one _).symm)
  have hadj : ∀ i k, ‖M.adjugate i k‖ ≤ C := by
    intro i k
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases k <;> simp <;> exact hC v hvF _ _
  set g : SL(2, ℂ) := ⟨U, hUdet⟩ with hg
  have hcoe : ((g * h : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = U * h :=
    Matrix.SpecialLinearGroup.coe_mul g h
  refine ⟨g, ⟨D', hD'mem, rfl⟩, fun i j => ?_⟩
  have key : (intNorm v : ℂ) • (U * (h : Matrix (Fin 2) (Fin 2) ℂ)) =
      M.adjugate * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← hBU, ← mul_assoc, ← mul_assoc, Matrix.adjugate_mul, det_intMat, Matrix.smul_mul,
      Matrix.smul_mul, one_mul]
  have hentry : (intNorm v : ℂ) * (U * (h : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      M.adjugate i 0 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℂ)) 0 j +
        M.adjugate i 1 * (intMat u * (h : Matrix (Fin 2) (Fin 2) ℂ)) 1 j := by
    have h1 := congrFun (congrFun key i) j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply (M := M.adjugate), Fin.sum_univ_two] at h1
    exact h1
  have hone : 1 ≤ ‖(intNorm v : ℂ)‖ := by
    have h1 : (1 : ℝ) ≤ ((intNorm v).norm : ℝ) := by exact_mod_cast GaussianInt.norm_pos.2 hv0
    rw [GaussianInt.intCast_real_norm, normSq_eq_norm_sq] at h1
    nlinarith [norm_nonneg (intNorm v : ℂ)]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC v hvF 0 0)
  rw [hcoe]
  have hprod : ‖(intNorm v : ℂ)‖ * ‖(U * (h : Matrix (Fin 2) (Fin 2) ℂ)) i j‖ ≤ 2 * C * R := by
    rw [← norm_mul, hentry]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hadj i 0) (hAh 0 j) (norm_nonneg _) hC0
    have h2 := mul_le_mul (hadj i 1) (hAh 1 j) (norm_nonneg _) hC0
    linarith
  exact (le_mul_of_one_le_left (norm_nonneg _) hone).trans hprod

/-- The coordinates of a quaternion are bounded by the entries of its matrix. -/
theorem norm_le_of_qmat {x y z w : ℂ} {C : ℝ} (h : ∀ i j, ‖qmat x y z w i j‖ ≤ C) :
    ‖x‖ ≤ C ∧ ‖y‖ ≤ C ∧ ‖z‖ ≤ C ∧ ‖w‖ ≤ C := by
  have hs : (1 : ℝ) ≤ ‖((√2 : ℝ) : ℂ)‖ := by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.one_le_sqrt]
    norm_num
  have h5 : (1 : ℝ) ≤ ‖(2 + I : ℂ)‖ := by
    refine le_trans ?_ (abs_re_le_norm _)
    norm_num
  have h00 : ‖x + y * (√2 : ℝ)‖ ≤ C := h 0 0
  have h01 : ‖(2 + I) * (z + w * (√2 : ℝ))‖ ≤ C := h 0 1
  have h10 : ‖z - w * (√2 : ℝ)‖ ≤ C := h 1 0
  have h11 : ‖x - y * (√2 : ℝ)‖ ≤ C := h 1 1
  rw [norm_mul] at h01
  have h01' : ‖z + w * (√2 : ℝ)‖ ≤ C := (le_mul_of_one_le_left (norm_nonneg _) h5).trans h01
  have key : ∀ a b : ℂ, ‖a + b * (√2 : ℝ)‖ ≤ C → ‖a - b * (√2 : ℝ)‖ ≤ C → ‖a‖ ≤ C ∧ ‖b‖ ≤ C := by
    intro a b h1 h2
    have e1 : 2 * a = (a + b * (√2 : ℝ)) + (a - b * (√2 : ℝ)) := by ring
    have e2 : 2 * (b * (√2 : ℝ)) = (a + b * (√2 : ℝ)) - (a - b * (√2 : ℝ)) := by ring
    have n1 := norm_add_le (a + b * (√2 : ℝ)) (a - b * (√2 : ℝ))
    have n2 := norm_sub_le (a + b * (√2 : ℝ)) (a - b * (√2 : ℝ))
    rw [← e1, norm_mul, norm_ofNat] at n1
    rw [← e2, norm_mul, norm_ofNat, norm_mul] at n2
    have n3 := le_mul_of_one_le_right (norm_nonneg b) hs
    exact ⟨by linarith, by linarith⟩
  exact ⟨(key x y h00 h11).1, (key x y h00 h11).2, (key z w h01' h10).1, (key z w h01' h10).2⟩

/-- Only finitely many elements of `gamma` have entries of absolute value at most `C`. -/
theorem finite_setOf_mem_gamma (C : ℝ) :
    {g : SL(2, ℂ) | g ∈ gamma ∧ ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ C}.Finite := by
  have hF := finite_gaussianInt_norm_le ⌊C ^ 2⌋
  refine Set.Finite.of_finite_image (f := fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ))
    (((hF.prod (hF.prod (hF.prod hF))).image intMat).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨g, ⟨hg, hgC⟩, rfl⟩
  obtain ⟨p, q, r, t, hpq⟩ := mem_gamma_iff.1 hg
  refine ⟨(1 + 3 * p, 3 * q, 3 * r, 3 * t), ?_, ?_⟩
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgC 0 0)
    obtain ⟨h1, h2, h3, h4⟩ := norm_le_of_qmat (fun i j => by rw [← hpq]; exact hgC i j)
    have key : ∀ m : GaussianInt, ‖(m : ℂ)‖ ≤ C → m.norm ≤ ⌊C ^ 2⌋ := fun m hm => by
      rw [Int.le_floor, GaussianInt.intCast_real_norm, normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hm 2
    refine ⟨key _ ?_, key _ ?_, key _ ?_, key _ ?_⟩
    all_goals simpa only [map_add, map_mul, map_one, map_ofNat]
  · show qmat _ _ _ _ = (g : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hpq]
    simp only [map_add, map_mul, map_one, map_ofNat]

/-- The group `gamma` has no elliptic element. -/
theorem not_elliptic_of_mem_gamma {g : SL(2, ℂ)} (hg : g ∈ gamma) :
    ¬((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2) := by
  obtain ⟨p, q, r, t, hpq⟩ := mem_gamma_iff.1 hg
  have htr : g 0 0 + g 1 1 = 2 * (1 + 3 * (p : ℂ)) := by
    rw [hpq]
    simp only [qmat, of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    ring
  rintro ⟨-, hre⟩
  have hre' : (g 0 0 + g 1 1).re = 2 + 6 * (p.re : ℝ) := by
    rw [htr, GaussianInt.intCast_re]
    simp
    ring
  rw [hre', abs_lt] at hre
  obtain ⟨h1, h2⟩ := hre
  have h1' : -2 < 2 + 6 * p.re := by exact_mod_cast h1
  have h2' : 2 + 6 * p.re < 2 := by exact_mod_cast h2
  omega

/-- The group `gamma` is discrete. -/
theorem discreteTopology_gamma : DiscreteTopology gamma := by
  rw [discreteTopology_iff_finite_closedBall_inter]
  intro c r
  refine ((finite_setOf_mem_gamma
    √(2 * Real.cosh (2 * dist UpperHalfSpace.basePoint c + 2 * r))).image moebius).subset ?_
  rintro _ ⟨⟨g, hg, rfl⟩, hne⟩
  refine ⟨g, ⟨hg, fun i j => ?_⟩, rfl⟩
  have h1 := normSq_entries_le_of_inter g c r hne
  rw [Complex.norm_def]
  refine Real.sqrt_le_sqrt (le_trans ?_ h1)
  have h00 := normSq_nonneg (g 0 0)
  have h01 := normSq_nonneg (g 0 1)
  have h10 := normSq_nonneg (g 1 0)
  have h11 := normSq_nonneg (g 1 1)
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The translates under `gamma` of some closed ball cover hyperbolic 3-space. -/
theorem exists_forall_exists_mem_gamma_dist_le :
    ∃ R : ℝ, ∀ p : UpperHalfSpace, ∃ g ∈ gamma, dist (g • p) UpperHalfSpace.basePoint ≤ R := by
  obtain ⟨C, hC⟩ := exists_forall_exists_mem_gamma_norm_le
  refine ⟨4 * C ^ 2, fun p => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h : SL(2, ℂ), h • UpperHalfSpace.basePoint = p := by
    refine ⟨affineMatrix (Real.log p.t : ℝ) p.z, UpperHalfSpace.ext ?_ ?_⟩
    · rw [affineMatrix_smul_z, UpperHalfSpace.basePoint_z, mul_zero, zero_add]
    · rw [affineMatrix_smul_t, UpperHalfSpace.basePoint_t, ofReal_re, Real.exp_log p.t_pos, mul_one]
  obtain ⟨g, hg, hgC⟩ := hC h
  refine ⟨g, hg, ?_⟩
  have h1 := UpperHalfSpace.normSq_entries_eq (g * h)
  have key : ∀ i j, normSq ((g * h : SL(2, ℂ)) i j) ≤ C ^ 2 := fun i j => by
    rw [normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgC i j) 2
  have h2 : Real.cosh (dist UpperHalfSpace.basePoint ((g * h) • UpperHalfSpace.basePoint)) ≤
      2 * C ^ 2 := by
    linarith [key 0 0, key 0 1, key 1 0, key 1 1]
  rw [← mul_smul, dist_comm]
  set d := dist UpperHalfSpace.basePoint ((g * h) • UpperHalfSpace.basePoint)
  rw [Real.cosh_eq] at h2
  linarith [Real.add_one_le_exp d, Real.exp_pos (-d)]

end Hyperbolic.GaussianQuaternion

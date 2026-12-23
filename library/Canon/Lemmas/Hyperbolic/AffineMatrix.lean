/-
Matrices of complex affine maps and of the inversion acting on hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Affine maps of the boundary plane as isometries of hyperbolic 3-space

* `Hyperbolic.affineMatrix u c`: the matrix of `SL(2, ℂ)` of the affine map `z ↦ exp u * z + c`;
  it acts on the upper half-space by `(z, t) ↦ (exp u * z + c, exp (re u) * t)`.
* `Hyperbolic.inversionMatrix`: the matrix of `z ↦ -1 / z`.
* `Hyperbolic.eq_or_eq_neg_of_forall_smul_eq`: two matrices of `SL(2, ℂ)` with the same action on
  the upper half-space are equal up to sign.
* `Hyperbolic.exp_eq_of_affineMatrix_conj`: a matrix conjugating two affine maps to two affine
  maps preserves their derivatives, or inverts both.
* `Hyperbolic.dist_mk_mk_of_z_eq`: the distance of two points on a vertical line.
* `Hyperbolic.eq_of_forall_mem_apply_eq`: two isometries of the upper half-space that agree on a
  nonempty open set are equal.
* `Hyperbolic.continuousAt_smul_of_entries`: the image of a point under a matrix depends
  continuously on the entries of the matrix.
* `Hyperbolic.not_isOpen_singleton`: the upper half-space has no isolated point.
-/

open Complex ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

/-- The complex coordinate of the image of a point under a matrix of `SL(2, ℂ)`. -/
theorem smul_z_eq (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).z = ((g 0 0 * p.z + g 0 1) * conj (g 1 0 * p.z + g 1 1) +
        g 0 0 * conj (g 1 0) * (p.t : ℂ) ^ 2) /
      ((normSq (g 1 0 * p.z + g 1 1) + normSq (g 1 0) * p.t ^ 2 : ℝ) : ℂ) :=
  rfl

/-- The height of the image of a point under a matrix of `SL(2, ℂ)`. -/
theorem smul_t_eq (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).t = p.t / (normSq (g 1 0 * p.z + g 1 1) + normSq (g 1 0) * p.t ^ 2) :=
  rfl

/-- The matrix of the complex affine map `z ↦ exp u * z + c`. -/
def affineMatrix (u c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![exp (u / 2), c * exp (-(u / 2)); 0, exp (-(u / 2))], by
    rw [det_fin_two_of, mul_zero, sub_zero, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]⟩

/-- The entries of `affineMatrix u c`. -/
theorem affineMatrix_apply (u c : ℂ) :
    affineMatrix u c 0 0 = exp (u / 2) ∧ affineMatrix u c 0 1 = c * exp (-(u / 2)) ∧
      affineMatrix u c 1 0 = 0 ∧ affineMatrix u c 1 1 = exp (-(u / 2)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The squared absolute value of `exp (-(u / 2))`. -/
theorem normSq_exp_neg_half (u : ℂ) : normSq (exp (-(u / 2))) = Real.exp (-u.re) := by
  rw [normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp
  ring

/-- The matrix `affineMatrix u c` acts on the complex coordinate by `z ↦ exp u * z + c`. -/
theorem affineMatrix_smul_z (u c : ℂ) (p : UpperHalfSpace) :
    (affineMatrix u c • p).z = exp u * p.z + c := by
  obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply u c
  have h3 : exp (-(u / 2)) ≠ 0 := Complex.exp_ne_zero _
  have h4 : conj (exp (-(u / 2))) ≠ 0 := (map_ne_zero _).2 h3
  have h5 : exp u = exp (u / 2) / exp (-(u / 2)) := by
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [smul_z_eq, h00, h01, h10, h11, zero_mul, zero_add, map_zero, mul_zero, zero_mul, add_zero,
    normSq_zero, zero_mul, add_zero, normSq_eq_conj_mul_self, h5]
  field_simp

/-- The matrix `affineMatrix u c` multiplies heights by `exp (re u)`. -/
theorem affineMatrix_smul_t (u c : ℂ) (p : UpperHalfSpace) :
    (affineMatrix u c • p).t = Real.exp u.re * p.t := by
  obtain ⟨-, -, h10, h11⟩ := affineMatrix_apply u c
  rw [smul_t_eq, h10, h11, zero_mul, zero_add, normSq_zero, zero_mul, add_zero,
    normSq_exp_neg_half, Real.exp_neg, div_inv_eq_mul, mul_comm]

/-- Affine maps compose: `(z ↦ exp u * z + c) ∘ (z ↦ exp u' * z + c')` is
`z ↦ exp (u + u') * z + (exp u * c' + c)`. -/
theorem affineMatrix_mul (u c u' c' : ℂ) :
    affineMatrix u c * affineMatrix u' c' = affineMatrix (u + u') (exp u * c' + c) := by
  apply Subtype.ext
  have h1 : exp ((u + u') / 2) = exp (u / 2) * exp (u' / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : exp (-((u + u') / 2)) = exp (-(u / 2)) * exp (-(u' / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h3 : exp u = exp (u / 2) * exp (u / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h4 : exp (u / 2) * exp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  show (!![exp (u / 2), c * exp (-(u / 2)); 0, exp (-(u / 2))] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![exp (u' / 2), c' * exp (-(u' / 2)); 0, exp (-(u' / 2))] =
    !![exp ((u + u') / 2), (exp u * c' + c) * exp (-((u + u') / 2)); 0, exp (-((u + u') / 2))]
  rw [Matrix.mul_fin_two, h1, h2, h3]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination (-(exp (u / 2) * c' * exp (-(u' / 2)))) * h4

/-- The affine map with `u = 0` and `c = 0` is the identity. -/
theorem affineMatrix_zero_zero : affineMatrix 0 0 = 1 := by
  apply Subtype.ext
  show (!![exp (0 / 2), 0 * exp (-(0 / 2)); 0, exp (-(0 / 2))] : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [zero_div, neg_zero, Complex.exp_zero, zero_mul, Matrix.one_fin_two]
/-- The matrix of the inversion `z ↦ -1 / z`. -/
def inversionMatrix : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; norm_num⟩

/-- The inversion acts on the complex coordinate by `(z, t) ↦ -conj z / (|z|² + t²)`. -/
theorem inversionMatrix_smul_z (p : UpperHalfSpace) :
    (inversionMatrix • p).z = -conj p.z / ((normSq p.z + p.t ^ 2 : ℝ) : ℂ) := by
  have h00 : inversionMatrix 0 0 = 0 := rfl
  have h01 : inversionMatrix 0 1 = -1 := rfl
  have h10 : inversionMatrix 1 0 = 1 := rfl
  have h11 : inversionMatrix 1 1 = 0 := rfl
  rw [smul_z_eq, h00, h01, h10, h11]
  simp

/-- The inversion divides heights by `|z|² + t²`. -/
theorem inversionMatrix_smul_t (p : UpperHalfSpace) :
    (inversionMatrix • p).t = p.t / (normSq p.z + p.t ^ 2) := by
  have h10 : inversionMatrix 1 0 = 1 := rfl
  have h11 : inversionMatrix 1 1 = 0 := rfl
  rw [smul_t_eq, h10, h11]
  simp

/-- The product of `affineMatrix u c` with a matrix on the right. -/
theorem affineMatrix_mul_coe (u c : ℂ) (K : SpecialLinearGroup (Fin 2) ℂ) :
    ((affineMatrix u c * K : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![exp (u / 2) * K 0 0 + c * exp (-(u / 2)) * K 1 0,
          exp (u / 2) * K 0 1 + c * exp (-(u / 2)) * K 1 1;
        exp (-(u / 2)) * K 1 0, exp (-(u / 2)) * K 1 1] := by
  rw [SpecialLinearGroup.coe_mul]
  show (!![exp (u / 2), c * exp (-(u / 2)); 0, exp (-(u / 2))] : Matrix (Fin 2) (Fin 2) ℂ) *
    (K : Matrix (Fin 2) (Fin 2) ℂ) = _
  conv_lhs => rw [Matrix.eta_fin_two (K : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mul_fin_two]
  simp

/-- The product of `affineMatrix u c` with a matrix on the left. -/
theorem mul_affineMatrix_coe (u c : ℂ) (K : SpecialLinearGroup (Fin 2) ℂ) :
    ((K * affineMatrix u c : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![K 0 0 * exp (u / 2), K 0 0 * (c * exp (-(u / 2))) + K 0 1 * exp (-(u / 2));
        K 1 0 * exp (u / 2), K 1 0 * (c * exp (-(u / 2))) + K 1 1 * exp (-(u / 2))] := by
  rw [SpecialLinearGroup.coe_mul]
  show (K : Matrix (Fin 2) (Fin 2) ℂ) *
    (!![exp (u / 2), c * exp (-(u / 2)); 0, exp (-(u / 2))] : Matrix (Fin 2) (Fin 2) ℂ) = _
  conv_lhs => rw [Matrix.eta_fin_two (K : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mul_fin_two]
  simp

/-- Conjugating by the inversion reverses the sign of `u`: the inversion exchanges the two ends of
the vertical axis. -/
theorem inversionMatrix_mul_affineMatrix (u : ℂ) :
    inversionMatrix * affineMatrix u 0 = affineMatrix (-u) 0 * inversionMatrix := by
  apply Subtype.ext
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe]
  have h00 : inversionMatrix 0 0 = 0 := rfl
  have h01 : inversionMatrix 0 1 = -1 := rfl
  have h10 : inversionMatrix 1 0 = 1 := rfl
  have h11 : inversionMatrix 1 1 = 0 := rfl
  rw [h00, h01, h10, h11]
  have h : -(-u / 2) = u / 2 := by ring
  rw [h]
  have h' : -u / 2 = -(u / 2) := by ring
  rw [h']
  simp

/-- A matrix of `SL(2, ℂ)` that fixes every point of the upper half-space is the identity or its
negative. -/
theorem eq_one_or_eq_neg_one_of_forall_smul_eq_self (A : SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ p : UpperHalfSpace, A • p = p) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hdet := HalfSpaceAux.det_entries A
  have ht : ∀ p : UpperHalfSpace, normSq (A 1 0 * p.z + A 1 1) + normSq (A 1 0) * p.t ^ 2 = 1 := by
    intro p
    have h1 := congrArg UpperHalfSpace.t (h p)
    rw [smul_t_eq] at h1
    have h2 := p.t_pos
    have h3 : normSq (A 1 0 * p.z + A 1 1) + normSq (A 1 0) * p.t ^ 2 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      exact h2.ne h1
    rw [div_eq_iff h3] at h1
    exact (mul_left_cancel₀ h2.ne' ((mul_one p.t).trans h1)).symm
  have hz : ∀ p : UpperHalfSpace, (A 0 0 * p.z + A 0 1) * conj (A 1 0 * p.z + A 1 1) +
      A 0 0 * conj (A 1 0) * (p.t : ℂ) ^ 2 = p.z := by
    intro p
    have h1 := congrArg UpperHalfSpace.z (h p)
    rw [smul_z_eq, ht p] at h1
    simpa using h1
  have e1 := ht (UpperHalfSpace.mk 0 1 one_pos)
  have e2 := ht (UpperHalfSpace.mk 0 2 two_pos)
  simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, mul_zero, zero_add] at e1 e2
  have hc0 : normSq (A 1 0) = 0 := by nlinarith
  have hc : A 1 0 = 0 := normSq_eq_zero.1 hc0
  have hd1 : normSq (A 1 1) = 1 := by rw [hc0] at e1; linarith
  have hd : A 1 1 ≠ 0 := by
    intro h0
    rw [h0, normSq_zero] at hd1
    exact zero_ne_one hd1
  have z1 := hz (UpperHalfSpace.mk 0 1 one_pos)
  have z2 := hz (UpperHalfSpace.mk 1 1 one_pos)
  simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, mul_zero, zero_add, hc, map_zero,
    zero_mul, add_zero, mul_one] at z1 z2
  have hb : A 0 1 = 0 := by
    rcases mul_eq_zero.1 z1 with h0 | h0
    · exact h0
    · exact absurd ((map_eq_zero _).1 h0) hd
  rw [hb, add_zero] at z2
  rw [hb, hc, zero_mul, sub_zero] at hdet
  have ha : A 0 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  have hconj : conj (A 1 1) = A 1 1 := mul_left_cancel₀ ha (z2.trans hdet.symm)
  have hsq : A 1 1 * A 1 1 = 1 := by
    have := Complex.mul_conj (A 1 1)
    rw [hconj, hd1] at this
    simpa using this
  have hdd : A 1 1 = 1 ∨ A 1 1 = -1 := mul_self_eq_one_iff.1 hsq
  have haa : A 0 0 = A 1 1 := by
    have : A 0 0 * A 1 1 = A 1 1 * A 1 1 := by rw [hdet, hsq]
    exact mul_right_cancel₀ hd this
  rw [Matrix.eta_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ)]
  change (!![A 0 0, A 0 1; A 1 0, A 1 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨
    (!![A 0 0, A 0 1; A 1 0, A 1 1] : Matrix (Fin 2) (Fin 2) ℂ) = -1
  rw [haa, hb, hc]
  rcases hdd with h1 | h1
  · left
    rw [h1, Matrix.one_fin_two]
  · right
    rw [h1, Matrix.one_fin_two]
    simp

/-- Two matrices of `SL(2, ℂ)` that act in the same way on the upper half-space are equal up to
sign. -/
theorem eq_or_eq_neg_of_forall_smul_eq (A B : SpecialLinearGroup (Fin 2) ℂ)
    (h : ∀ p : UpperHalfSpace, A • p = B • p) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) = B ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) = -B := by
  have h1 : ∀ p : UpperHalfSpace, (B⁻¹ * A) • p = p := by
    intro p
    rw [mul_smul, h p, ← mul_smul, inv_mul_cancel, one_smul]
  have h2 : (A : Matrix (Fin 2) (Fin 2) ℂ) = (B : Matrix (Fin 2) (Fin 2) ℂ) *
      ((B⁻¹ * A : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  rcases eq_one_or_eq_neg_one_of_forall_smul_eq_self _ h1 with h3 | h3
  · left
    rw [h2, h3, mul_one]
  · right
    rw [h2, h3, mul_neg, mul_one]

/-- If the matrix `K` conjugates the affine map `z ↦ exp u' * z + c'` to the affine map
`z ↦ exp u * z + c`, up to their action on the upper half-space, then `exp u' = exp u` when `K`
fixes the point `∞`, that is, when its lower left entry vanishes, and `exp u' = exp (-u)`
otherwise. -/
theorem exp_eq_of_affineMatrix_conj_aux (K : SpecialLinearGroup (Fin 2) ℂ) (u c u' c' : ℂ)
    (h : ∀ p : UpperHalfSpace, (affineMatrix u c * K) • p = (K * affineMatrix u' c') • p) :
    (K 1 0 = 0 → exp u' = exp u) ∧ (K 1 0 ≠ 0 → exp u' = exp (-u)) := by
  have hsq : ∀ x : ℂ, exp x = exp (x / 2) * exp (x / 2) := by
    intro x
    rw [← Complex.exp_add]
    congr 1
    ring
  have hneg : exp (-u) = exp (-(u / 2)) * exp (-(u / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hinv : exp (u / 2) * exp (-(u / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hdet := HalfSpaceAux.det_entries K
  have key := eq_or_eq_neg_of_forall_smul_eq _ _ h
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe] at key
  constructor
  · intro h10
    have h00 : K 0 0 ≠ 0 := by
      intro h0
      rw [h0, h10, zero_mul, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    rcases key with k | k
    · have e := congrFun (congrFun k 0) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, h10, mul_zero, add_zero] at e
      have e' : exp (u / 2) = exp (u' / 2) := mul_right_cancel₀ h00 (e.trans (mul_comm _ _))
      rw [hsq u', hsq u, e']
    · have e := congrFun (congrFun k 0) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.neg_apply, h10, mul_zero, add_zero] at e
      have e' : exp (u / 2) = -exp (u' / 2) :=
        mul_right_cancel₀ h00 (e.trans (by ring))
      rw [hsq u', hsq u, e']
      ring
  · intro h10
    rcases key with k | k
    · have e := congrFun (congrFun k 1) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at e
      have e' : exp (-(u / 2)) = exp (u' / 2) := mul_right_cancel₀ h10 (e.trans (mul_comm _ _))
      rw [hsq u', hneg, e']
    · have e := congrFun (congrFun k 1) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.neg_apply] at e
      have e' : exp (-(u / 2)) = -exp (u' / 2) :=
        mul_right_cancel₀ h10 (e.trans (by ring))
      rw [hsq u', hneg, e']
      ring

/-- If one matrix `K` conjugates the affine maps `z ↦ exp u' * z + c₁'` and
`z ↦ exp v' * z + c₂'` to `z ↦ exp u * z + c₁` and `z ↦ exp v * z + c₂`, up to their action on
the upper half-space, then `(exp u', exp v')` is `(exp u, exp v)` or `(exp (-u), exp (-v))`: two
isometries with a common fixed point at infinity determine the derivatives there up to the choice
of the fixed point. -/
theorem exp_eq_of_affineMatrix_conj (K : SpecialLinearGroup (Fin 2) ℂ)
    (u c₁ u' c₁' v c₂ v' c₂' : ℂ)
    (hu : ∀ p : UpperHalfSpace, (affineMatrix u c₁ * K) • p = (K * affineMatrix u' c₁') • p)
    (hv : ∀ p : UpperHalfSpace, (affineMatrix v c₂ * K) • p = (K * affineMatrix v' c₂') • p) :
    (exp u' = exp u ∧ exp v' = exp v) ∨ (exp u' = exp (-u) ∧ exp v' = exp (-v)) := by
  by_cases h10 : K 1 0 = 0
  · exact Or.inl ⟨(exp_eq_of_affineMatrix_conj_aux K u c₁ u' c₁' hu).1 h10,
      (exp_eq_of_affineMatrix_conj_aux K v c₂ v' c₂' hv).1 h10⟩
  · exact Or.inr ⟨(exp_eq_of_affineMatrix_conj_aux K u c₁ u' c₁' hu).2 h10,
      (exp_eq_of_affineMatrix_conj_aux K v c₂ v' c₂' hv).2 h10⟩

/-- The hyperbolic distance of two points on a vertical line is the absolute value of the
logarithm of the ratio of their heights. -/
theorem dist_mk_mk_of_z_eq (z : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    dist (UpperHalfSpace.mk z s hs) (UpperHalfSpace.mk z t ht) = |Real.log (t / s)| := by
  have h1 : Real.cosh (dist (UpperHalfSpace.mk z s hs) (UpperHalfSpace.mk z t ht)) =
      Real.cosh (Real.log (t / s)) := by
    rw [UpperHalfSpace.cosh_dist, Real.cosh_log (div_pos ht hs)]
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_self, normSq_zero, zero_add]
    field_simp
    ring
  have h2 := (Real.cosh_le_cosh (x := dist (UpperHalfSpace.mk z s hs) (UpperHalfSpace.mk z t ht))
    (y := Real.log (t / s))).1 h1.le
  have h3 := (Real.cosh_le_cosh (y := dist (UpperHalfSpace.mk z s hs) (UpperHalfSpace.mk z t ht))
    (x := Real.log (t / s))).1 h1.ge
  rw [abs_of_nonneg dist_nonneg] at h2 h3
  exact le_antisymm h2 h3

/-- A point of the upper half-space is determined by its distances to the points of a nonempty
open set. -/
theorem eq_of_forall_dist_eq {U : Set UpperHalfSpace} (hU : IsOpen U) (hne : U.Nonempty)
    {q q' : UpperHalfSpace} (h : ∀ x ∈ U, dist q' x = dist q x) : q' = q := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hV : IsOpen (UpperHalfSpace.coords '' U) :=
    UpperHalfSpace.isOpenEmbedding_coords.isOpenMap U hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (UpperHalfSpace.coords x₀) ⟨x₀, hx₀, rfl⟩
  have key : ∀ η : ℂ, ‖η‖ < ε → UpperHalfSpace.mk (x₀.z + η) x₀.t x₀.t_pos ∈ U := by
    intro η hη
    have h1 : UpperHalfSpace.coords (UpperHalfSpace.mk (x₀.z + η) x₀.t x₀.t_pos) ∈
        UpperHalfSpace.coords '' U := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [UpperHalfSpace.coords, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, dist_self,
        dist_self_add_left]
      exact max_lt hη hε
    obtain ⟨y, hy, hyeq⟩ := h1
    rwa [UpperHalfSpace.coords_injective hyeq] at hy
  have eqn : ∀ η : ℂ, ‖η‖ < ε →
      (normSq (q'.z - (x₀.z + η)) + (q'.t - x₀.t) ^ 2) * q.t =
        (normSq (q.z - (x₀.z + η)) + (q.t - x₀.t) ^ 2) * q'.t := by
    intro η hη
    have h1 := congrArg Real.cosh (h _ (key η hη))
    rw [UpperHalfSpace.cosh_dist, UpperHalfSpace.cosh_dist] at h1
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at h1
    have hq := q.t_pos
    have hq' := q'.t_pos
    have hx := x₀.t_pos
    field_simp at h1
    linarith
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := by rw [hδ]; linarith
  have n1 : ‖(δ : ℂ)‖ < ε := by rwa [Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have n2 : ‖(-δ : ℂ)‖ < ε := by rwa [norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have n3 : ‖(δ : ℂ) * I‖ < ε := by
    rwa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
  have n4 : ‖-((δ : ℂ) * I)‖ < ε := by rwa [norm_neg]
  have e0 := eqn 0 (by rwa [norm_zero])
  have e1 := eqn δ n1
  have e2 := eqn (-δ) n2
  have e3 := eqn (δ * I) n3
  have e4 := eqn (-(δ * I)) n4
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, neg_zero] at e0 e1 e2 e3 e4
  have ht : q'.t = q.t := by
    have h2 : (q.t - q'.t) * (2 * δ ^ 2) = 0 := by linear_combination e1 + e2 - 2 * e0
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (by positivity)
  rw [ht] at e0 e1 e2 e3 e4
  have hq := q.t_pos
  have hre : q'.z.re = q.z.re := by
    have h2 : (q'.z.re - q.z.re) * (4 * δ * q.t) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (by positivity)
  have him : q'.z.im = q.z.im := by
    have h2 : (q'.z.im - q.z.im) * (4 * δ * q.t) = 0 := by linear_combination e4 - e3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 (by positivity)
  exact UpperHalfSpace.ext (Complex.ext hre him) ht

/-- An isometry of the upper half-space that fixes every point of a nonempty open set is the
identity. -/
theorem eq_one_of_forall_mem_apply_eq_self {k : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {U : Set UpperHalfSpace} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, k x = x) : k = 1 :=
  IsometryEquiv.ext fun q => eq_of_forall_dist_eq hU hne fun x hx => by
    conv_lhs => rw [← h x hx]
    exact k.dist_eq q x

/-- Two isometries of the upper half-space that agree on a nonempty open set are equal. -/
theorem eq_of_forall_mem_apply_eq {f g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {U : Set UpperHalfSpace} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, f x = g x) :
    f = g := by
  have h1 : g⁻¹ * f = 1 := eq_one_of_forall_mem_apply_eq_self hU hne fun x hx => by
    rw [IsometryEquiv.mul_apply, h x hx, IsometryEquiv.inv_apply_self]
  rw [← mul_one g, ← h1, mul_inv_cancel_left]

/-- The image `A y • p` of a point of the upper half-space depends continuously on `y` at `x`
when the entries of the matrices `A y` of `SL(2, ℂ)` do. -/
theorem continuousAt_smul_of_entries {T : Type*} [TopologicalSpace T]
    {A : T → SpecialLinearGroup (Fin 2) ℂ} {x : T}
    (hA : ∀ i j, ContinuousAt (fun y => A y i j) x) (p : UpperHalfSpace) :
    ContinuousAt (fun y => A y • p) x := by
  have hden : ContinuousAt
      (fun y => normSq (A y 1 0 * p.z + A y 1 1) + normSq (A y 1 0) * p.t ^ 2) x :=
    (Complex.continuous_normSq.continuousAt.comp
      (((hA 1 0).mul continuousAt_const).add (hA 1 1))).add
      ((Complex.continuous_normSq.continuousAt.comp (hA 1 0)).mul continuousAt_const)
  have hne : normSq (A x 1 0 * p.z + A x 1 1) + normSq (A x 1 0) * p.t ^ 2 ≠ 0 := by
    intro h0
    have h1 := (A x • p).t_pos
    rw [smul_t_eq, h0, div_zero] at h1
    exact lt_irrefl _ h1
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuousAt_iff]
  refine ContinuousAt.prodMk ?_ ?_
  · show ContinuousAt (fun y => (A y • p).z) x
    simp only [smul_z_eq]
    refine ContinuousAt.div ?_ (Complex.continuous_ofReal.continuousAt.comp hden)
      (Complex.ofReal_ne_zero.2 hne)
    exact ((((hA 0 0).mul continuousAt_const).add (hA 0 1)).mul
      (Complex.continuous_conj.continuousAt.comp
        (((hA 1 0).mul continuousAt_const).add (hA 1 1)))).add
      (((hA 0 0).mul (Complex.continuous_conj.continuousAt.comp (hA 1 0))).mul continuousAt_const)
  · show ContinuousAt (fun y => (A y • p).t) x
    simp only [smul_t_eq]
    exact continuousAt_const.div hden hne

/-- No point of the upper half-space is isolated. -/
theorem not_isOpen_singleton (q : UpperHalfSpace) : ¬ IsOpen ({q} : Set UpperHalfSpace) := by
  intro h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1 q rfl
  have h2 : UpperHalfSpace.mk q.z (Real.exp (ε / 2) * q.t) (mul_pos (Real.exp_pos _) q.t_pos) ∈
      Metric.ball q ε := by
    have h3 : q = UpperHalfSpace.mk q.z q.t q.t_pos := rfl
    rw [Metric.mem_ball, dist_comm]
    nth_rewrite 1 [h3]
    rw [dist_mk_mk_of_z_eq q.z q.t_pos, mul_div_assoc, div_self q.t_pos.ne', mul_one,
      Real.log_exp, abs_of_pos (by positivity)]
    linarith
  have h4 := congrArg UpperHalfSpace.t (hball h2)
  rw [UpperHalfSpace.mk_t] at h4
  have h5 : Real.exp (ε / 2) = 1 := by
    have := q.t_pos
    field_simp at h4
    linarith
  have h6 := Real.add_one_lt_exp (show ε / 2 ≠ 0 by positivity)
  linarith

end Hyperbolic

/-
The core of the fibres over three close points.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Core
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Surface

/-!
# The core of the fibres over three close points

Over the points `-η`, `0`, `η` and others the fibre of the larger slice is near the double locus a
bundle of surfaces over a fibre of the smaller slice.  It has a section, the core.  The core is a
smooth embedding of the whole fibre of the smaller slice.

## Main results

* `SeidelSmith.cubicModel_core_injective`
* `SeidelSmith.exists_leftInverse_core`
-/

open Matrix Polynomial SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- Products of polynomials with matrices that are sums of multiples of projections. -/
theorem eq_of_mul_projections {F F' Q Q' P P' : Matrix (Fin 2) (Fin 2) ℂ[X]} {y d : ℂ[X]}
    (hy : y ≠ 0) (hd : y * y - d ≠ 0) (hP : P * P = P) (hP' : P' * P = P)
    (h1 : F * (1 - P) = Q * (1 - P)) (h2 : y • (F * P) = Q * P)
    (h1' : F' * (1 - P') = Q' * (1 - P')) (h2' : y • (F' * P') = Q' * P')
    (h : F * (y • (1 - P) + (y * y) • P - d • P) = F' * (y • (1 - P') + (y * y) • P' - d • P)) :
    Q' = Q := by
  have e1 : F * P = F' * P := by
    have e1 := congrArg (· * P) h
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hP, hP', sub_self, zero_add, smul_sub] at e1
    refine sub_eq_zero.1 ((smul_eq_zero.1
      (?_ : (y * y - d) • (F * P - F' * P) = 0)).resolve_left hd)
    rw [← sub_eq_zero.2 e1]
    module
  have e2 : F * (1 - P) = F' * (1 - P') + y • (F' * (P' - P)) := by
    have e1 := congrArg (· * (1 - P)) h
    simp only [mul_sub, mul_add, sub_mul, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hP, hP', sub_self, zero_add, smul_sub] at e1 ⊢
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : y • (F - F * P -
      (F' - F' * P' + (y • (F' * P') - y • (F' * P)))) = 0)).resolve_left hy)
    rw [← sub_eq_zero.2 e1]
    module
  have e3 : Q = F * (1 - P) + y • (F * P) := by rw [h1, h2, ← mul_add, sub_add_cancel, mul_one]
  have e4 : Q' = F' * (1 - P') + y • (F' * P') := by
    rw [h1', h2', ← mul_add, sub_add_cancel, mul_one]
  rw [e3, e4, e2, e1, mul_sub F' P']
  module

section Model

variable {e κ η : ℂ} {Q Q' : Matrix (Fin 2) (Fin 2) ℂ[X]} {R : ℂ[X]}
  {m : Matrix (Fin 2) (Fin 2) ℂ}

/-- The first factor of the cubic model. -/
def modelFactor (κ e : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Q * C.mapMatrix (1 - kernelProjection κ e Q) + reduced κ e Q

/-- The value of the cubic model. -/
theorem value_cubicModel (hQ : Q.det = (X - C e) * R) (hκ : κ * R.eval e = 1) (x : ℂ) :
    value (e + x) (cubicModel e e κ Q m) = value (e + x) (modelFactor κ e Q) *
      (x • (1 - kernelProjection κ e Q) + (x * (x - ((1 - kernelProjection κ e Q) * m).trace)) •
        kernelProjection κ e Q + m) := by
  rw [cubicModel_eq_mul hQ hκ, value_mul]
  refine congrArg₂ (· * ·) rfl ?_
  ext i j
  simp only [value, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, add_sub_cancel_left]
  split_ifs <;> simp

/-- Where the first factor is invertible. -/
theorem eq_zero_of_value_modelFactor_mul (hQ : Q.det = (X - C e) * R) (hκ : κ * R.eval e = 1)
    {x : ℂ} (hx : R.eval x ≠ 0) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : value x (modelFactor κ e Q) * A = 0) : A = 0 := by
  have h1 : IsUnit (value x (modelFactor κ e Q)).det := by
    rw [det_value, modelFactor, det_factor hQ hκ]
    exact hx.isUnit
  rw [← Matrix.nonsing_inv_mul_cancel_left _ A h1, h, Matrix.mul_zero]

/-- **The core is a section.** -/
theorem cubicModel_core_injective (hQ : Q.det = (X - C e) * R) (hQ' : Q'.det = (X - C e) * R)
    (hκ : κ * R.eval e = 1) (hη : η ≠ 0) (h1 : R.eval (e + η) ≠ 0) (h2 : R.eval (e - η) ≠ 0)
    (h : cubicModel e e κ Q (-η ^ 2 • kernelProjection κ e Q) = cubicModel e e κ Q' m) :
    Q' = Q ∧ m = -η ^ 2 • kernelProjection κ e Q := by
  have hP := kernelProjection_mul_self hQ hκ
  have hP' := kernelProjection_mul_self hQ' hκ
  have htr := trace_kernelProjection hQ hκ
  have v := value_cubicModel (m := -η ^ 2 • kernelProjection κ e Q) hQ hκ
  have v' := value_cubicModel (m := m) hQ' hκ
  set P := kernelProjection κ e Q
  set P' := kernelProjection κ e Q'
  set a := ((1 - P') * m).trace
  have h3 : (1 - P) * P = 0 := one_sub_mul_self hP
  have h3' := one_sub_mul_self hP'
  have h4' := one_sub_mul_one_sub hP'
  have h5 : ((1 - P) * (-η ^ 2 • P)).trace = 0 := by
    rw [Matrix.mul_smul, h3, smul_zero, Matrix.trace_zero]
  -- the values at the three roots
  have hval : ∀ (x : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      (x • (1 - P) + (x * (x - 0)) • P + -η ^ 2 • P) * A = 0 →
      value (e + x) (modelFactor κ e Q') * ((x • (1 - P') + (x * (x - a)) • P' + m) * A) = 0 :=
    fun x A hA => by
      rw [← Matrix.mul_assoc, ← v' x, ← h, v x, h5, Matrix.mul_assoc, hA, Matrix.mul_zero]
  have k0 := eq_zero_of_value_modelFactor_mul hQ' hκ (fun h0 => by
    rw [add_zero] at h0
    simp [h0] at hκ) (hval 0 (1 - P) (by
      simp [Matrix.mul_sub, hP]))
  have k1 := eq_zero_of_value_modelFactor_mul hQ' hκ h1 (hval η P (by
    rw [add_mul, add_mul, Matrix.smul_mul, h3, Matrix.smul_mul, Matrix.smul_mul, hP]
    module))
  have k2 := eq_zero_of_value_modelFactor_mul hQ' hκ (by rwa [← sub_eq_add_neg]) (hval (-η) P (by
    rw [add_mul, add_mul, Matrix.smul_mul, h3, Matrix.smul_mul, Matrix.smul_mul, hP]
    module))
  rw [add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul] at k0 k1 k2
  -- the images of the projections agree
  have k3 : (1 - P') * P = a • (P' * P) := by
    have k3 : (2 * η) • ((1 - P') * P - a • (P' * P)) = 0 := by
      refine Eq.trans ?_ ((congrArg₂ (· - ·) k1 k2).trans (sub_zero 0))
      module
    exact sub_eq_zero.1 ((smul_eq_zero.1 k3).resolve_left (mul_ne_zero two_ne_zero hη))
  have k4 : (1 - P') * P = 0 := by
    have k4 := congrArg ((1 - P') * ·) k3
    simpa only [← Matrix.mul_assoc, h4', Matrix.mul_smul, h3', Matrix.zero_mul, smul_zero] using k4
  have k5 : P' * P = P := by rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at k4
  have k6 : a = 0 := by
    rw [k4, k5] at k3
    refine (smul_eq_zero.1 k3.symm).resolve_right fun hP0 => ?_
    rw [hP0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have k7 : m = -η ^ 2 • P := by
    rw [k4, k5, k6, smul_zero, zero_add] at k1
    simp only [zero_smul, zero_mul, zero_add] at k0
    have k8 : m = m * P + m * (1 - P) := by rw [← mul_add, add_sub_cancel, mul_one]
    rw [k8, k0, add_zero, eq_neg_of_add_eq_zero_right k1]
    module
  refine ⟨?_, k7⟩
  -- the factors on the two lines
  obtain ⟨f1, f2⟩ := factor_mul hQ hκ
  obtain ⟨f1', f2'⟩ := factor_mul hQ' hκ
  have f3 := smul_reduced (κ := κ) hQ
  have f3' := smul_reduced (κ := κ) hQ'
  have hm : C.mapMatrix (-η ^ 2 • P) = -(C (η ^ 2) • C.mapMatrix P) := by
    ext1 i j
    simp
  have g1 := cubicModel_eq_mul (e := e) (m := -η ^ 2 • P) hQ hκ
  have g2 := cubicModel_eq_mul (e := e) (m := m) hQ' hκ
  rw [h5, C_0, sub_zero, hm, ← sub_eq_add_neg] at g1
  rw [show ((1 - kernelProjection κ e Q') * m).trace = 0 from k6, C_0, sub_zero, k7, hm,
    ← sub_eq_add_neg, ← k7, ← h, g1] at g2
  have g3 : (X - C e) * (X - C e) - C (η ^ 2) ≠ 0 := fun h0 => by
    have h0 := congrArg (eval e) h0
    simp [hη] at h0
  refine eq_of_mul_projections (X_sub_C_ne_zero e) g3 ?_ ?_ ?_ ?_ ?_ ?_ g2
  · rw [← map_mul, hP]
  · rw [← map_mul, k5]
  · rw [← map_one C.mapMatrix, ← map_sub]
    exact f2
  · rw [f1, f3]
  · rw [← map_one C.mapMatrix, ← map_sub]
    exact f2'
  · rw [f1', f3']

/-- The core as a product. -/
theorem cubicModel_core (hQ : Q.det = (X - C e) * R) (hκ : κ * R.eval e = 1) :
    cubicModel e e κ Q (-η ^ 2 • kernelProjection κ e Q) =
      modelFactor κ e Q * ((X - C e) • (1 - C.mapMatrix (kernelProjection κ e Q)) +
        ((X - C e) * (X - C e)) • C.mapMatrix (kernelProjection κ e Q) -
          C (η ^ 2) • C.mapMatrix (kernelProjection κ e Q)) := by
  have h : C.mapMatrix (-η ^ 2 • kernelProjection κ e Q) =
      -(C (η ^ 2) • C.mapMatrix (kernelProjection κ e Q)) := by
    ext1 i j
    simp
  rw [cubicModel_eq_mul hQ hκ, Matrix.mul_smul, one_sub_mul_self (kernelProjection_mul_self hQ hκ),
    smul_zero, Matrix.trace_zero, C_0, sub_zero, h, ← sub_eq_add_neg, modelFactor]

/-- The polynomial of a point of the smaller slice from that of the core over it. -/
theorem smul_eq_of_core (hQ : Q.det = (X - C e) * R) (hκ : κ * R.eval e = 1)
    {B : Matrix (Fin 2) (Fin 2) ℂ[X]}
    (hB : B = cubicModel e e κ Q (-η ^ 2 • kernelProjection κ e Q)) :
    (X - C e) ^ 2 • (B * C.mapMatrix (kernelProjection κ e Q)) + ((X - C e) ^ 2 - C (η ^ 2)) •
        (B * (1 - C.mapMatrix (kernelProjection κ e Q))) =
      ((X - C e) * ((X - C e) ^ 2 - C (η ^ 2))) • Q := by
  obtain ⟨h1, h2⟩ := factor_mul hQ hκ
  have h3 := smul_reduced (κ := κ) hQ
  have h4 : C.mapMatrix (kernelProjection κ e Q) * C.mapMatrix (kernelProjection κ e Q) =
      C.mapMatrix (kernelProjection κ e Q) := by
    rw [← map_mul, kernelProjection_mul_self hQ hκ]
  rw [map_sub, map_one] at h2
  rw [cubicModel_core hQ hκ, modelFactor, map_sub, map_one] at hB
  rw [map_sub, map_one] at h1
  generalize Q * (1 - C.mapMatrix (kernelProjection κ e Q)) + reduced κ e Q = F at hB h1 h2
  generalize C.mapMatrix (kernelProjection κ e Q) = P at hB h1 h2 h3 h4 ⊢
  have h5 : B * P = ((X - C e) ^ 2 - C (η ^ 2)) • reduced κ e Q := by
    rw [hB, ← h1]
    simp only [Matrix.mul_assoc, sub_mul, add_mul, Matrix.smul_mul, h4, one_mul, sub_self,
      smul_zero, zero_add, ← sub_smul, Matrix.mul_smul, sq]
  have h6 : B * (1 - P) = (X - C e) • (Q * (1 - P)) := by
    rw [hB, ← h2, mul_sub, mul_one, Matrix.mul_assoc]
    simp only [sub_mul, add_mul, Matrix.smul_mul, h4, one_mul, sub_self, smul_zero, zero_add,
      mul_sub, mul_add, Matrix.mul_smul, mul_one]
    module
  have h7 : Q = Q * P + Q * (1 - P) := by rw [← mul_add, add_sub_cancel, mul_one]
  conv_rhs => rw [h7]
  rw [h5, h6, ← h3]
  module

end Model

/-- A projection to a line from its image and its kernel. -/
theorem inv_trace_smul_eq {P M A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : P.det = 0) (hM : M * P = M)
    (hA : P * A = A) (h : M * A ≠ 0) :
    (A * (M * A)ᴴ * M).trace ≠ 0 ∧ (A * (M * A)ᴴ * M).trace⁻¹ • (A * (M * A)ᴴ * M) = P := by
  have h1 : (A * (M * A)ᴴ * M).trace ≠ 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    exact fun h0 => h (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h0)
  refine ⟨h1, ?_⟩
  have h2 := mul_mul_of_det_eq_zero hdet (A * (M * A)ᴴ * M)
  have h3 : P * (A * (M * A)ᴴ * M) = A * (M * A)ᴴ * M := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
  rw [h3, Matrix.mul_assoc, hM] at h2
  nth_rewrite 2 [h2]
  rw [smul_smul, inv_mul_cancel₀ h1, one_smul]

variable {n : ℕ}

/-- A matrix is smooth if its entries are. -/
theorem contDiffAt_matrix {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup A]
    [NormedSpace 𝕜 A] [NormedAlgebra 𝕜 ℂ] {r : ℕ∞ω} {f : A → Matrix (Fin 2) (Fin 2) ℂ} {x : A}
    (h : ∀ i j, ContDiffAt 𝕜 r (fun x => f x i j) x) : ContDiffAt 𝕜 r f x := by
  have h1 : f = fun x => ∑ i, ∑ j, f x i j • Matrix.single i j (1 : ℂ) := funext fun x => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f x)]
    simp
  rw [h1]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (h i j).smul contDiffAt_const

/-- The polynomial of a point determines it. -/
theorem slicePoint_blockPolynomial (e : ℂ) (Q : Slice (n + 1)) :
    slicePoint n e (blockPolynomial Q) = Q := by
  have h := isMonicOfDegree_blockPolynomial Q
  have h1 : (blockPolynomial Q).trace.coeff n = 0 := by
    rw [← h.coeff_det_pred]
    exact coeff_det_blockPolynomial (by omega) Q
  refine blockPolynomial_injective ?_
  rw [blockPolynomial_slicePoint h, h1]
  simp

/-- The point of the smaller slice under a point of the core, as a function of it and of the
projection. -/
theorem exists_point_of_core (hn : 1 ≤ n) (e κ η : ℂ) :
    ∃ G : Slice (n + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice n, ContDiff ℂ ω G ∧
      ∀ (Q : Slice n) (R : ℂ[X]) (y : Slice (n + 1)), (shifted e Q).det = (X - C e) * R →
        κ * R.eval e = 1 → blockPolynomial y = cubicModel e e κ (shifted e Q)
          (-η ^ 2 • kernelProjection κ e (shifted e Q)) →
        G (y, kernelProjection κ e (shifted e Q)) = Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let T : Slice (k + 1 + 1) × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun z =>
    (X - C e) ^ 2 • (blockPolynomial z.1 * C.mapMatrix z.2) + ((X - C e) ^ 2 - C (η ^ 2)) •
      (blockPolynomial z.1 * (1 - C.mapMatrix z.2))
  have hB : ∀ a b, IsSmoothFamily fun z : Slice (k + 1 + 1) × Matrix (Fin 2) (Fin 2) ℂ =>
      blockPolynomial z.1 a b := isSmoothFamily_blockPolynomial contDiff_fst
  have hP : ∀ a b, IsSmoothFamily fun z : Slice (k + 1 + 1) × Matrix (Fin 2) (Fin 2) ℂ =>
      C.mapMatrix z.2 a b := fun a b => .const ((contDiff_entry a b).comp contDiff_snd)
  have hT : ∀ a b, IsSmoothFamily fun z => T z a b := fun a b =>
    ((IsSmoothFamily.of_const _).mul (isSmoothFamily_mul hB hP a b)).add
      ((IsSmoothFamily.of_const _).mul (isSmoothFamily_mul hB
        (fun i j => (IsSmoothFamily.of_const _).sub (hP i j)) a b))
  let S : Slice (k + 1 + 1) × Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ[X] := fun z =>
    Matrix.of fun a b => taylor (-(e / (k + 1 : ℕ)))
      (((T z a b /ₘ (X - C e)) /ₘ (X - C (e + η))) /ₘ (X - C (e - η)))
  refine ⟨fun z => slicePoint k 0 (S z), contDiff_slicePoint contDiff_const fun a b =>
    (((hT a b).divByMonic contDiff_const).divByMonic contDiff_const).divByMonic
      contDiff_const |>.taylor contDiff_const, fun Q R y hQ hκ hy => ?_⟩
  have h1 : S (y, kernelProjection κ e (shifted e Q)) = blockPolynomial Q := by
    ext1 a b
    have h2 := congrFun (congrFun (smul_eq_of_core hQ hκ hy) a) b
    have h3 : T (y, kernelProjection κ e (shifted e Q)) a b =
        (X - C e) * ((X - C (e + η)) * ((X - C (e - η)) * shifted e Q a b)) := by
      refine h2.trans ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      simp only [C_add, C_sub, C_pow]
      ring
    simp only [S, Matrix.of_apply, h3, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    rw [shifted, Matrix.map_apply, taylor_taylor, neg_add_cancel, taylor_zero]
  exact (congrArg _ h1).trans (slicePoint_blockPolynomial 0 Q)

/-- Two matrices from which `inv_trace_smul_eq` recovers a projection to a line. -/
theorem mul_adjugate_ne_zero {P F F' M A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℂ} (hx : x ≠ 0)
    (hy : y ≠ 0) (htr : P.trace = 1) (hdet : P.det = 0) (hF : F.det ≠ 0) (hF' : F'.det ≠ 0)
    (hM : M = F * (x • P)) (hA : A = (F' * (y • (1 - P))).adjugate) :
    M * P = M ∧ P * A = A ∧ M * A ≠ 0 := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have h1 : (y • (1 - P)).adjugate = y • P := by
    rw [Matrix.trace_fin_two] at htr
    ext i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · simp [← htr]
    · simp
    · simp
    · simp [← htr]
  rw [Matrix.adjugate_mul_distrib, h1] at hA
  refine ⟨by rw [hM, Matrix.mul_assoc, Matrix.smul_mul, hP], by
    rw [hA, ← Matrix.mul_assoc, Matrix.mul_smul, hP], fun h => ?_⟩
  have h2 : F * ((x * y) • P) * F'.adjugate = 0 := by
    rw [← h, hM, hA]
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [← Matrix.mul_assoc P P, hP, mul_comm x]
  have h3 : IsUnit F'.adjugate.det := by
    rw [Matrix.det_adjugate]
    exact (pow_ne_zero _ hF').isUnit
  have h4 : (x * y) • P = 0 := by
    rw [← Matrix.nonsing_inv_mul_cancel_left F ((x * y) • P) hF.isUnit,
      ← Matrix.mul_nonsing_inv_cancel_right F'.adjugate (F * ((x * y) • P)) h3, h2,
      Matrix.zero_mul, Matrix.mul_zero]
  rw [(smul_eq_zero.1 h4).resolve_left (mul_ne_zero hx hy), Matrix.trace_zero] at htr
  exact zero_ne_one htr

variable {c : Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {η : ℂ}

/-- **The core determines the point of the smaller slice**, smoothly near it. -/
theorem exists_leftInverse_core (hn : 1 ≤ n) (hc : Function.Injective c) (h0 : c k₀ = 0)
    (hη : η ≠ 0) (h1 : ∀ k ≠ k₀, c k ≠ η) :
    ∃ (O : Set (Slice (n + 1))) (g : Slice (n + 1) → Slice n), IsOpen O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ Q ∈ fibre n c, ∀ y, y = cubicChart (place c) 0 (rootWeight c k₀)
        (Q, -η ^ 2 • kernelProjection (rootWeight c k₀) (place c) (shifted (place c) Q)) →
          y ∈ O ∧ g y = Q := by
  obtain ⟨G, hG, hG'⟩ := exists_point_of_core hn (place c) (rootWeight c k₀) η
  have hκ := rootWeight_mul_eval (k₀ := k₀) hc
  have hR : (∏ k ∈ Finset.univ.erase k₀, (X - C (c k + place c))).eval (place c + η) ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    rw [eval_sub, eval_X, eval_C, add_comm (place c), add_sub_add_right_eq_sub]
    exact sub_ne_zero.2 (h1 k (Finset.ne_of_mem_erase hk)).symm
  rw [h0, zero_add] at hκ
  set e := place c
  set κ := rootWeight c k₀
  set R := ∏ k ∈ Finset.univ.erase k₀, (X - C (c k + e)) with hRdef
  let M : Slice (n + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun y => value e (blockPolynomial y)
  let A : Slice (n + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    (value (e + η) (blockPolynomial y)).adjugate
  let N : Slice (n + 1) → Matrix (Fin 2) (Fin 2) ℂ := fun y => A y * (M y * A y)ᴴ * M y
  have hval : ∀ x : ℂ, ContDiff ℝ ∞ fun y : Slice (n + 1) => value x (blockPolynomial y) :=
    fun x => contDiff_iff_contDiffAt.2 fun y => contDiffAt_matrix fun i j =>
      (((isSmoothFamily_blockPolynomial contDiff_id i j).eval contDiff_const).restrict_scalars
        ℝ).contDiffAt.of_le le_top
  have hM : ContDiff ℝ ∞ M := hval e
  have hent : ∀ (i j : Fin 2), ContDiff ℝ ∞ fun m : Matrix (Fin 2) (Fin 2) ℂ => m i j :=
    fun i j => ((contDiff_entry i j).restrict_scalars ℝ).of_le le_top
  have hA : ContDiff ℝ ∞ A := contDiff_iff_contDiffAt.2 fun y => contDiffAt_matrix fun i j => by
    simp only [A, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact ((hent 1 1).comp (hval _)).contDiffAt
    · exact ((hent 0 1).comp (hval _)).neg.contDiffAt
    · exact ((hent 1 0).comp (hval _)).neg.contDiffAt
    · exact ((hent 0 0).comp (hval _)).contDiffAt
  have hN : ContDiff ℝ ∞ N := (hA.mul (contDiff_iff_contDiffAt.2 fun y => contDiffAt_matrix
    fun i j => (Complex.conjCLE.contDiff.comp ((hent j i).comp (hM.mul hA))).contDiffAt)).mul hM
  have htr : ContDiff ℝ ∞ fun y => (N y).trace := by
    simp only [Matrix.trace_fin_two]
    exact ((hent 0 0).comp hN).add ((hent 1 1).comp hN)
  refine ⟨{y | (N y).trace ≠ 0}, fun y => G (y, (N y).trace⁻¹ • N y), ?_, ?_, ?_⟩
  · exact isOpen_ne_fun htr.continuous continuous_const
  · exact ((hG.restrict_scalars ℝ).of_le le_top).comp_contDiffOn
      (contDiff_id.contDiffOn.prodMk ((htr.contDiffOn.inv fun y hy => hy).smul hN.contDiffOn))
  · intro Q hQ y hy
    have hdet := det_shifted_eq_mul hn hQ k₀
    have hB := blockPolynomial_cubicChart hn hc hQ k₀
      (-η ^ 2 • kernelProjection κ e (shifted e Q))
    rw [h0, zero_add] at hdet hB
    rw [← hy] at hB
    have hv := value_cubicModel (m := -η ^ 2 • kernelProjection κ e (shifted e Q)) hdet hκ
    rw [← hB, Matrix.mul_smul, one_sub_mul_self (kernelProjection_mul_self hdet hκ), smul_zero,
      Matrix.trace_zero] at hv
    have hF : ∀ x : ℂ, (value x (modelFactor κ e (shifted e Q))).det = R.eval x := fun x => by
      rw [det_value, modelFactor, det_factor hdet hκ]
    obtain ⟨e1, e2, e3⟩ := mul_adjugate_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hη)) hη
      (trace_kernelProjection hdet hκ) (det_kernelProjection hdet)
      (by
        rw [hF]
        exact right_ne_zero_of_mul_eq_one hκ : (value e (modelFactor κ e (shifted e Q))).det ≠ 0)
      (by rwa [hF] : (value (e + η) (modelFactor κ e (shifted e Q))).det ≠ 0) (M := M y) (A := A y)
      (by simpa using hv 0) (congrArg Matrix.adjugate ((hv η).trans (congrArg _ (by module))))
    obtain ⟨e4, e5⟩ := inv_trace_smul_eq (det_kernelProjection hdet) e1 e2 e3
    refine ⟨e4, ?_⟩
    change G (y, (A y * (M y * A y)ᴴ * M y).trace⁻¹ • (A y * (M y * A y)ᴴ * M y)) = Q
    rw [e5]
    exact hG' Q R y hdet hκ hB

end SeidelSmith

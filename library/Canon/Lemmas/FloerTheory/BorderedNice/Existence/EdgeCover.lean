/-
The proper map of the disc onto the strip with prescribed points over the two ends.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.CellGeometry
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The edge cover of a disc

On the closed unit disc the sum `r + ∑ cᵢ · i (aᵢ + z) / (aᵢ - z)`, with positive weights and `r`
real, takes the open disc to the upper half-plane and the circle without the poles to the real
line, and its degree is the number of the poles.  Its logarithm over `π i` is a proper map onto
the strip that goes to `-∞` at the poles and to `+∞` at the zeros.  For one or two poles the
weights can be chosen so that the zeros are given points that alternate with the poles.

## Main definitions

* `FloerTheory.BorderedNice.EdgeCover.IsEdgeCover`: the properties of such a map.

## Main results

* `FloerTheory.BorderedNice.EdgeCover.exists_isEdgeCover`: existence for one or two sides.
-/

open Set Filter Metric Polynomial
open scoped Real Topology

noncomputable section

namespace FloerTheory.BorderedNice.EdgeCover

/-- The map `v` of the closed disc is a proper map of degree `m` onto the strip: it goes to `-∞`
at the even corners and to `+∞` at the odd ones, and each edge after an even corner goes onto the
line over `1`, each other one onto the line over `0`. -/
structure IsEdgeCover (m : ℕ) (θ : ℕ → ℝ) (v : ℂ → ℂ) : Prop where
  /-- It is continuous off the corners. -/
  continuousOn : ContinuousOn v
    (closedBall 0 1 \ ((fun i => circlePoint (θ i)) '' Iio (2 * m)))
  /-- It is holomorphic inside. -/
  differentiableOn : DifferentiableOn ℂ v (ball 0 1)
  /-- The open disc lies over the open strip. -/
  re_mem : ∀ z ∈ ball (0 : ℂ) 1, (v z).re ∈ Ioo (0 : ℝ) 1
  /-- The edges after the even corners lie over `1`. -/
  re_one : ∀ i < m, ∀ s ∈ Ioo (θ (2 * i)) (θ (2 * i + 1)), (v (circlePoint s)).re = 1
  /-- The other edges lie over `0`. -/
  re_zero : ∀ i < m, ∀ s ∈ Ioo (θ (2 * i + 1)) (θ (2 * i + 2)), (v (circlePoint s)).re = 0
  /-- Each edge after an even corner goes one to one onto its line. -/
  one_line : ∀ i < m, ∀ t : ℝ,
    ∃! s, s ∈ Ioo (θ (2 * i)) (θ (2 * i + 1)) ∧ v (circlePoint s) = 1 + t * Complex.I
  /-- Each other edge goes one to one onto its line. -/
  zero_line : ∀ i < m, ∀ t : ℝ,
    ∃! s, s ∈ Ioo (θ (2 * i + 1)) (θ (2 * i + 2)) ∧ v (circlePoint s) = t * Complex.I
  /-- It goes to `-∞` at the even corners. -/
  tendsto_bot : ∀ i < m, Tendsto (fun z => (v z).im)
    (𝓝[closedBall 0 1 \ {circlePoint (θ (2 * i))}] circlePoint (θ (2 * i))) atBot
  /-- It goes to `+∞` at the odd corners. -/
  tendsto_top : ∀ i < m, Tendsto (fun z => (v z).im)
    (𝓝[closedBall 0 1 \ {circlePoint (θ (2 * i + 1))}] circlePoint (θ (2 * i + 1))) atTop
  /-- It has degree `m`. -/
  degree : ∃ B : Set ℂ, B.Finite ∧
    ∀ p, p.re ∈ Ioo (0 : ℝ) 1 → p ∉ B → {z | z ∈ ball (0 : ℂ) 1 ∧ v z = p}.ncard = m

/-! ### The sum of Cayley transforms -/

/-- The Cayley transform with its pole at `a`. -/
def poleTerm (a z : ℂ) : ℂ :=
  Complex.I * (a + z) / (a - z)

/-- Its imaginary part. -/
theorem im_poleTerm {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    (poleTerm a z).im = (1 - ‖z‖ ^ 2) / ‖a - z‖ ^ 2 := by
  have h := Complex.sq_norm a
  rw [ha, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.sq_norm, poleTerm, Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  linarith

/-- On the circle it is minus the cotangent of half the angle from the pole. -/
theorem poleTerm_circlePoint {α s : ℝ} (h : Real.sin ((s - α) / 2) ≠ 0) :
    poleTerm (circlePoint α) (circlePoint s) =
      ((-(Real.cos ((s - α) / 2) / Real.sin ((s - α) / 2)) : ℝ) : ℂ) := by
  have e1 : circlePoint α = circlePoint ((α + s) / 2) *
      ((Real.cos ((s - α) / 2) : ℂ) - (Real.sin ((s - α) / 2) : ℂ) * Complex.I) := by
    rw [circlePoint, circlePoint,
      show (Real.cos ((s - α) / 2) : ℂ) - (Real.sin ((s - α) / 2) : ℂ) * Complex.I =
        Complex.exp (((-((s - α) / 2) : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I]; simp [sub_eq_add_neg], ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : circlePoint s = circlePoint ((α + s) / 2) *
      ((Real.cos ((s - α) / 2) : ℂ) + (Real.sin ((s - α) / 2) : ℂ) * Complex.I) := by
    rw [circlePoint, circlePoint,
      show (Real.cos ((s - α) / 2) : ℂ) + (Real.sin ((s - α) / 2) : ℂ) * Complex.I =
        Complex.exp (((((s - α) / 2) : ℝ) : ℂ) * Complex.I) by
        rw [Complex.exp_mul_I]; simp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : circlePoint ((α + s) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hs : (Real.sin ((s - α) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
  generalize hC : Real.cos ((s - α) / 2) = C at *
  generalize hS : Real.sin ((s - α) / 2) = S at *
  generalize circlePoint ((α + s) / 2) = M at *
  rw [poleTerm, e1, e2, ← mul_add, ← mul_sub]
  push_cast
  have hd : M * ((C : ℂ) - S * Complex.I - (C + S * Complex.I)) ≠ 0 := by
    refine mul_ne_zero hm ?_
    rw [show (C : ℂ) - S * Complex.I - (C + S * Complex.I) = -2 * (S * Complex.I) by ring]
    simp [hs, Complex.I_ne_zero]
  rw [div_eq_iff hd]
  field_simp
  ring

variable {m : ℕ} (a : Fin m → ℂ) (c : Fin m → ℝ) (r : ℝ)

/-- The weighted sum. -/
def poleSum (z : ℂ) : ℂ :=
  r + ∑ i, (c i : ℂ) * poleTerm (a i) z

/-- The denominator. -/
def denom : ℂ[X] :=
  ∏ i, (Polynomial.C (a i) - Polynomial.X)

/-- The numerator of the sum less `y`. -/
def numer (y : ℂ) : ℂ[X] :=
  Polynomial.C ((r : ℂ) - y) * denom a +
    ∑ i, Polynomial.C ((c i : ℂ) * Complex.I) *
      ((Polynomial.C (a i) + Polynomial.X) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) - Polynomial.X))

/-- The numerator at different values. -/
theorem numer_eq (y : ℂ) : numer a c r y = numer a c r 0 - Polynomial.C y * denom a := by
  simp only [numer, sub_zero, map_sub]
  ring

/-- The numerator is the difference times the denominator off the poles. -/
theorem eval_numer (y : ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    (numer a c r y).eval z = (poleSum a c r z - y) * (denom a).eval z := by
  have h0 : ∀ i, a i - z ≠ 0 := fun i => sub_ne_zero.2 (hz i).symm
  simp only [numer, denom, poleSum, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod,
    eval_sub, eval_X]
  rw [show ((r : ℂ) + ∑ i, (c i : ℂ) * poleTerm (a i) z - y) * ∏ i, (a i - z) =
    ((r : ℂ) - y) * ∏ i, (a i - z) + ∑ i, (c i : ℂ) * poleTerm (a i) z * ∏ j, (a j - z) by
    rw [← Finset.sum_mul]; ring]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j => a j - z) (Finset.mem_univ i), poleTerm]
  have := h0 i
  field_simp

/-- The degree is at most the number of poles. -/
theorem natDegree_numer_le (y : ℂ) : (numer a c r y).natDegree ≤ m := by
  have h1 : ∀ b : ℂ, (Polynomial.C b - Polynomial.X).natDegree ≤ 1 := fun b =>
    (natDegree_sub_le _ _).trans (by simp)
  have h2 : ∀ b : ℂ, (Polynomial.C b + Polynomial.X).natDegree ≤ 1 := fun b =>
    (natDegree_add_le _ _).trans (by simp)
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans ?_) ?_)
  · refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 (a i)).trans ?_)
    simp
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
    refine natDegree_mul_le.trans ((add_le_add (h2 _) ((natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun j _ => h1 (a j)))).trans ?_)
    have := i.isLt
    simp
    omega

variable {a c r}

/-- The coefficient of the top degree. -/
theorem coeff_numer (y : ℂ) :
    (numer a c r y).coeff m = (-1) ^ m * ((r : ℂ) - y - Complex.I * ∑ i, (c i : ℂ)) := by
  have h1 : ∀ (s : Finset (Fin m)) (n : ℕ), s.card = n →
      (∏ j ∈ s, (Polynomial.C (a j) - Polynomial.X)).coeff n = (-1) ^ n := fun s n hn => by
    have h := coeff_prod_of_natDegree_le s (fun j => Polynomial.C (a j) - Polynomial.X) 1
      fun j _ => (natDegree_sub_le _ _).trans (by simp)
    rw [mul_one] at h
    rw [← hn, h]
    simp
  have h2 : ∀ i, ((Polynomial.C (a i) + Polynomial.X) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) - Polynomial.X)).coeff m =
        -(-1 : ℂ) ^ m := fun i => by
    have hm : 1 + (m - 1) = m := by have := i.isLt; omega
    have hcard : (Finset.univ.erase i).card = m - 1 := by simp
    have d1 : (Polynomial.C (a i) + Polynomial.X).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp
    have d2 : (∏ j ∈ Finset.univ.erase i, (Polynomial.C (a j) - Polynomial.X)).natDegree ≤
        m - 1 := by
      refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ =>
        (natDegree_sub_le _ _).trans ?_).trans ?_)
      · simp
      · simp
    have key := coeff_mul_add_eq_of_natDegree_le d1 d2
    rw [hm] at key
    rw [key, h1 _ _ hcard]
    conv_rhs => rw [← hm, pow_add]
    simp
  simp only [numer, coeff_add, coeff_C_mul, finsetSum_coeff, h2,
    show (denom a).coeff m = (-1) ^ m from h1 Finset.univ m (by simp)]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

section Distinct

variable (hai : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) (hc : ∀ i, 0 < c i)
include hai ha0 hc

/-- The numerator does not vanish at a pole. -/
theorem eval_numer_pole (y : ℂ) (k : Fin m) : (numer a c r y).eval (a k) ≠ 0 := by
  simp only [numer, denom, eval_add, eval_mul, eval_C, eval_finsetSum, eval_prod, eval_sub,
    eval_X]
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero, zero_add,
    Finset.sum_eq_single k (fun i _ hik => ?_) (by simp)]
  · refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (hc k).ne') Complex.I_ne_zero)
      (mul_ne_zero (by simpa [← two_mul] using ha0 k) (Finset.prod_ne_zero_iff.2 fun j hj => ?_))
    exact sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (hai e)
  · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hik, Finset.mem_univ k⟩) (sub_self _),
      mul_zero, mul_zero]

/-- The numerator is not the zero polynomial. -/
theorem numer_ne_zero (hm : 0 < m) (y : ℂ) : numer a c r y ≠ 0 := fun h =>
  eval_numer_pole (r := r) hai ha0 hc y ⟨0, hm⟩ (by rw [h, eval_zero])

/-- A set on which the sum is constant has at most as many points as there are poles. -/
theorem card_le_of_eq (hm : 0 < m) (y : ℂ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, (∀ i, z ≠ a i) ∧ poleSum a c r z = y) : s.card ≤ m := by
  refine le_trans ?_ (natDegree_numer_le a c r y)
  refine card_le_degree_of_subset_roots fun z hz => ?_
  rw [mem_roots (numer_ne_zero hai ha0 hc hm y), IsRoot.def, eval_numer a c r y (hs z hz).1,
    (hs z hz).2, sub_self, zero_mul]

/-- The Wronskian of numerator and denominator is not zero. -/
theorem wronskian_ne_zero (hm : 0 < m) :
    derivative (numer a c r 0) * denom a - numer a c r 0 * derivative (denom a) ≠ 0 := fun h => by
  have hsplit := Finset.mul_prod_erase Finset.univ
    (fun i => Polynomial.C (a i) - Polynomial.X) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  have he := congrArg (eval (a ⟨0, hm⟩)) h
  rw [eval_zero, eval_sub, eval_mul, eval_mul, denom, ← hsplit] at he
  simp [derivative_mul, eval_numer_pole hai ha0 hc, Finset.prod_eq_zero_iff, eval_prod,
    sub_eq_zero] at he
  obtain ⟨i, hi, e⟩ := he
  exact hi (hai e)

end Distinct

/-! ### The strip -/

/-- The point of the strip over a point of the upper half-plane. -/
def stripValue (w : ℂ) : ℂ :=
  Complex.log w / (π * Complex.I)

/-- Its two coordinates. -/
theorem stripValue_re_im (w : ℂ) :
    (stripValue w).re = w.arg / π ∧ (stripValue w).im = -Real.log ‖w‖ / π := by
  constructor <;>
    simp [stripValue, Complex.div_re, Complex.div_im, Complex.log_re, Complex.log_im,
      Complex.normSq] <;> field_simp

/-- The exponential inverts it. -/
theorem exp_stripValue {w : ℂ} (hw : w ≠ 0) : Complex.exp (π * Complex.I * stripValue w) = w := by
  rw [stripValue, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), Complex.exp_log hw]

/-- It inverts the exponential over the strip. -/
theorem stripValue_exp {p : ℂ} (hp : p.re ∈ Icc (0 : ℝ) 1) :
    stripValue (Complex.exp (π * Complex.I * p)) = p := by
  have h : (π * Complex.I * p : ℂ).im = π * p.re := by simp
  rw [stripValue, Complex.log_exp (by rw [h]; nlinarith [Real.pi_pos, hp.1])
    (by rw [h]; nlinarith [Real.pi_pos, hp.2]), mul_div_cancel_left₀]
  simp [Real.pi_ne_zero]

/-! ### The cover -/

/-- The weights and the constant make a sum with the given corners. -/
structure IsWeights (m : ℕ) (θ : ℕ → ℝ) (c : Fin m → ℝ) (r : ℝ) : Prop where
  /-- There is a pole. -/
  pos : 0 < m
  /-- The weights are positive. -/
  weight_pos : ∀ i, 0 < c i
  /-- The corners increase. -/
  lt_succ : ∀ i < 2 * m, θ i < θ (i + 1)
  /-- They go once round. -/
  last : θ (2 * m) = θ 0 + 2 * π
  /-- The odd corners are zeros. -/
  zero : ∀ i < m,
    poleSum (fun j : Fin m => circlePoint (θ (2 * j))) c r (circlePoint (θ (2 * i + 1))) = 0

/-- The real function on the angles. -/
def angleFun (θ : ℕ → ℝ) (c : Fin m → ℝ) (r : ℝ) (s : ℝ) : ℝ :=
  r + ∑ j, c j * -(Real.cos ((s - θ (2 * j)) / 2) / Real.sin ((s - θ (2 * j)) / 2))

/-- Its period is a turn. -/
theorem angleFun_sub_two_pi (θ : ℕ → ℝ) (c : Fin m → ℝ) (r : ℝ) (s : ℝ) :
    angleFun θ c r (s - 2 * π) = angleFun θ c r s := by
  simp only [angleFun]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (s - 2 * π - θ (2 * j)) / 2 = (s - θ (2 * j)) / 2 - π by ring, Real.cos_sub_pi,
    Real.sin_sub_pi, neg_div_neg_eq]

/-- Off the poles it is the sum on the circle. -/
theorem poleSum_circlePoint {θ : ℕ → ℝ} {c : Fin m → ℝ} {r s : ℝ}
    (h : ∀ j : Fin m, Real.sin ((s - θ (2 * j)) / 2) ≠ 0) :
    poleSum (fun j : Fin m => circlePoint (θ (2 * j))) c r (circlePoint s) =
      (angleFun θ c r s : ℂ) := by
  simp only [poleSum, angleFun, Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poleTerm_circlePoint (h j), ← Complex.ofReal_mul]

/-- The points at the even angles, where the poles are. -/
abbrev poleAt (θ : ℕ → ℝ) (j : Fin m) : ℂ :=
  circlePoint (θ (2 * (j : ℕ)))

namespace IsWeights

variable {θ : ℕ → ℝ} {c : Fin m → ℝ} {r : ℝ} (W : IsWeights m θ c r)
include W

/-- The corners are increasing. -/
theorem lt_of_lt {i j : ℕ} (hij : i < j) (hj : j ≤ 2 * m) : θ i < θ j := by
  induction j, hij using Nat.le_induction with
  | base => exact W.lt_succ i (by omega)
  | succ k hk ih => exact (ih (by omega)).trans (W.lt_succ k (by omega))

/-- The same, not strict. -/
theorem le_of_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * m) : θ i ≤ θ j := by
  rcases hij.lt_or_eq with h | rfl
  exacts [(W.lt_of_lt h hj).le, le_rfl]

/-- Different angles of one turn give different points. -/
theorem circlePoint_inj {s t : ℝ} (hs : s ∈ Ico (θ 0) (θ (2 * m)))
    (ht : t ∈ Ico (θ 0) (θ (2 * m))) (h : circlePoint s = circlePoint t) : s = t := by
  rw [W.last] at hs ht
  exact circlePoint_injOn (b := max s t) (max_lt hs.2 ht.2)
    ⟨hs.1, le_max_left s t⟩ ⟨ht.1, le_max_right s t⟩ h

/-- A corner lies in the turn. -/
theorem mem_turn {i : ℕ} (hi : i < 2 * m) : θ i ∈ Ico (θ 0) (θ (2 * m)) :=
  ⟨W.le_of_le (Nat.zero_le i) hi.le, W.lt_of_lt hi le_rfl⟩

/-- Corners are distinct points. -/
theorem corner_inj {i j : ℕ} (hi : i < 2 * m) (hj : j < 2 * m)
    (h : circlePoint (θ i) = circlePoint (θ j)) : i = j := by
  have e := W.circlePoint_inj (W.mem_turn hi) (W.mem_turn hj) h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  exacts [(W.lt_of_lt hlt hj.le).ne e, (W.lt_of_lt hlt hi.le).ne e.symm]

/-- The poles are distinct. -/
theorem injective_pole : Function.Injective (poleAt θ : Fin m → ℂ) := fun i j h => by
  have := W.corner_inj (i := 2 * i) (j := 2 * j) (by omega) (by omega) h
  exact Fin.ext (by omega)

/-- Off the poles of the turn the half angle from a pole has non-zero sine. -/
theorem sin_ne_zero {s : ℝ} (hs : s ∈ Icc (θ 0) (θ (2 * m)))
    (h : ∀ i ≤ m, s ≠ θ (2 * i)) (j : Fin m) : Real.sin ((s - θ (2 * j)) / 2) ≠ 0 := fun h0 => by
  have hj := W.mem_turn (i := 2 * j) (by omega)
  have h1 : s ≠ θ 0 := by simpa using h 0 (Nat.zero_le m)
  have h2 := h m le_rfl
  have hl := W.last
  have := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [lt_of_le_of_ne hs.1 (Ne.symm h1), hj.2])
    (by linarith [lt_of_le_of_ne hs.2 h2, hj.1])).1 h0
  exact h j (by omega) (by linarith)

/-- A point between two neighbouring corners is no pole. -/
theorem ne_pole {i : ℕ} (hi : i < 2 * m) {s : ℝ} (hs : s ∈ Ioo (θ i) (θ (i + 1)))
    (l : ℕ) (hl : l ≤ m) : s ≠ θ (2 * l) := fun e => by
  rcases le_or_gt (2 * l) i with h | h
  · exact (e ▸ hs.1).not_ge (W.le_of_le h hi.le)
  · exact (e ▸ hs.2).not_ge (W.le_of_le (show i + 1 ≤ 2 * l by omega) (by omega))

/-- On an edge the sum is the real function. -/
theorem poleSum_edge {i : ℕ} (hi : i < 2 * m) {s : ℝ} (hs : s ∈ Ioo (θ i) (θ (i + 1))) :
    poleSum (poleAt θ) c r (circlePoint s) = (angleFun θ c r s : ℂ) :=
  poleSum_circlePoint (W.sin_ne_zero ⟨(W.le_of_le (Nat.zero_le i) hi.le).trans hs.1.le,
    hs.2.le.trans (W.le_of_le (show i + 1 ≤ 2 * m by omega) le_rfl)⟩ (W.ne_pole hi hs))

/-- The real function vanishes at the odd corners. -/
theorem angleFun_zero {i : ℕ} (hi : i < m) : angleFun θ c r (θ (2 * i + 1)) = 0 := by
  have h := poleSum_circlePoint (c := c) (r := r) (W.sin_ne_zero
    (Ico_subset_Icc_self (W.mem_turn (i := 2 * i + 1) (by omega))) fun l hl e => by
      rcases lt_or_ge (2 * l) (2 * i + 1) with h | h
      · exact (W.lt_of_lt h (by omega)).ne e.symm
      · exact (W.lt_of_lt (show 2 * i + 1 < 2 * l by omega) (by omega)).ne e)
  rw [W.zero i hi] at h
  exact (Complex.ofReal_eq_zero.1 h.symm)

omit W in
/-- The real function is continuous off the poles. -/
theorem continuousAt_angleFun {s : ℝ} (h : ∀ j : Fin m, Real.sin ((s - θ (2 * j)) / 2) ≠ 0) :
    ContinuousAt (angleFun θ c r) s := by
  unfold angleFun
  refine continuousAt_const.add (tendsto_finsetSum _ fun j _ => ?_)
  exact (continuousAt_const.mul (((by fun_prop : Continuous fun u : ℝ =>
    Real.cos ((u - θ (2 * j)) / 2)).continuousAt.div (by fun_prop : Continuous fun u : ℝ =>
      Real.sin ((u - θ (2 * j)) / 2)).continuousAt (h j)).neg))

/-- To the right of a pole the real function is very negative, to the left very positive. -/
theorem tendsto_angleFun (j : Fin m) :
    Tendsto (angleFun θ c r) (𝓝[>] θ (2 * j)) atBot ∧
      Tendsto (angleFun θ c r) (𝓝[<] θ (2 * j)) atTop := by
  set β := θ (2 * j) with hβ
  set rest : ℝ → ℝ := fun s => r + ∑ i ∈ Finset.univ.erase j,
    c i * -(Real.cos ((s - θ (2 * i)) / 2) / Real.sin ((s - θ (2 * i)) / 2))
  have hne : ∀ i ∈ Finset.univ.erase j, Real.sin ((β - θ (2 * i)) / 2) ≠ 0 := fun i hi h0 => by
    have h1 := W.mem_turn (i := 2 * i) (by omega)
    have h2 := W.mem_turn (i := 2 * j) (by omega)
    have hl := W.last
    have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h2.1, h1.2])
      (by linarith [h2.2, h1.1])).1 h0
    have := W.corner_inj (i := 2 * i) (j := 2 * j) (by omega) (by omega)
      (congrArg circlePoint (by linarith : θ (2 * i) = θ (2 * j)))
    exact (Finset.mem_erase.1 hi).1 (Fin.ext (by omega))
  have hrest : Tendsto rest (𝓝 β) (𝓝 (rest β)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun i hi =>
      (continuousAt_const.mul (((by fun_prop : Continuous fun u : ℝ =>
        Real.cos ((u - θ (2 * i)) / 2)).continuousAt.div (by fun_prop : Continuous fun u : ℝ =>
          Real.sin ((u - θ (2 * i)) / 2)).continuousAt (hne i hi)).neg)).tendsto)
  have heq : angleFun θ c r = fun s =>
      rest s + c j * -(Real.cos ((s - β) / 2) / Real.sin ((s - β) / 2)) := funext fun s => by
    simp only [angleFun, rest, hβ]
    rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hsin : Tendsto (fun s => Real.sin ((s - β) / 2)) (𝓝 β) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun s : ℝ => Real.sin ((s - β) / 2)).tendsto β
  have hcos : Tendsto (fun s => Real.cos ((s - β) / 2)) (𝓝 β) (𝓝 1) := by
    simpa using (by fun_prop : Continuous fun s : ℝ => Real.cos ((s - β) / 2)).tendsto β
  rw [heq]
  constructor
  · have h0 : Tendsto (fun s => Real.sin ((s - β) / 2)) (𝓝[>] β) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hsin.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show β < β + 1 by linarith)] with s hs
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1])
        (by linarith [hs.2, Real.pi_gt_three])
    have h1 := (hcos.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos h0.inv_tendsto_nhdsGT_zero
    refine (hrest.mono_left nhdsWithin_le_nhds).add_atBot ?_
    simp only [div_eq_mul_inv]
    exact (tendsto_neg_atTop_atBot.comp h1).const_mul_atBot (W.weight_pos j)
  · have h0 : Tendsto (fun s => Real.sin ((s - β) / 2)) (𝓝[<] β) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hsin.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show β - 1 < β by linarith)] with s hs
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2])
        (by linarith [hs.1, Real.pi_gt_three])
    have h1 := (hcos.mono_left nhdsWithin_le_nhds).pos_mul_atBot one_pos h0.inv_tendsto_nhdsLT_zero
    refine (hrest.mono_left nhdsWithin_le_nhds).add_atTop ?_
    simp only [div_eq_mul_inv]
    exact (tendsto_neg_atBot_atTop.comp h1).const_mul_atTop (W.weight_pos j)

/-- Every negative number is a value on an edge after a pole. -/
theorem exists_neg {i : ℕ} (hi : i < m) {y : ℝ} (hy : y < 0) :
    ∃ s ∈ Ioo (θ (2 * i)) (θ (2 * i + 1)), angleFun θ c r s = y := by
  have hlt := W.lt_succ (2 * i) (by omega)
  obtain ⟨s₀, hs₀, hys⟩ := (((W.tendsto_angleFun ⟨i, hi⟩).1.eventually
    (eventually_le_atBot y)).and (Ioo_mem_nhdsGT hlt)).exists.imp fun s h => And.intro h.2 h.1
  have hcont : ContinuousOn (angleFun θ c r) (Icc s₀ (θ (2 * i + 1))) := fun s hs => by
    refine (continuousAt_angleFun (W.sin_ne_zero ⟨?_, ?_⟩ fun l hl e => ?_)).continuousWithinAt
    · exact (W.le_of_le (Nat.zero_le _) (by omega)).trans (hs₀.1.le.trans hs.1)
    · exact hs.2.trans (W.le_of_le (show 2 * i + 1 ≤ 2 * m by omega) le_rfl)
    · rcases lt_or_ge (2 * l) (2 * i + 1) with h | h
      · exact (e ▸ (hs₀.1.trans_le hs.1)).not_ge
          (W.le_of_le (show 2 * l ≤ 2 * i by omega) (by omega))
      · exact (e ▸ hs.2).not_gt (W.lt_of_lt (show 2 * i + 1 < 2 * l by omega) (by omega))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hs₀.2.le hcont
    ⟨hys, by rw [W.angleFun_zero hi]; exact hy.le⟩
  exact ⟨s, ⟨hs₀.1.trans_le hs.1,
    lt_of_le_of_ne hs.2 fun e => hy.ne (by rw [← he, e, W.angleFun_zero hi])⟩, he⟩

/-- Every positive number is a value on an edge before a pole. -/
theorem exists_pos {i : ℕ} (hi : i < m) {y : ℝ} (hy : 0 < y) :
    ∃ s ∈ Ioo (θ (2 * i + 1)) (θ (2 * i + 2)), angleFun θ c r s = y := by
  have hlt := W.lt_succ (2 * i + 1) (by omega)
  have htop : Tendsto (angleFun θ c r) (𝓝[<] θ (2 * i + 2)) atTop := by
    rcases (show i + 1 < m ∨ i + 1 = m by omega) with h | h
    · exact (W.tendsto_angleFun ⟨i + 1, h⟩).2
    · rw [show 2 * i + 2 = 2 * m by omega, W.last]
      have hshift : Tendsto (fun s => s - 2 * π) (𝓝[<] (θ 0 + 2 * π)) (𝓝[<] θ 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => ?_⟩
        · simpa using ((continuous_sub_right (2 * π)).tendsto (θ 0 + 2 * π)).mono_left
            nhdsWithin_le_nhds
        · simp only [mem_Iio] at hs ⊢
          linarith
      refine ((W.tendsto_angleFun ⟨0, W.pos⟩).2.comp hshift).congr fun s => ?_
      exact angleFun_sub_two_pi θ c r s
  obtain ⟨s₀, hs₀, hys⟩ := ((htop.eventually (eventually_ge_atTop y)).and
    (Ioo_mem_nhdsLT hlt)).exists.imp fun s h => And.intro h.2 h.1
  have hcont : ContinuousOn (angleFun θ c r) (Icc (θ (2 * i + 1)) s₀) := fun s hs => by
    refine (continuousAt_angleFun (W.sin_ne_zero ⟨?_, ?_⟩ fun l hl e => ?_)).continuousWithinAt
    · exact (W.le_of_le (Nat.zero_le _) (by omega)).trans hs.1
    · exact hs.2.trans (hs₀.2.le.trans (W.le_of_le (show 2 * i + 2 ≤ 2 * m by omega) le_rfl))
    · rcases lt_or_ge (2 * l) (2 * i + 2) with h | h
      · exact (e ▸ hs.1).not_gt (W.lt_of_lt (show 2 * l < 2 * i + 1 by omega) (by omega))
      · exact (e ▸ hs.2.trans_lt hs₀.2).not_ge (W.le_of_le h (by omega))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hs₀.1.le hcont
    ⟨by rw [W.angleFun_zero hi]; exact hy.le, hys⟩
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun e => hy.ne (by rw [← he, ← e, W.angleFun_zero hi]),
    hs.2.trans_lt hs₀.2⟩, he⟩

/-- At most `m` angles of the turn off the poles have the same value. -/
theorem card_angles_le (y : ℝ) (s : Finset ℝ)
    (hs : ∀ u ∈ s, u ∈ Ico (θ 0) (θ (2 * m)) ∧ (∀ i ≤ m, u ≠ θ (2 * i)) ∧
      angleFun θ c r u = y) : s.card ≤ m := by
  classical
  have hinj : InjOn circlePoint (s : Set ℝ) := fun u hu w hw e =>
    W.circlePoint_inj (hs u hu).1 (hs w hw).1 e
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_eq (c := c) (r := r) W.injective_pole (fun _ => Complex.exp_ne_zero _)
    W.weight_pos W.pos (y : ℂ) _ fun z hz => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨h1, h2, h3⟩ := hs u hu
  refine ⟨fun i e => h2 i (by omega) (W.circlePoint_inj h1 (W.mem_turn (by omega)) e), ?_⟩
  rw [poleSum_circlePoint (W.sin_ne_zero (Ico_subset_Icc_self h1) h2), h3]

/-- On every edge a value of the wrong sign would be taken once too often. -/
theorem edge_unique {e : ℕ} (he : e ≤ 1) {y : ℝ}
    (hex : ∀ i < m, ∃ s ∈ Ioo (θ (2 * i + e)) (θ (2 * i + e + 1)), angleFun θ c r s = y)
    {l : ℕ} (hl : l < 2 * m) {u : ℝ} (hu : u ∈ Ioo (θ l) (θ (l + 1)))
    (hy : angleFun θ c r u = y) :
    ∃ i < m, l = 2 * i + e ∧
      ∀ s ∈ Ioo (θ (2 * i + e)) (θ (2 * i + e + 1)), angleFun θ c r s = y → s = u := by
  classical
  choose f hf hfy using fun i : Fin m => hex i i.2
  have hmem : ∀ {l : ℕ}, l < 2 * m → ∀ {u : ℝ}, u ∈ Ioo (θ l) (θ (l + 1)) →
      angleFun θ c r u = y → u ∈ Ico (θ 0) (θ (2 * m)) ∧ (∀ i ≤ m, u ≠ θ (2 * i)) ∧
        angleFun θ c r u = y := fun {l} hl {u} hu hy =>
    ⟨⟨(W.le_of_le (Nat.zero_le l) hl.le).trans hu.1.le,
      hu.2.trans_le (W.le_of_le (show l + 1 ≤ 2 * m by omega) le_rfl)⟩, W.ne_pole hl hu, hy⟩
  have hsame : ∀ {l l' : ℕ}, l < 2 * m → l' < 2 * m → ∀ {u : ℝ}, u ∈ Ioo (θ l) (θ (l + 1)) →
      u ∈ Ioo (θ l') (θ (l' + 1)) → l = l' := fun {l l'} hl hl' {u} h h' => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with q | q
    · exact lt_irrefl u (h.2.trans_le ((W.le_of_le q hl'.le).trans h'.1.le))
    · exact lt_irrefl u (h'.2.trans_le ((W.le_of_le q hl.le).trans h.1.le))
  have hfinj : Function.Injective f := fun i j hij => by
    have := hsame (l := 2 * i + e) (l' := 2 * j + e) (by omega) (by omega) (hf i) (hij ▸ hf j)
    exact Fin.ext (by omega)
  have key : ∀ {l : ℕ}, l < 2 * m → ∀ {u : ℝ}, u ∈ Ioo (θ l) (θ (l + 1)) →
      angleFun θ c r u = y → u ∈ range f := fun {l} hl {u} hu hy => by
    by_contra hnot
    have h := W.card_angles_le y (insert u (Finset.univ.image f)) fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hmem hl hu hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
        exact hmem (show 2 * (i : ℕ) + e < 2 * m by omega) (hf i) (hfy i)
    rw [Finset.card_insert_of_notMem (by simpa using hnot),
      Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨i, hi⟩ := key hl hu hy
  refine ⟨i, i.2, hsame hl (by omega) hu (hi ▸ hf i), fun s hs hsy => ?_⟩
  obtain ⟨j, hj⟩ := key (show 2 * (i : ℕ) + e < 2 * m by omega) hs hsy
  have := hsame (l := 2 * i + e) (l' := 2 * j + e) (by omega) (by omega) hs (hj ▸ hf j)
  rw [← hi, ← hj, show j = i from Fin.ext (by omega)]

/-- On no edge is the value zero. -/
theorem angleFun_ne_zero {l : ℕ} (hl : l < 2 * m) {u : ℝ} (hu : u ∈ Ioo (θ l) (θ (l + 1))) :
    angleFun θ c r u ≠ 0 := fun h0 => by
  classical
  have h := W.card_angles_le 0
    (insert u ((Finset.range m).image fun i => θ (2 * i + 1))) fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨⟨(W.le_of_le (Nat.zero_le l) hl.le).trans hu.1.le,
        hu.2.trans_le (W.le_of_le (show l + 1 ≤ 2 * m by omega) le_rfl)⟩, W.ne_pole hl hu, h0⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      rw [Finset.mem_range] at hi
      refine ⟨W.mem_turn (by omega), fun j hj e => ?_, W.angleFun_zero hi⟩
      rcases lt_or_ge (2 * j) (2 * i + 1) with h | h
      · exact (W.lt_of_lt h (by omega)).ne e.symm
      · exact (W.lt_of_lt (show 2 * i + 1 < 2 * j by omega) (by omega)).ne e
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_range] at h
  · omega
  · intro i hi j hj e
    rw [Finset.coe_range, mem_Iio] at hi hj
    have := W.corner_inj (i := 2 * i + 1) (j := 2 * j + 1) (by omega) (by omega)
      (congrArg circlePoint e)
    omega
  · rw [Finset.mem_image]
    rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rcases le_or_gt (2 * i + 1) l with q | q
    · exact hu.1.not_ge (W.le_of_le q hl.le)
    · exact hu.2.not_ge (W.le_of_le q (by omega))

/-- The sign on the edges. -/
theorem angleFun_sign {i : ℕ} (hi : i < m) :
    (∀ u ∈ Ioo (θ (2 * i)) (θ (2 * i + 1)), angleFun θ c r u < 0) ∧
      ∀ u ∈ Ioo (θ (2 * i + 1)) (θ (2 * i + 2)), 0 < angleFun θ c r u := by
  constructor <;> intro u hu
  · refine (W.angleFun_ne_zero (by omega) hu).lt_or_gt.resolve_right fun h => ?_
    obtain ⟨j, -, e, -⟩ := W.edge_unique (e := 1) le_rfl (fun l hl => W.exists_pos hl h)
      (show 2 * i < 2 * m by omega) hu rfl
    omega
  · refine (W.angleFun_ne_zero (show 2 * i + 1 < 2 * m by omega) hu).lt_or_gt.resolve_left
      fun h => ?_
    obtain ⟨j, -, e, -⟩ := W.edge_unique (e := 0) (Nat.zero_le 1)
      (fun l hl => W.exists_neg hl h) (show 2 * i + 1 < 2 * m by omega) hu rfl
    omega

/-- **The logarithm of the sum is an edge cover.** -/
theorem isEdgeCover : IsEdgeCover m θ fun z => stripValue (poleSum (poleAt θ) c r z) := by
  classical
  have ha1 : ∀ j : Fin m, ‖poleAt θ j‖ = 1 := fun j => norm_circlePoint _
  have ha0 : ∀ j : Fin m, poleAt θ j ≠ 0 := fun j => Complex.exp_ne_zero _
  have him : ∀ z, (poleSum (poleAt θ) c r z).im =
      ∑ j, c j * ((1 - ‖z‖ ^ 2) / ‖poleAt θ j - z‖ ^ 2) := fun z => by
    simp only [poleSum, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_ofReal_mul, im_poleTerm (ha1 j)]
  have him0 : ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (poleSum (poleAt θ) c r z).im := fun z hz => by
    rw [him]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (W.weight_pos j).le
      (div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _))
  have himpos : ∀ z : ℂ, ‖z‖ < 1 → 0 < (poleSum (poleAt θ) c r z).im := fun z hz => by
    rw [him]
    refine Finset.sum_pos (fun j _ => mul_pos (W.weight_pos j)
      (div_pos (by nlinarith [norm_nonneg z]) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2)))
      ⟨⟨0, W.pos⟩, Finset.mem_univ _⟩
    intro e
    rw [← e, ha1] at hz
    exact lt_irrefl _ hz
  set S : Set ℂ := (fun i => circlePoint (θ i)) '' Iio (2 * m) with hS
  have hpole : ∀ {z : ℂ}, z ∉ S → ∀ j : Fin m, z ≠ poleAt θ j := fun {z} hz j e => hz
    ⟨2 * j, mem_Iio.2 (by omega), e.symm⟩
  have hzeroset : ∀ z : ℂ, (∀ j : Fin m, z ≠ poleAt θ j) → poleSum (poleAt θ) c r z = 0 →
      z ∈ (fun i => circlePoint (θ (2 * i + 1))) '' Iio m := fun z hz h0 => by
    by_contra hnot
    have h := card_le_of_eq (c := c) (r := r) W.injective_pole ha0 W.weight_pos W.pos 0
      (insert z ((Finset.range m).image fun i => circlePoint (θ (2 * i + 1)))) fun w hw => by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨hz, h0⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
        rw [Finset.mem_range] at hi
        refine ⟨fun j e => ?_, W.zero i hi⟩
        have := W.corner_inj (i := 2 * i + 1) (j := 2 * j) (by omega) (by omega) e
        omega
    rw [Finset.card_insert_of_notMem (fun hmem => hnot (by
        obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hmem
        exact ⟨i, mem_Iio.2 (Finset.mem_range.1 hi), e⟩)),
      Finset.card_image_of_injOn, Finset.card_range] at h
    · omega
    · intro i hi j hj e
      rw [Finset.coe_range, mem_Iio] at hi hj
      have := W.corner_inj (i := 2 * i + 1) (j := 2 * j + 1) (by omega) (by omega) e
      omega
  have hdiff : ∀ z, (∀ j : Fin m, z ≠ poleAt θ j) →
      DifferentiableAt ℂ (poleSum (poleAt θ) c r) z := fun z hz => by
    refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ => ?_)
    exact ((differentiableAt_id.const_add (poleAt θ j)).const_mul Complex.I |>.div
      (differentiableAt_id.const_sub (poleAt θ j)) (sub_ne_zero.2 (hz j).symm)).const_mul _
  have hball : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → z ∉ S := fun {z} hz => by
    rintro ⟨i, -, e⟩
    rw [mem_ball_zero_iff, ← e, norm_circlePoint] at hz
    exact lt_irrefl _ hz
  have hedge : ∀ {l : ℕ}, l < 2 * m → ∀ {s : ℝ}, s ∈ Ioo (θ l) (θ (l + 1)) →
      stripValue (poleSum (poleAt θ) c r (circlePoint s)) =
        stripValue (angleFun θ c r s : ℂ) := fun {l} hl {s} hs => by
    rw [W.poleSum_edge hl hs]
  have hneg : ∀ {y : ℝ}, y < 0 → (stripValue (y : ℂ)).re = 1 := fun {y} hy => by
    rw [(stripValue_re_im _).1, Complex.arg_ofReal_of_neg hy, div_self Real.pi_ne_zero]
  have hpos : ∀ {y : ℝ}, 0 < y → (stripValue (y : ℂ)).re = 0 := fun {y} hy => by
    rw [(stripValue_re_im _).1, Complex.arg_ofReal_of_nonneg hy.le, zero_div]
  have hexp : ∀ (t : ℝ) (p : ℝ), Complex.exp (π * Complex.I * (p + t * Complex.I)) =
      ((Real.exp (-(π * t)) : ℝ) : ℂ) * Complex.exp (π * p * Complex.I) := fun t p => by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (π : ℂ) * t * Complex.I_mul_I
  have hexp1 : ∀ t : ℝ, Complex.exp (π * Complex.I * (1 + t * Complex.I)) =
      ((-Real.exp (-(π * t)) : ℝ) : ℂ) := fun t => by
    have h := hexp t 1
    push_cast at h
    rw [mul_one, Complex.exp_pi_mul_I, mul_neg_one] at h
    rw [h]
    push_cast
    rfl
  have hexp0 : ∀ t : ℝ, Complex.exp (π * Complex.I * (t * Complex.I)) =
      ((Real.exp (-(π * t)) : ℝ) : ℂ) := fun t => by simpa using hexp t 0
  constructor
  · rintro z ⟨hz, hzS⟩
    rw [mem_closedBall_zero_iff] at hz
    have hw0 : poleSum (poleAt θ) c r z ≠ 0 := fun h0 => by
      obtain ⟨i, hi, e⟩ := hzeroset z (hpole hzS) h0
      exact hzS ⟨2 * i + 1, mem_Iio.2 (by rw [mem_Iio] at hi; omega), e⟩
    have hlog : ContinuousWithinAt Complex.log {w | 0 ≤ w.im} (poleSum (poleAt θ) c r z) := by
      by_cases hs : poleSum (poleAt θ) c r z ∈ Complex.slitPlane
      · exact (continuousAt_clog hs).continuousWithinAt
      · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        exact Complex.continuousWithinAt_log_of_re_neg_of_im_zero
          (lt_of_le_of_ne hs.1 fun h => hw0 (Complex.ext h hs.2)) hs.2
    exact (hlog.comp (hdiff z (hpole hzS)).continuousAt.continuousWithinAt
      fun w hw => him0 w (mem_closedBall_zero_iff.1 hw.1)).div_const _
  · intro z hz
    have hs : poleSum (poleAt θ) c r z ∈ Complex.slitPlane :=
      Or.inr (himpos z (mem_ball_zero_iff.1 hz)).ne'
    exact (((hdiff z (hpole (hball hz))).clog hs).div_const _).differentiableWithinAt
  · intro z hz
    have h := himpos z (mem_ball_zero_iff.1 hz)
    rw [(stripValue_re_im _).1]
    have h1 : 0 < (poleSum (poleAt θ) c r z).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le)
      fun e => h.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
    have h2 : (poleSum (poleAt θ) c r z).arg < π :=
      lt_of_le_of_ne (Complex.arg_le_pi _) fun e => h.ne' (Complex.arg_eq_pi_iff.1 e).2
    exact ⟨div_pos h1 Real.pi_pos, (div_lt_one Real.pi_pos).2 h2⟩
  · intro i hi s hs
    simp only [hedge (show 2 * i < 2 * m by omega) hs]
    exact hneg ((W.angleFun_sign hi).1 s hs)
  · intro i hi s hs
    simp only [hedge (show 2 * i + 1 < 2 * m by omega) hs]
    exact hpos ((W.angleFun_sign hi).2 s hs)
  · intro i hi t
    have hy : -Real.exp (-(π * t)) < 0 := neg_lt_zero.2 (Real.exp_pos _)
    obtain ⟨s, hs, hsy⟩ := W.exists_neg hi hy
    refine ⟨s, ⟨hs, ?_⟩, fun u ⟨hu, he⟩ => ?_⟩
    · simp only [hedge (show 2 * i < 2 * m by omega) hs, hsy, ← hexp1]
      exact stripValue_exp (by simp)
    · simp only [hedge (show 2 * i < 2 * m by omega) hu] at he
      have e := congrArg (fun p => Complex.exp (π * Complex.I * p)) he
      simp only [exp_stripValue (Complex.ofReal_ne_zero.2
        ((W.angleFun_sign hi).1 u hu).ne), hexp1] at e
      obtain ⟨j, -, ej, hj⟩ := W.edge_unique (e := 0) (Nat.zero_le 1)
        (fun l hl => W.exists_neg hl hy) (show 2 * i < 2 * m by omega) hu
        (Complex.ofReal_injective e)
      obtain rfl : i = j := by omega
      exact (hj s hs hsy).symm
  · intro i hi t
    have hy : 0 < Real.exp (-(π * t)) := Real.exp_pos _
    obtain ⟨s, hs, hsy⟩ := W.exists_pos hi hy
    refine ⟨s, ⟨hs, ?_⟩, fun u ⟨hu, he⟩ => ?_⟩
    · simp only [hedge (show 2 * i + 1 < 2 * m by omega) hs, hsy, ← hexp0]
      exact stripValue_exp (by simp)
    · simp only [hedge (show 2 * i + 1 < 2 * m by omega) hu] at he
      have e := congrArg (fun p => Complex.exp (π * Complex.I * p)) he
      simp only [exp_stripValue (Complex.ofReal_ne_zero.2
        ((W.angleFun_sign hi).2 u hu).ne'), hexp0] at e
      obtain ⟨j, -, ej, hj⟩ := W.edge_unique (e := 1) le_rfl
        (fun l hl => W.exists_pos hl hy) (show 2 * i + 1 < 2 * m by omega) hu
        (Complex.ofReal_injective e)
      obtain rfl : i = j := by omega
      exact (hj s hs hsy).symm
  · intro i hi
    set p : ℂ := circlePoint (θ (2 * i)) with hp
    have hL : Tendsto (fun z => ‖poleSum (poleAt θ) c r z‖) (𝓝[closedBall 0 1 \ {p}] p) atTop := by
      set j : Fin m := ⟨i, hi⟩
      set rest : ℂ → ℂ := fun z =>
        r + ∑ l ∈ Finset.univ.erase j, (c l : ℂ) * poleTerm (poleAt θ l) z
      have heq : ∀ z, poleSum (poleAt θ) c r z = rest z + (c j : ℂ) * poleTerm p z := fun z => by
        simp only [poleSum, rest, add_assoc]
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      have hrest : ContinuousAt rest p := continuousAt_const.add (tendsto_finsetSum _ fun l hl =>
        (((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 fun e =>
            (Finset.mem_erase.1 hl).1 (W.injective_pole e))).const_mul (c l : ℂ)).tendsto)
      have hterm : Tendsto (fun z => ‖poleTerm p z‖) (𝓝[closedBall 0 1 \ {p}] p) atTop := by
        simp only [poleTerm, norm_inv, norm_mul, Complex.norm_I, one_mul, div_eq_mul_inv]
        refine Tendsto.pos_mul_atTop (C := 2) two_pos ?_ ?_
        · have h := ((continuous_const.add continuous_id).norm.tendsto p).mono_left
            (nhdsWithin_le_nhds (s := closedBall 0 1 \ {p})) (f := fun z : ℂ => ‖p + z‖)
          simpa [← two_mul, hp, norm_circlePoint] using h
        · refine Tendsto.inv_tendsto_nhdsGT_zero (f := fun z : ℂ => ‖p - z‖)
            (tendsto_nhdsWithin_iff.2
            ⟨?_, by
              filter_upwards [eventually_mem_nhdsWithin] with z hz using
                norm_pos_iff.2 (sub_ne_zero.2 fun e => hz.2 e.symm)⟩)
          have h := ((continuous_const.sub continuous_id).norm.tendsto p).mono_left
            (nhdsWithin_le_nhds (s := closedBall 0 1 \ {p})) (f := fun z : ℂ => ‖p - z‖)
          simpa [hp] using h
      refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_left_of_le' _
        (f := fun z => -‖rest z‖) (-(‖rest p‖ + 1))
        ?_ (hterm.const_mul_atTop (W.weight_pos j)))
      swap
      · filter_upwards [(hrest.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (ge_mem_nhds (lt_add_one ‖rest p‖))] with z hz using neg_le_neg hz
      · have h := norm_sub_norm_le ((c j : ℂ) * poleTerm p z) (-rest z)
        rw [sub_neg_eq_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (W.weight_pos j), norm_neg, add_comm ((c j : ℂ) * poleTerm p z), ← heq] at h
        linarith
    simp only [(stripValue_re_im _).2, neg_div]
    exact tendsto_neg_atTop_atBot.comp
      ((Real.tendsto_log_atTop.comp hL).atTop_div_const Real.pi_pos)
  · intro i hi
    set p : ℂ := circlePoint (θ (2 * i + 1)) with hp
    have hpn : ∀ j : Fin m, p ≠ poleAt θ j := fun j e => by
      have := W.corner_inj (i := 2 * i + 1) (j := 2 * j) (by omega) (by omega) e
      omega
    have h0 : Tendsto (fun z => ‖poleSum (poleAt θ) c r z‖) (𝓝[closedBall 0 1 \ {p}] p)
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := ((hdiff p hpn).continuousAt.norm.tendsto).mono_left
          (nhdsWithin_le_nhds (s := closedBall 0 1 \ {p}))
        rwa [hp, W.zero i hi, norm_zero] at h
      · have hfin : ((range (poleAt θ : Fin m → ℂ) ∪ (fun l => circlePoint (θ (2 * l + 1))) ''
            Iio m) \ {p}).Finite :=
          (((finite_range _).union ((finite_Iio m).image _))).sdiff
        filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
          (hfin.isClosed.isOpen_compl.mem_nhds (fun h : p ∈ _ => h.2 rfl))] with z hz hz'
        have hzp : ∀ j : Fin m, z ≠ poleAt θ j := fun j e => hz' ⟨Or.inl ⟨j, e.symm⟩, hz.2⟩
        exact norm_pos_iff.2 fun h => hz' ⟨Or.inr (hzeroset z hzp h), hz.2⟩
    simp only [(stripValue_re_im _).2, neg_div]
    exact tendsto_neg_atBot_atTop.comp
      ((Real.tendsto_log_nhdsGT_zero.comp h0).atBot_div_const Real.pi_pos)
  · set Wr := derivative (numer (poleAt θ) c r 0) * denom (poleAt θ) -
      numer (poleAt θ) c r 0 * derivative (denom (poleAt θ))
    refine ⟨(fun z => stripValue (poleSum (poleAt θ) c r z)) '' {z | Wr.IsRoot z},
      (finite_setOfPred_isRoot (wronskian_ne_zero W.injective_pole ha0 W.weight_pos W.pos)).image _,
      fun p hp hpB => ?_⟩
    set y : ℂ := Complex.exp (π * Complex.I * p) with hy
    have hyim : 0 < y.im := by
      rw [hy, Complex.exp_im]
      refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) <;> simp <;>
        nlinarith [Real.pi_pos, hp.1, hp.2]
    have hP0 : numer (poleAt θ) c r y ≠ 0 := numer_ne_zero W.injective_pole ha0 W.weight_pos W.pos y
    have hroot : ∀ z, (numer (poleAt θ) c r y).IsRoot z →
        z ∈ ball (0 : ℂ) 1 ∧ (∀ j : Fin m, z ≠ poleAt θ j) ∧ poleSum (poleAt θ) c r z = y :=
      fun z hz => by
      have hzj : ∀ j : Fin m, z ≠ poleAt θ j := fun j e =>
        eval_numer_pole (r := r) W.injective_pole ha0 W.weight_pos y j
          (by have := hz.eq_zero; rwa [e] at this)
      have hd : (denom (m := m) (poleAt θ)).eval z ≠ 0 := by
        rw [denom, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun j _ => by
          simpa using sub_ne_zero.2 (hzj j).symm
      have he : poleSum (poleAt θ) c r z = y := by
        have h := eval_numer (poleAt θ) c r y hzj
        rw [hz.eq_zero] at h
        exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_right hd)
      refine ⟨mem_ball_zero_iff.2 (lt_of_not_ge fun h => ?_), hzj, he⟩
      rw [← he, him] at hyim
      exact hyim.not_ge (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
        (W.weight_pos j).le (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)))
    have hset : {z | z ∈ ball (0 : ℂ) 1 ∧ stripValue (poleSum (poleAt θ) c r z) = p} =
        ((numer (poleAt θ) c r y).roots.toFinset : Set ℂ) := by
      ext z
      simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0]
      refine ⟨fun ⟨hz, he⟩ => ?_, fun hz => ⟨(hroot z hz).1, by
        rw [(hroot z hz).2.2, hy]; exact stripValue_exp (Ioo_subset_Icc_self hp)⟩⟩
      have hw : poleSum (poleAt θ) c r z ≠ 0 := fun h0 => by
        have := himpos z (mem_ball_zero_iff.1 hz)
        rw [h0] at this
        exact lt_irrefl _ this
      rw [IsRoot.def, eval_numer (poleAt θ) c r y (hpole (hball hz)), hy, ← he, exp_stripValue hw,
        sub_self, zero_mul]
    have hdeg : (numer (poleAt θ) c r y).natDegree = m := by
      refine (natDegree_numer_le _ _ _ y).antisymm (le_natDegree_of_ne_zero ?_)
      rw [coeff_numer]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h => ?_
      have h' := congrArg Complex.im h
      have hsum : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => (W.weight_pos j).le
      simp [Complex.re_sum] at h'
      linarith
    rw [hset, ncard_coe_finset, Multiset.toFinset_card_of_nodup,
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra hgt
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hP0).1 (not_le.1 hgt)
    obtain ⟨-, hzj, he⟩ := hroot z h1
    refine hpB ⟨z, ?_, by simp only [he, hy]; exact stripValue_exp (Ioo_subset_Icc_self hp)⟩
    have e1 := h1.eq_zero
    have e2 := h2.eq_zero
    rw [numer_eq] at e1 e2
    simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at e1 e2
    show Wr.eval z = 0
    simp only [Wr, eval_sub, eval_mul]
    linear_combination (denom (poleAt θ)).eval z * e2 - (derivative (denom (poleAt θ))).eval z * e1

end IsWeights

/-- The real function of one pole decreases in its angle measured from below, within a turn. -/
theorem cot_lt_cot {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < π) :
    Real.cos y / Real.sin y < Real.cos x / Real.sin x := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hx (hxy.trans hy)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (hx.trans hxy) hy
  rw [div_lt_div_iff₀ h2 h1]
  have h3 := Real.sin_pos_of_pos_of_lt_pi (show 0 < y - x by linarith) (by linarith)
  rw [Real.sin_sub] at h3
  linarith

/-- **Existence.**  For one or two sides and any corners there is an edge cover. -/
theorem exists_isEdgeCover {θ : ℕ → ℝ} (hm : m = 1 ∨ m = 2)
    (hlt : ∀ i < 2 * m, θ i < θ (i + 1)) (hlast : θ (2 * m) = θ 0 + 2 * π) :
    ∃ v : ℂ → ℂ, IsEdgeCover m θ v := by
  suffices h : ∃ c r, IsWeights m θ c r by
    obtain ⟨c, r, W⟩ := h
    exact ⟨_, W.isEdgeCover⟩
  set f : ℝ → ℝ → ℝ := fun α s => -(Real.cos ((s - α) / 2) / Real.sin ((s - α) / 2))
  rcases hm with rfl | rfl
  · have h0 := hlt 0 (by omega)
    have h1 := hlt 1 (by omega)
    rw [show 1 + 1 = 2 * 1 from rfl, hlast] at h1
    simp only [zero_add] at h0
    refine ⟨fun _ => 1, -f (θ 0) (θ 1), one_pos, fun _ => one_pos, hlt, hlast, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [poleSum_circlePoint fun j => ?_]
    · simp [angleFun, f]
    · have : (j : ℕ) = 0 := by omega
      simp only [this, mul_zero, zero_add]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · have h0 := hlt 0 (by omega)
    have h1 := hlt 1 (by omega)
    have h2 := hlt 2 (by omega)
    have h3 := hlt 3 (by omega)
    rw [show 3 + 1 = 2 * 2 from rfl, hlast] at h3
    simp only [zero_add, show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl] at h0 h1 h2
    have hs : ∀ j : Fin 2, Real.sin ((θ 1 - θ (2 * j)) / 2) ≠ 0 ∧
        Real.sin ((θ 3 - θ (2 * j)) / 2) ≠ 0 := fun j => by
      rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with e | e <;> simp only [e]
      · exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'⟩
      · exact ⟨(Real.sin_neg_of_neg_of_neg_pi_lt (by norm_num; linarith)
            (by norm_num; linarith)).ne,
          (Real.sin_pos_of_pos_of_lt_pi (by norm_num; linarith) (by norm_num; linarith)).ne'⟩
    have hA : f (θ 0) (θ 1) < f (θ 0) (θ 3) :=
      neg_lt_neg (cot_lt_cot (by linarith) (by linarith) (by linarith))
    have hper : ∀ α, f α (θ 1 + 2 * π) = f α (θ 1) := fun α => by
      simp only [f]
      rw [show (θ 1 + 2 * π - α) / 2 = (θ 1 - α) / 2 + π by ring, Real.cos_add_pi,
        Real.sin_add_pi, neg_div_neg_eq]
    have hB : f (θ 2) (θ 3) < f (θ 2) (θ 1) := by
      rw [← hper (θ 2)]
      exact neg_lt_neg (cot_lt_cot (by linarith) (by linarith) (by linarith))
    set c₀ := f (θ 2) (θ 1) - f (θ 2) (θ 3)
    set c₁ := f (θ 0) (θ 3) - f (θ 0) (θ 1)
    refine ⟨![c₀, c₁], -(c₀ * f (θ 0) (θ 1) + c₁ * f (θ 2) (θ 1)), two_pos,
      Fin.forall_fin_two.2 ⟨by simp [c₀]; linarith, by simp [c₁]; linarith⟩, hlt, hlast,
      fun i hi => ?_⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [poleSum_circlePoint fun j => (hs j).1]
      simp [angleFun, Fin.sum_univ_two, f]
      ring
    · rw [poleSum_circlePoint fun j => (hs j).2]
      refine Complex.ofReal_eq_zero.2 ?_
      simp only [angleFun, Fin.sum_univ_two]
      show -(c₀ * f (θ 0) (θ 1) + c₁ * f (θ 2) (θ 1)) +
        (c₀ * f (θ 0) (θ 3) + c₁ * f (θ 2) (θ 3)) = 0
      ring

end FloerTheory.BorderedNice.EdgeCover

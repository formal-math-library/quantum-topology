/-
A circle and a wavy circle around it: pairs of closed curves with many common points, and their
Gauss linking integrals.
-/
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.GaussLinking
import Canon.Knot.TripleProduct
import Canon.Lemmas.Analysis.GaussLinking.Flatten.Crossings

/-!
# A circle and a wavy circle with `k` common points

For `k ≥ 1` and parameters `u : Fin k → ℝ` the pair `Knot.wavyFamily k u` consists of the unit
circle of the plane `z = 0` and of the wavy circle
`t ↦ ((1 + sin (k t) / 2) cos t, (1 + sin (k t) / 2) sin t, wavyHeight k u t)`.
The projection of the wavy circle to the plane crosses the unit circle at the `2k` angles `Nπ/k`.
At the odd ones the wavy circle passes at height `1`; at the even one `2πj/k` it passes at a
height that is a positive multiple of `u j`.  So the two curves meet exactly at the angles
`2πj/k` with `u j = 0`, each parameter `u j` pushes the wavy circle through the circle at one
point, and the pair has up to `k` common points.

Everything is stated for plain curves and plain families, with no reference to the types of links
and singular links, so that it can be used to test those notions.  The file proves smoothness,
the velocities, the exact list of coincidences for every `u`, the independence of the velocities
at the common points, and the value `-4π · #{j | u j < 0}` of the Gauss linking integral of every
pair without common points, by the crossing formula for that integral.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-- The angle `2πj/k`, the `j`-th of `k` equally spaced points of the circle. -/
def wavyNode (k j : ℕ) : ℝ := 2 * Real.pi * j / k

/-- The radius `1 + sin (k t) / 2` of the wavy circle at the angle `t`. -/
def wavyRadius (k : ℕ) (t : ℝ) : ℝ := 1 + Real.sin (k * t) / 2

/-- The product of the `sin ((t - 2πa/k) / 2) ^ 2` over the `a < k` other than `j`: a nonnegative
function of period `2π` that is positive at the angle `2πj/k` and vanishes at the other angles
`2πa/k`. -/
def wavyWeight (k : ℕ) (j : Fin k) (t : ℝ) : ℝ :=
  ∏ a ∈ Finset.univ.erase j, Real.sin ((t - wavyNode k a) / 2) ^ 2

/-- The height of the wavy circle with parameters `u` at the angle `t`: it is `1` where
`cos (k t) = -1`, and at the angle `2πj/k` it is `u j` times the positive value of the `j`-th
weight there. -/
def wavyHeight (k : ℕ) (u : Fin k → ℝ) (t : ℝ) : ℝ :=
  (1 - Real.cos (k * t)) / 2 + (1 + Real.cos (k * t)) / 2 * ∑ j, u j * wavyWeight k j t

/-- The wavy circle with `k` waves and parameters `u`: the closed curve
`t ↦ (r cos t, r sin t, h)` with the radius `r = 1 + sin (k t) / 2` and the height
`h = wavyHeight k u t`.  Its projection to the plane `z = 0` goes once around the origin and
crosses the unit circle at the `2k` angles `Nπ/k`. -/
def wavyCurve (k : ℕ) (u : Fin k → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[wavyRadius k t * Real.cos t, wavyRadius k t * Real.sin t, wavyHeight k u t]

/-- The pair of closed curves whose first member is the unit circle of the plane `z = 0` and
whose second member is the wavy circle with `k` waves and parameters `u`.  The two curves meet
exactly at the angles `2πj/k` with `u j = 0`. -/
def wavyFamily (k : ℕ) (u : Fin k → ℝ) (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then unknotCurve t else wavyCurve k u t

/-- The two parameter points of the `j`-th possible common point of the unit circle and the
wavy circle: the angle `2πj/k` of the first curve and the same angle of the second curve. -/
def wavyBranch (k : ℕ) (j : Fin k) (b : Bool) : Fin 2 × ℝ := (bif b then 0 else 1, wavyNode k j)

/-- The first curve of the pair is the unit circle. -/
theorem wavyFamily_zero_apply (k : ℕ) (u : Fin k → ℝ) : wavyFamily k u 0 = unknotCurve := rfl

/-- The second curve of the pair is the wavy circle. -/
theorem wavyFamily_one_apply (k : ℕ) (u : Fin k → ℝ) : wavyFamily k u 1 = wavyCurve k u := rfl

variable {k : ℕ}

/-- Two of the `k` equally spaced angles that agree modulo `2π` are equal. -/
theorem eq_of_wavyNode_sub_eq {a b : Fin k}
    (h : ∃ m : ℤ, wavyNode k a - wavyNode k b = m * (2 * Real.pi)) : a = b := by
  obtain ⟨m, hm⟩ := h
  have hk : (0 : ℝ) < k := by exact_mod_cast a.pos
  have hpi := Real.pi_pos
  have h1 : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) = m * k := by
    unfold wavyNode at hm
    field_simp at hm
    nlinarith
  have h2 : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) = m * k := by exact_mod_cast h1
  have ha := a.isLt
  have hb := b.isLt
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hlt | h0 | hgt
    · have : m * (k : ℤ) ≤ -1 * k := by
        apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    · exact h0
    · have : 1 * (k : ℤ) ≤ m * k := by
        apply mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
  rw [hm0, zero_mul] at h2
  exact Fin.ext (by omega)

/-- The weights are nonnegative. -/
theorem wavyWeight_nonneg (j : Fin k) (t : ℝ) : 0 ≤ wavyWeight k j t :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- The `j`-th weight vanishes exactly at the angles `2πa/k` with `a ≠ j`, modulo `2π`. -/
theorem wavyWeight_eq_zero_iff {j : Fin k} {t : ℝ} :
    wavyWeight k j t = 0 ↔ ∃ a : Fin k, a ≠ j ∧ ∃ m : ℤ, t - wavyNode k a = m * (2 * Real.pi) := by
  unfold wavyWeight
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h0⟩
    rw [sq_eq_zero_iff, Real.sin_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    exact ⟨a, Finset.ne_of_mem_erase ha, m, by linarith⟩
  · rintro ⟨a, ha, m, hm⟩
    refine ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩, ?_⟩
    rw [sq_eq_zero_iff, Real.sin_eq_zero_iff]
    exact ⟨m, by linarith⟩

/-- The `j`-th weight is positive at the angle `2πj/k`, modulo `2π`. -/
theorem wavyWeight_pos {j : Fin k} {t : ℝ} (h : ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi)) :
    0 < wavyWeight k j t := by
  refine lt_of_le_of_ne (wavyWeight_nonneg j t) fun h0 => ?_
  obtain ⟨a, ha, m', hm'⟩ := wavyWeight_eq_zero_iff.1 h0.symm
  obtain ⟨m, hm⟩ := h
  exact ha (eq_of_wavyNode_sub_eq ⟨m - m', by push_cast; linarith⟩)

/-- The `i`-th weight vanishes at the angle `2πj/k` for `j ≠ i`, modulo `2π`. -/
theorem wavyWeight_eq_zero_of_ne {i j : Fin k} (hij : i ≠ j) {t : ℝ}
    (h : ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi)) : wavyWeight k i t = 0 :=
  wavyWeight_eq_zero_iff.2 ⟨j, hij.symm, h⟩

/-- At the angle `2πj/k`, modulo `2π`, the number `k t` is a multiple of `2π`. -/
theorem cos_mul_eq_one_of_wavyNode {j : Fin k} {t : ℝ}
    (h : ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi)) : Real.cos (k * t) = 1 := by
  obtain ⟨m, hm⟩ := h
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  rw [Real.cos_eq_one_iff]
  refine ⟨(j : ℕ) + k * m, ?_⟩
  have : t = wavyNode k j + m * (2 * Real.pi) := by linarith
  rw [this]
  unfold wavyNode
  push_cast
  field_simp

/-- At the angle `2πj/k`, modulo `2π`, the height of the wavy circle is `u j` times the positive
value of the `j`-th weight. -/
theorem wavyHeight_eq_of_wavyNode (u : Fin k → ℝ) {j : Fin k} {t : ℝ}
    (h : ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi)) :
    wavyHeight k u t = u j * wavyWeight k j t := by
  unfold wavyHeight
  rw [cos_mul_eq_one_of_wavyNode h, Finset.sum_eq_single j]
  · ring
  · intro i _ hij
    rw [wavyWeight_eq_zero_of_ne hij h, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- The radius of the wavy circle is at least `1 / 2`. -/
theorem half_le_wavyRadius (k : ℕ) (t : ℝ) : 1 / 2 ≤ wavyRadius k t := by
  unfold wavyRadius
  linarith [Real.neg_one_le_sin (k * t)]

/-- The radius of the wavy circle is positive. -/
theorem wavyRadius_pos (k : ℕ) (t : ℝ) : 0 < wavyRadius k t := by
  linarith [half_le_wavyRadius k t]

/-- The radius of the wavy circle has period `2π`. -/
theorem periodic_wavyRadius (k : ℕ) : Function.Periodic (wavyRadius k) (2 * Real.pi) := by
  intro t
  unfold wavyRadius
  rw [mul_add, Real.sin_add_nat_mul_two_pi]

/-- The weights have period `2π`. -/
theorem periodic_wavyWeight (j : Fin k) : Function.Periodic (wavyWeight k j) (2 * Real.pi) := by
  intro t
  unfold wavyWeight
  refine Finset.prod_congr rfl fun a _ => ?_
  have e : (t + 2 * Real.pi - wavyNode k a) / 2 = (t - wavyNode k a) / 2 + Real.pi := by ring
  rw [e, Real.sin_add_pi, neg_sq]

/-- The height of the wavy circle has period `2π`. -/
theorem periodic_wavyHeight (u : Fin k → ℝ) : Function.Periodic (wavyHeight k u) (2 * Real.pi) := by
  intro t
  unfold wavyHeight
  rw [mul_add, Real.cos_add_nat_mul_two_pi]
  simp only [periodic_wavyWeight _ t]

/-- The wavy circle has period `2π`. -/
theorem periodic_wavyCurve (u : Fin k → ℝ) : Function.Periodic (wavyCurve k u) (2 * Real.pi) := by
  intro t
  unfold wavyCurve
  rw [periodic_wavyRadius k t, periodic_wavyHeight u t, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Each curve of the pair has period `2π`. -/
theorem periodic_wavyFamily (u : Fin k → ℝ) (i : Fin 2) :
    Function.Periodic (wavyFamily k u i) (2 * Real.pi) := by
  fin_cases i
  · exact periodic_unknotCurve
  · exact periodic_wavyCurve u

/-! ### Smoothness and velocities -/

/-- The radius of the wavy circle is a smooth function. -/
theorem contDiff_wavyRadius (k : ℕ) : ContDiff ℝ ∞ (wavyRadius k) := by
  unfold wavyRadius
  exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2)

/-- The weights are smooth functions. -/
theorem contDiff_wavyWeight (j : Fin k) : ContDiff ℝ ∞ (wavyWeight k j) := by
  unfold wavyWeight
  refine contDiff_prod fun a _ => ?_
  exact (Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2)).pow 2

/-- The height of the wavy circle is a smooth function of the parameters and the angle. -/
theorem contDiff_wavyHeight_uncurry (k : ℕ) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => wavyHeight k x.1 x.2 := by
  unfold wavyHeight
  have hc : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => Real.cos (k * x.2) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  refine ((contDiff_const.sub hc).div_const 2).add (((contDiff_const.add hc).div_const 2).mul ?_)
  refine ContDiff.sum fun j _ => ?_
  exact ((contDiff_apply ℝ ℝ j).comp contDiff_fst).mul ((contDiff_wavyWeight j).comp contDiff_snd)

/-- The height of each wavy circle is a smooth function of the angle. -/
theorem contDiff_wavyHeight (u : Fin k → ℝ) : ContDiff ℝ ∞ (wavyHeight k u) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => ((u, t) : (Fin k → ℝ) × ℝ) :=
    contDiff_const.prodMk contDiff_id
  have h2 := (contDiff_wavyHeight_uncurry k).comp h
  exact h2

/-- The pairs of curves form a jointly smooth family. -/
theorem contDiff_wavyFamily_uncurry (k : ℕ) (i : Fin 2) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => wavyFamily k x.1 i x.2 := by
  fin_cases i
  · exact contDiff_unknotCurve.comp contDiff_snd
  · show ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => wavyCurve k x.1 x.2
    unfold wavyCurve
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact ((contDiff_wavyRadius k).comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact ((contDiff_wavyRadius k).comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact contDiff_wavyHeight_uncurry k

/-- Each curve of the pair is smooth. -/
theorem contDiff_wavyFamily (u : Fin k → ℝ) (i : Fin 2) : ContDiff ℝ ∞ (wavyFamily k u i) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => ((u, t) : (Fin k → ℝ) × ℝ) :=
    contDiff_const.prodMk contDiff_id
  have h2 := (contDiff_wavyFamily_uncurry k i).comp h
  exact h2

/-- The derivative of the radius of the wavy circle. -/
theorem hasDerivAt_wavyRadius (k : ℕ) (t : ℝ) :
    HasDerivAt (wavyRadius k) (k * Real.cos (k * t) / 2) t :=
  ((hasDerivAt_sin_mul k t).div_const 2).const_add 1

/-- The velocity of the wavy circle. -/
theorem hasDerivAt_wavyCurve (u : Fin k → ℝ) (t : ℝ) : HasDerivAt (wavyCurve k u)
    (!₂[k * Real.cos (k * t) / 2 * Real.cos t + wavyRadius k t * (-Real.sin t),
      k * Real.cos (k * t) / 2 * Real.sin t + wavyRadius k t * Real.cos t,
      deriv (wavyHeight k u) t] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hasDerivAt_wavyRadius k t).mul (Real.hasDerivAt_cos t)
  · exact (hasDerivAt_wavyRadius k t).mul (Real.hasDerivAt_sin t)
  · exact ((contDiff_wavyHeight u).differentiable (by simp) t).hasDerivAt

/-- The velocity of each curve of the pair vanishes nowhere. -/
theorem deriv_wavyFamily_ne_zero (u : Fin k → ℝ) (i : Fin 2) (t : ℝ) :
    deriv (wavyFamily k u i) t ≠ 0 := by
  fin_cases i
  · exact deriv_unknotCurve_ne_zero t
  · show deriv (wavyCurve k u) t ≠ 0
    rw [(hasDerivAt_wavyCurve u t).deriv]
    intro h0
    have h1 : k * Real.cos (k * t) / 2 * Real.cos t + wavyRadius k t * (-Real.sin t) = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 0
    have h2 : k * Real.cos (k * t) / 2 * Real.sin t + wavyRadius k t * Real.cos t = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 1
    have h3 := Real.sin_sq_add_cos_sq t
    have h4 := wavyRadius_pos k t
    have h5 : wavyRadius k t = 0 := by
      linear_combination Real.cos t * h2 - Real.sin t * h1 - wavyRadius k t * h3
    linarith

/-! ### Coincidences -/

/-- At the angle `2πj/k`, modulo `2π`, the radius of the wavy circle is `1`. -/
theorem wavyRadius_eq_one_of_wavyNode {j : Fin k} {t : ℝ}
    (h : ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi)) : wavyRadius k t = 1 := by
  have h1 := cos_mul_eq_one_of_wavyNode h
  have h2 := Real.sin_sq_add_cos_sq (k * t)
  have h3 : Real.sin (k * t) = 0 := by
    rw [h1] at h2
    have : Real.sin (k * t) ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  unfold wavyRadius
  rw [h3]
  norm_num

/-- An angle `t` with `cos (k t) = 1` is one of the angles `2πj/k`, modulo `2π`. -/
theorem exists_wavyNode_of_cos_mul_eq_one (hk : k ≠ 0) {t : ℝ} (h : Real.cos (k * t) = 1) :
    ∃ j : Fin k, ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
  have hk0 : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h1 : 0 ≤ n % (k : ℤ) := Int.emod_nonneg n hk0.ne'
  have h2 : n % (k : ℤ) < k := Int.emod_lt_of_pos n hk0
  have h3 : n % (k : ℤ) + k * (n / k) = n := Int.emod_add_mul_ediv n k
  refine ⟨⟨(n % (k : ℤ)).toNat, by omega⟩, n / (k : ℤ), ?_⟩
  have h4 : (((n % (k : ℤ)).toNat : ℕ) : ℝ) = ((n % (k : ℤ) : ℤ) : ℝ) := by
    have : (((n % (k : ℤ)).toNat : ℕ) : ℤ) = n % (k : ℤ) := Int.toNat_of_nonneg h1
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  have h5 : (n : ℝ) = ((n % (k : ℤ) : ℤ) : ℝ) + k * ((n / (k : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h3.symm
  have h6 : t = n * (2 * Real.pi) / k := by
    field_simp
    linarith
  unfold wavyNode
  simp only [h4]
  rw [h6, h5]
  field_simp
  ring

/-- The wavy circle is injective modulo its period. -/
theorem wavyCurve_injective {u : Fin k → ℝ} {s t : ℝ} (h : wavyCurve k u s = wavyCurve k u t) :
    ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have h0 : wavyRadius k s * Real.cos s = wavyRadius k t * Real.cos t :=
    congrFun (congrArg WithLp.ofLp h) 0
  have h1 : wavyRadius k s * Real.sin s = wavyRadius k t * Real.sin t :=
    congrFun (congrArg WithLp.ofLp h) 1
  have hs := wavyRadius_pos k s
  have ht := wavyRadius_pos k t
  have e : wavyRadius k s ^ 2 = wavyRadius k t ^ 2 := by
    have a1 := Real.sin_sq_add_cos_sq s
    have a2 := Real.sin_sq_add_cos_sq t
    have : wavyRadius k s ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) =
        wavyRadius k t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      linear_combination (wavyRadius k s * Real.cos s + wavyRadius k t * Real.cos t) * h0 +
        (wavyRadius k s * Real.sin s + wavyRadius k t * Real.sin t) * h1
    rwa [a1, a2, mul_one, mul_one] at this
  have e' : wavyRadius k s = wavyRadius k t := by nlinarith
  rw [e'] at h0 h1
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ ht.ne' h0)
    (mul_left_cancel₀ ht.ne' h1)

/-- If `(cos s, sin s)` is the point of the wavy circle at the angle `t`, the radius there is
`1` and `s` is `t` modulo `2π`. -/
theorem wavyRadius_eq_one_of_cos_eq_of_sin_eq {s t : ℝ}
    (h0 : Real.cos s = wavyRadius k t * Real.cos t)
    (h1 : Real.sin s = wavyRadius k t * Real.sin t) :
    wavyRadius k t = 1 ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have ht := wavyRadius_pos k t
  have a1 := Real.sin_sq_add_cos_sq s
  have a2 := Real.sin_sq_add_cos_sq t
  have e : wavyRadius k t ^ 2 = 1 := by
    have : wavyRadius k t ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) =
        Real.sin s ^ 2 + Real.cos s ^ 2 := by
      rw [h0, h1]
      ring
    rwa [a1, a2, mul_one] at this
  have e' : wavyRadius k t = 1 := by nlinarith
  rw [e', one_mul] at h0 h1
  exact ⟨e', exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- The unit circle and the wavy circle with parameters `u` meet exactly where some `u j`
vanishes, at the angle `2πj/k` of both. -/
theorem unknotCurve_eq_wavyCurve_iff (hk : k ≠ 0) {u : Fin k → ℝ} {s t : ℝ} :
    unknotCurve s = wavyCurve k u t ↔ ∃ j : Fin k, u j = 0 ∧
      (∃ m : ℤ, s - wavyNode k j = m * (2 * Real.pi)) ∧
        ∃ m : ℤ, t - wavyNode k j = m * (2 * Real.pi) := by
  constructor
  · intro h
    have h0 : Real.cos s = wavyRadius k t * Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin s = wavyRadius k t * Real.sin t := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (0 : ℝ) = wavyHeight k u t := congrFun (congrArg WithLp.ofLp h) 2
    obtain ⟨e', m, hm⟩ := wavyRadius_eq_one_of_cos_eq_of_sin_eq h0 h1
    have hsin : Real.sin (k * t) = 0 := by
      unfold wavyRadius at e'
      linarith
    have a3 := Real.sin_sq_add_cos_sq (k * t)
    rw [hsin] at a3
    have hcos : Real.cos (k * t) = 1 ∨ Real.cos (k * t) = -1 := by
      have : (Real.cos (k * t) - 1) * (Real.cos (k * t) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hcos with hc | hc
    · obtain ⟨j, m', hm'⟩ := exists_wavyNode_of_cos_mul_eq_one hk hc
      have hz := wavyHeight_eq_of_wavyNode u ⟨m', hm'⟩
      rw [← h2] at hz
      have hw := wavyWeight_pos ⟨m', hm'⟩
      have huj : u j = 0 := by
        rcases mul_eq_zero.1 hz.symm with h' | h'
        · exact h'
        · exact absurd h' hw.ne'
      exact ⟨j, huj, ⟨m + m', by push_cast; linarith⟩, m', hm'⟩
    · exfalso
      unfold wavyHeight at h2
      rw [hc] at h2
      norm_num at h2
  · rintro ⟨j, hu, ⟨m, hm⟩, ⟨m', hm'⟩⟩
    have e1 : unknotCurve s = unknotCurve t :=
      eq_of_periodic_of_sub_eq_int_mul periodic_unknotCurve ⟨m - m', by push_cast; linarith⟩
    rw [e1]
    unfold unknotCurve wavyCurve
    rw [wavyRadius_eq_one_of_wavyNode ⟨m', hm'⟩, wavyHeight_eq_of_wavyNode u ⟨m', hm'⟩, hu]
    simp

/-- The two parameter points of the `j`-th common point are distinct points of the circles, and
different common points have different parameter points. -/
theorem wavyBranch_injective (j : Fin k) (b : Bool) (j' : Fin k) (b' : Bool)
    (h : (wavyBranch k j b).1 = (wavyBranch k j' b').1 ∧
      ∃ m : ℤ, (wavyBranch k j b).2 - (wavyBranch k j' b').2 = m * (2 * Real.pi)) :
    j = j' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨eq_of_wavyNode_sub_eq h2, ?_⟩
  cases b <;> cases b'
  · rfl
  · exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
  · exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)
  · rfl

/-- The coincidences of the pair of curves with parameters `u`, in terms of the parameter points
of the common points: two parameter points have the same image exactly when they are the same
point of the same circle, or they are the two parameter points of a common point whose parameter
`u j` vanishes. -/
theorem wavyFamily_eq_iff_branch (hk : k ≠ 0) (u : Fin k → ℝ) (p q : Fin 2 × ℝ) :
    wavyFamily k u p.1 p.2 = wavyFamily k u q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin k) (b : Bool), u j = 0 ∧
          (p.1 = (wavyBranch k j b).1 ∧
            ∃ m : ℤ, p.2 - (wavyBranch k j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (wavyBranch k j !b).1 ∧
            ∃ m : ℤ, q.2 - (wavyBranch k j !b).2 = m * (2 * Real.pi)) := by
  obtain ⟨i, s⟩ := p
  obtain ⟨i', t⟩ := q
  fin_cases i <;> fin_cases i'
  · show unknotCurve s = unknotCurve t ↔ _
    constructor
    · exact fun h => Or.inl ⟨rfl, unknotCurve_injective h⟩
    · rintro (⟨-, h⟩ | ⟨j, b, -, ⟨h1, -⟩, ⟨h2, -⟩⟩)
      · exact eq_of_periodic_of_sub_eq_int_mul periodic_unknotCurve h
      · cases b
        · exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)
        · exact absurd (show (0 : Fin 2) = 1 from h2) (by decide)
  · show unknotCurve s = wavyCurve k u t ↔ _
    rw [unknotCurve_eq_wavyCurve_iff hk]
    constructor
    · rintro ⟨j, hu, hs, ht⟩
      exact Or.inr ⟨j, true, hu, ⟨rfl, hs⟩, ⟨rfl, ht⟩⟩
    · rintro (⟨h, -⟩ | ⟨j, b, hu, ⟨h1, hs⟩, ⟨h2, ht⟩⟩)
      · exact absurd (show (0 : Fin 2) = 1 from h) (by decide)
      · cases b
        · exact absurd (show (0 : Fin 2) = 1 from h1) (by decide)
        · exact ⟨j, hu, hs, ht⟩
  · show wavyCurve k u s = unknotCurve t ↔ _
    rw [eq_comm, unknotCurve_eq_wavyCurve_iff hk]
    constructor
    · rintro ⟨j, hu, ht, hs⟩
      exact Or.inr ⟨j, false, hu, ⟨rfl, hs⟩, ⟨rfl, ht⟩⟩
    · rintro (⟨h, -⟩ | ⟨j, b, hu, ⟨h1, hs⟩, ⟨h2, ht⟩⟩)
      · exact absurd (show (1 : Fin 2) = 0 from h) (by decide)
      · cases b
        · exact ⟨j, hu, ht, hs⟩
        · exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
  · show wavyCurve k u s = wavyCurve k u t ↔ _
    constructor
    · exact fun h => Or.inl ⟨rfl, wavyCurve_injective h⟩
    · rintro (⟨-, h⟩ | ⟨j, b, -, ⟨h1, -⟩, ⟨h2, -⟩⟩)
      · exact eq_of_periodic_of_sub_eq_int_mul (periodic_wavyCurve u) h
      · cases b
        · exact absurd (show (1 : Fin 2) = 0 from h2) (by decide)
        · exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)

/-- The coincidences of the pair of curves with all parameters `0`: the circle and the wavy
circle meet exactly at the `k` angles `2πj/k`. -/
theorem wavyFamily_zero_eq_iff_branch (hk : k ≠ 0) (p q : Fin 2 × ℝ) :
    wavyFamily k 0 p.1 p.2 = wavyFamily k 0 q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * Real.pi)) ∨
        ∃ (j : Fin k) (b : Bool),
          (p.1 = (wavyBranch k j b).1 ∧
            ∃ m : ℤ, p.2 - (wavyBranch k j b).2 = m * (2 * Real.pi)) ∧
          (q.1 = (wavyBranch k j !b).1 ∧
            ∃ m : ℤ, q.2 - (wavyBranch k j !b).2 = m * (2 * Real.pi)) := by
  have h := wavyFamily_eq_iff_branch hk 0 p q
  simp only [Pi.zero_apply, true_and] at h
  exact h

/-- When no parameter `u j` vanishes the two curves are disjoint and each is injective modulo
its period. -/
theorem wavyFamily_injective (hk : k ≠ 0) {u : Fin k → ℝ} (hu : ∀ j, u j ≠ 0) {i j : Fin 2}
    {s t : ℝ} (h : wavyFamily k u i s = wavyFamily k u j t) :
    i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rcases (wavyFamily_eq_iff_branch hk u (i, s) (j, t)).1 h with h1 | ⟨l, -, hl, -⟩
  · exact h1
  · exact absurd hl (hu l)

/-! ### The walls -/

/-- The velocity at which the point of angle `2πj/k` of the wavy circle moves as the parameter
`u j` varies: the point moves vertically, at the positive speed given by the `j`-th weight. -/
theorem hasDerivAt_wavyCurve_param (u : Fin k → ℝ) (j : Fin k) (x : ℝ) :
    HasDerivAt (fun s : ℝ => wavyCurve k (Function.update u j s) (wavyNode k j))
      (!₂[0, 0, wavyWeight k j (wavyNode k j)] : EuclideanSpace ℝ (Fin 3)) x := by
  have hn : ∃ m : ℤ, wavyNode k j - wavyNode k j = m * (2 * Real.pi) := ⟨0, by simp⟩
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const x (wavyRadius k (wavyNode k j) * Real.cos (wavyNode k j))
  · exact hasDerivAt_const x (wavyRadius k (wavyNode k j) * Real.sin (wavyNode k j))
  · show HasDerivAt (fun s : ℝ => wavyHeight k (Function.update u j s) (wavyNode k j))
      (wavyWeight k j (wavyNode k j)) x
    have e : (fun s : ℝ => wavyHeight k (Function.update u j s) (wavyNode k j)) =
        fun s => s * wavyWeight k j (wavyNode k j) := by
      funext s
      rw [wavyHeight_eq_of_wavyNode _ hn, Function.update_self]
    rw [e]
    have h := (hasDerivAt_id x).mul_const (wavyWeight k j (wavyNode k j))
    rw [one_mul] at h
    exact h

/-- At the two parameter points of the `j`-th common point the velocities of the circle and of
the wavy circle are linearly independent, and independent of the velocity at which the wavy
circle is pushed through the circle there as `u j` varies; this holds for all parameters `u`. -/
theorem wavyFamily_transversal (u : Fin k → ℝ) (j : Fin k) :
    LinearIndependent ℝ
      ![deriv (wavyFamily k u (wavyBranch k j true).1) (wavyBranch k j true).2,
        deriv (wavyFamily k u (wavyBranch k j false).1) (wavyBranch k j false).2,
        deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j true).1
            (wavyBranch k j true).2) 0 -
          deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j false).1
            (wavyBranch k j false).2) 0] := by
  have hn : ∃ m : ℤ, wavyNode k j - wavyNode k j = m * (2 * Real.pi) := ⟨0, by simp⟩
  have e1 : deriv (wavyFamily k u (wavyBranch k j true).1) (wavyBranch k j true).2 = _ :=
    (hasDerivAt_unknotCurve (wavyNode k j)).deriv
  have e2 : deriv (wavyFamily k u (wavyBranch k j false).1) (wavyBranch k j false).2 = _ :=
    (hasDerivAt_wavyCurve u (wavyNode k j)).deriv
  have e3 : deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j true).1
      (wavyBranch k j true).2) 0 = 0 :=
    (hasDerivAt_const (0 : ℝ) (unknotCurve (wavyNode k j))).deriv
  have e4 : deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j false).1
      (wavyBranch k j false).2) 0 = _ := (hasDerivAt_wavyCurve_param u j 0).deriv
  rw [e1, e2, e3, e4, cos_mul_eq_one_of_wavyNode hn, wavyRadius_eq_one_of_wavyNode hn]
  have hw := wavyWeight_pos hn
  have hk : (0 : ℝ) < k := by exact_mod_cast j.pos
  have hsc := Real.sin_sq_add_cos_sq (wavyNode k j)
  apply linearIndependent_three
  intro x y z h
  have h0 : x * (-Real.sin (wavyNode k j)) + y * (k * 1 / 2 * Real.cos (wavyNode k j) +
      1 * (-Real.sin (wavyNode k j))) + z * (0 - 0) = 0 := h 0
  have h1 : x * Real.cos (wavyNode k j) + y * (k * 1 / 2 * Real.sin (wavyNode k j) +
      1 * Real.cos (wavyNode k j)) + z * (0 - 0) = 0 := h 1
  have h2 : x * 0 + y * deriv (wavyHeight k u) (wavyNode k j) +
      z * (0 - wavyWeight k j (wavyNode k j)) = 0 := h 2
  have hy : y = 0 := by
    have : y * (k / 2) = 0 := by
      linear_combination Real.cos (wavyNode k j) * h0 + Real.sin (wavyNode k j) * h1 -
        y * (k / 2) * hsc
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · linarith
  have hx : x = 0 := by
    rw [hy] at h0 h1
    linear_combination -Real.sin (wavyNode k j) * h0 + Real.cos (wavyNode k j) * h1 - x * hsc
  have hz : z = 0 := by
    rw [hx, hy] at h2
    have : z * wavyWeight k j (wavyNode k j) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hw.ne'
  exact ⟨hx, hy, hz⟩

/-- At the two parameter points of the `j`-th common point the velocities of the circle and of
the wavy circle are linearly independent. -/
theorem wavyFamily_pair_transversal (u : Fin k → ℝ) (j : Fin k) :
    LinearIndependent ℝ
      ![deriv (wavyFamily k u (wavyBranch k j true).1) (wavyBranch k j true).2,
        deriv (wavyFamily k u (wavyBranch k j false).1) (wavyBranch k j false).2] :=
  linearIndependent_pair_of_three (wavyFamily_transversal u j)

/-- At the two parameter points of the `j`-th common point, the velocity of the circle, the
velocity of the wavy circle and the velocity at which the point of the circle moves away from
the point of the wavy circle as `u j` increases form a positively oriented basis of `ℝ³`, for
all parameters `u`: increasing `u j` through `0` turns a negative crossing of the two curves
into a positive one. -/
theorem tripleProduct_wavyFamily_pos (u : Fin k → ℝ) (j : Fin k) :
    0 < tripleProduct
      (deriv (wavyFamily k u (wavyBranch k j true).1) (wavyBranch k j true).2)
      (deriv (wavyFamily k u (wavyBranch k j false).1) (wavyBranch k j false).2)
      (deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j true).1
          (wavyBranch k j true).2) 0 -
        deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j false).1
          (wavyBranch k j false).2) 0) := by
  have hn : ∃ m : ℤ, wavyNode k j - wavyNode k j = m * (2 * Real.pi) := ⟨0, by simp⟩
  have e1 : deriv (wavyFamily k u (wavyBranch k j true).1) (wavyBranch k j true).2 = _ :=
    (hasDerivAt_unknotCurve (wavyNode k j)).deriv
  have e2 : deriv (wavyFamily k u (wavyBranch k j false).1) (wavyBranch k j false).2 = _ :=
    (hasDerivAt_wavyCurve u (wavyNode k j)).deriv
  have e3 : deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j true).1
      (wavyBranch k j true).2) 0 = 0 :=
    (hasDerivAt_const (0 : ℝ) (unknotCurve (wavyNode k j))).deriv
  have e4 : deriv (fun s : ℝ => wavyFamily k (Function.update u j s) (wavyBranch k j false).1
      (wavyBranch k j false).2) 0 = _ := (hasDerivAt_wavyCurve_param u j 0).deriv
  rw [e1, e2, e3, e4, cos_mul_eq_one_of_wavyNode hn, wavyRadius_eq_one_of_wavyNode hn]
  have hw := wavyWeight_pos hn
  have hk : (0 : ℝ) < k := by exact_mod_cast j.pos
  have hsc := Real.sin_sq_add_cos_sq (wavyNode k j)
  have e : tripleProduct
      (!₂[-Real.sin (wavyNode k j), Real.cos (wavyNode k j), 0] : EuclideanSpace ℝ (Fin 3))
      (!₂[k * 1 / 2 * Real.cos (wavyNode k j) + 1 * (-Real.sin (wavyNode k j)),
        k * 1 / 2 * Real.sin (wavyNode k j) + 1 * Real.cos (wavyNode k j),
        deriv (wavyHeight k u) (wavyNode k j)] : EuclideanSpace ℝ (Fin 3))
      (0 - (!₂[0, 0, wavyWeight k j (wavyNode k j)] : EuclideanSpace ℝ (Fin 3))) =
        k / 2 * wavyWeight k j (wavyNode k j) := by
    simp [tripleProduct, Matrix.det_fin_three]
    linear_combination (k / 2 * wavyWeight k j (wavyNode k j)) * hsc
  rw [e]
  positivity

/-! ### The Gauss linking integral -/

/-- The Gauss linking integral of the unit circle and a wavy circle with `k ≥ 1` waves that is
disjoint from it: `-4π` times the number of negative parameters `u j`.  The projections of the
two curves cross at the `2k` angles `Nπ/k`; the crossing at `(2j + 1)π/k` has sign `-1` and the
crossing at `2jπ/k` has the sign of `u j`. -/
theorem linkingIntegral_unknotCurve_wavyCurve (hk : k ≠ 0) {u : Fin k → ℝ} (hu : ∀ j, u j ≠ 0) :
    linkingIntegral unknotCurve (wavyCurve k u) =
      -(4 * Real.pi * ((Finset.univ.filter fun j => u j < 0).card : ℝ)) := by
  classical
  have hpi := Real.pi_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hδ : 0 < Real.pi / k := by positivity
  set c₁ : ℝ → ℝ × ℝ × ℝ := fun s => coords3 (unknotCurve s) with hc₁
  set c₂ : ℝ → ℝ × ℝ × ℝ := fun t => coords3 (wavyCurve k u t) with hc₂
  -- the velocities of the two curves
  have hd₁ : ∀ s, deriv c₁ s =
      coords3 (!₂[-Real.sin s, Real.cos s, 0] : EuclideanSpace ℝ (Fin 3)) := fun s =>
    (coords3.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_unknotCurve s)).deriv
  have hd₂ : ∀ t, deriv c₂ t = coords3
      (!₂[k * Real.cos (k * t) / 2 * Real.cos t + wavyRadius k t * (-Real.sin t),
        k * Real.cos (k * t) / 2 * Real.sin t + wavyRadius k t * Real.cos t,
        deriv (wavyHeight k u) t] : EuclideanSpace ℝ (Fin 3)) := fun t =>
    (coords3.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_wavyCurve u t)).deriv
  have hdet : ∀ x : ℝ, GaussLinking.crossDet c₁ c₂ (x, x) = -(k * Real.cos (k * x) / 2) := by
    intro x
    have e : GaussLinking.crossDet c₁ c₂ (x, x) =
        -Real.sin x * (k * Real.cos (k * x) / 2 * Real.sin x + wavyRadius k x * Real.cos x) -
          Real.cos x * (k * Real.cos (k * x) / 2 * Real.cos x + wavyRadius k x * (-Real.sin x)) := by
      simp only [GaussLinking.crossDet, hd₁, hd₂]
      rfl
    rw [e]
    linear_combination (-(k * Real.cos (k * x) / 2)) * Real.sin_sq_add_cos_sq x
  have hheight : ∀ x : ℝ, GaussLinking.heightDiff c₁ c₂ (x, x) = -wavyHeight k u x := by
    intro x
    show (0 : ℝ) - wavyHeight k u x = _
    ring
  -- the parameters of the crossings
  set X : Fin k × Bool → ℝ := fun p =>
    ((2 * (p.1 : ℕ) + (bif p.2 then 0 else 1) : ℕ) : ℝ) * (Real.pi / k) with hX
  have hXinj : Function.Injective fun p : Fin k × Bool => (X p, X p) := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    have h1 : X (i, b) = X (j, b') := congrArg Prod.fst h
    have h2 : ((2 * (i : ℕ) + (bif b then 0 else 1) : ℕ) : ℝ) =
        ((2 * (j : ℕ) + (bif b' then 0 else 1) : ℕ) : ℝ) := mul_right_cancel₀ hδ.ne' h1
    have h3 : 2 * (i : ℕ) + (bif b then 0 else 1) = 2 * (j : ℕ) + (bif b' then 0 else 1) := by
      exact_mod_cast h2
    cases b <;> cases b'
    · exact Prod.ext (Fin.ext (show (i : ℕ) = j by simp only [cond_false] at h3; omega)) rfl
    · simp only [cond_true, cond_false] at h3
      omega
    · simp only [cond_true, cond_false] at h3
      omega
    · exact Prod.ext (Fin.ext (show (i : ℕ) = j by simp only [cond_true] at h3; omega)) rfl
  have hkX : ∀ p, (k : ℝ) * X p =
      ((2 * (p.1 : ℕ) + (bif p.2 then 0 else 1) : ℕ) : ℝ) * Real.pi := by
    intro p
    simp only [hX]
    field_simp
  have hcos : ∀ p, Real.cos (k * X p) = (-1) ^ (2 * (p.1 : ℕ) + (bif p.2 then 0 else 1)) :=
    fun p => by rw [hkX, Real.cos_nat_mul_pi]
  have hsin : ∀ p, Real.sin (k * X p) = 0 := fun p => by rw [hkX, Real.sin_nat_mul_pi]
  have hρ : ∀ p, wavyRadius k (X p) = 1 := fun p => by
    unfold wavyRadius
    rw [hsin]
    norm_num
  have hXnode : ∀ j : Fin k, X (j, true) = wavyNode k j := by
    intro j
    simp only [hX, wavyNode, cond_true]
    push_cast
    ring
  have hX0 : ∀ p, 0 ≤ X p := fun p => by
    simp only [hX]
    positivity
  have hXle : ∀ p, X p ≤ 2 * Real.pi - Real.pi / k := by
    intro p
    have h1 : 2 * (p.1 : ℕ) + (bif p.2 then 0 else 1) + 1 ≤ 2 * k := by
      have := p.1.isLt
      cases p.2 <;> simp only [cond_true, cond_false] <;> omega
    have h2 : ((2 * (p.1 : ℕ) + (bif p.2 then 0 else 1) : ℕ) : ℝ) + 1 ≤ 2 * k := by
      exact_mod_cast h1
    calc X p ≤ (2 * k - 1) * (Real.pi / k) :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = 2 * Real.pi - Real.pi / k := by
          field_simp
  -- the crossing formula
  have key := GaussLinking.gaussLinking_eq_sum_crossings (c₁ := c₁) (c₂ := c₂)
    (T := 2 * Real.pi) (by positivity)
    (coords3.contDiff.comp (contDiff_unknotCurve.of_le ENat.LEInfty.out))
    (coords3.contDiff.comp ((contDiff_wavyFamily u 1).of_le ENat.LEInfty.out))
    (fun s => congrArg coords3 (periodic_unknotCurve s))
    (fun t => congrArg coords3 (periodic_wavyCurve u t))
    (fun s t h => by
      obtain ⟨j, hj, -⟩ := (unknotCurve_eq_wavyCurve_iff hk).1 (coords3_injective h)
      exact hu j hj)
    (a := -(Real.pi / (2 * k))) (b := -(Real.pi / (2 * k)))
    (C := Finset.univ.image fun p => (X p, X p))
    (fun p hp => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      have h1 := hX0 q
      have h2 := hXle q
      have h3 : Real.pi / (2 * k) < Real.pi / k := by
        apply div_lt_div_of_pos_left hpi hkR
        linarith
      have h4 : 0 < Real.pi / (2 * k) := by positivity
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    (fun p hp => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      refine GaussLinking.planeDistSq_eq_zero_iff.2 ⟨?_, ?_⟩
      · show Real.cos (X q) = wavyRadius k (X q) * Real.cos (X q)
        rw [hρ, one_mul]
      · show Real.sin (X q) = wavyRadius k (X q) * Real.sin (X q)
        rw [hρ, one_mul])
    (fun p hp hz => by
      obtain ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩ := hp
      obtain ⟨e0, e1⟩ := GaussLinking.planeDistSq_eq_zero_iff.1 hz
      have e0' : Real.cos p.1 = wavyRadius k p.2 * Real.cos p.2 := e0
      have e1' : Real.sin p.1 = wavyRadius k p.2 * Real.sin p.2 := e1
      obtain ⟨hr, m, hm⟩ := wavyRadius_eq_one_of_cos_eq_of_sin_eq e0' e1'
      have hs0 : Real.sin (k * p.2) = 0 := by
        unfold wavyRadius at hr
        linarith
      obtain ⟨N, hN⟩ := Real.sin_eq_zero_iff.1 hs0
      have h4 : (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 := by
        field_simp
      have h5 : -(Real.pi / 2) ≤ k * p.2 := by
        have := mul_le_mul_of_nonneg_left ht1 hkR.le
        rw [mul_neg, h4] at this
        exact this
      have h6 : k * p.2 ≤ 2 * Real.pi * k - Real.pi / 2 := by
        have := mul_le_mul_of_nonneg_left ht2 hkR.le
        rw [mul_add, mul_neg, h4] at this
        linarith
      have hN0 : (-1 : ℝ) < N := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hN1 : (N : ℝ) < 2 * k := by
        by_contra hcon
        rw [not_lt] at hcon
        nlinarith
      have hN0' : 0 ≤ N := by
        have : (-1 : ℤ) < N := by exact_mod_cast hN0
        omega
      have hN1' : N.toNat < 2 * k := by
        have : N < 2 * (k : ℤ) := by exact_mod_cast hN1
        omega
      have hNc : ((N.toNat : ℕ) : ℝ) = (N : ℝ) := by
        have : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hN0'
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
      have hq : 2 * (N.toNat / 2) + (bif decide (N.toNat % 2 = 0) then 0 else 1) = N.toNat := by
        rcases Nat.mod_two_eq_zero_or_one N.toNat with h | h
        · simp only [h, decide_true, cond_true]
          omega
        · simp only [h, one_ne_zero, decide_false, cond_false]
          omega
      have ht : X (⟨N.toNat / 2, by omega⟩, decide (N.toNat % 2 = 0)) = p.2 := by
        simp only [hX]
        rw [hq, hNc]
        field_simp
        linarith
      have h7 := hX0 (⟨N.toNat / 2, by omega⟩, decide (N.toNat % 2 = 0))
      have h8 := hXle (⟨N.toNat / 2, by omega⟩, decide (N.toNat % 2 = 0))
      rw [ht] at h7 h8
      have h9 : Real.pi / (2 * k) < Real.pi / k := by
        apply div_lt_div_of_pos_left hpi hkR
        linarith
      have h10 : 0 < Real.pi / (2 * k) := by positivity
      have hm0 : m = 0 := by
        have h11 : (m : ℝ) < 1 := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have h12 : (-1 : ℝ) < m := by
          by_contra hcon
          rw [not_lt] at hcon
          nlinarith
        have h11' : m < 1 := by exact_mod_cast h11
        have h12' : -1 < m := by exact_mod_cast h12
        omega
      have hst : p.1 = p.2 := by
        rw [hm0] at hm
        simp at hm
        linarith
      refine Finset.mem_image.2 ⟨(⟨N.toNat / 2, by omega⟩, decide (N.toNat % 2 = 0)),
        Finset.mem_univ _, ?_⟩
      rw [ht]
      exact Prod.ext hst.symm rfl)
    (fun p hp => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
      rw [hdet, hcos]
      have : ((-1 : ℝ)) ^ (2 * (q.1 : ℕ) + (bif q.2 then 0 else 1)) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      exact neg_ne_zero.2 (div_ne_zero (mul_ne_zero hkR.ne' this) two_ne_zero))
  -- the signs of the crossings
  have heven : ∀ j : Fin k, ((-1 : ℝ)) ^ (2 * (j : ℕ) + 0) = 1 := fun j => by
    rw [add_zero, pow_mul]
    norm_num
  have hodd : ∀ j : Fin k, ((-1 : ℝ)) ^ (2 * (j : ℕ) + 1) = -1 := fun j => by
    rw [pow_add, pow_mul]
    norm_num
  have hterm : ∀ j : Fin k,
      2 * Real.pi * (SignType.sign (GaussLinking.heightDiff c₁ c₂ (X (j, true), X (j, true))) : ℝ) *
          (SignType.sign (GaussLinking.crossDet c₁ c₂ (X (j, true), X (j, true))) : ℝ) +
        2 * Real.pi *
            (SignType.sign (GaussLinking.heightDiff c₁ c₂ (X (j, false), X (j, false))) : ℝ) *
          (SignType.sign (GaussLinking.crossDet c₁ c₂ (X (j, false), X (j, false))) : ℝ) =
      -(4 * Real.pi) * (if u j < 0 then 1 else 0) := by
    intro j
    have hn : ∃ m : ℤ, X (j, true) - wavyNode k j = m * (2 * Real.pi) := ⟨0, by simp [hXnode]⟩
    have hw := wavyWeight_pos hn
    have hz1 : wavyHeight k u (X (j, true)) = u j * wavyWeight k j (X (j, true)) :=
      wavyHeight_eq_of_wavyNode u hn
    have hz2 : wavyHeight k u (X (j, false)) = 1 := by
      unfold wavyHeight
      rw [hcos (j, false)]
      simp only [cond_false]
      rw [hodd j]
      ring
    have hc1 : GaussLinking.crossDet c₁ c₂ (X (j, true), X (j, true)) < 0 := by
      rw [hdet, hcos (j, true)]
      simp only [cond_true]
      rw [heven j]
      linarith
    have hc2 : 0 < GaussLinking.crossDet c₁ c₂ (X (j, false), X (j, false)) := by
      rw [hdet, hcos (j, false)]
      simp only [cond_false]
      rw [hodd j]
      linarith
    have hh2 : GaussLinking.heightDiff c₁ c₂ (X (j, false), X (j, false)) < 0 := by
      rw [hheight, hz2]
      norm_num
    rw [sign_neg hc1, sign_pos hc2, sign_neg hh2]
    rcases lt_or_gt_of_ne (hu j) with hneg | hpos
    · have hh1 : 0 < GaussLinking.heightDiff c₁ c₂ (X (j, true), X (j, true)) := by
        rw [hheight, hz1]
        nlinarith
      rw [sign_pos hh1, if_pos hneg]
      simp
      ring
    · have hh1 : GaussLinking.heightDiff c₁ c₂ (X (j, true), X (j, true)) < 0 := by
        rw [hheight, hz1]
        nlinarith
      rw [sign_neg hh1, if_neg (not_lt.2 hpos.le)]
      simp
  show GaussLinking.gaussLinking (2 * Real.pi) c₁ c₂ = _
  rw [key, Finset.sum_image (fun p _ q _ h => hXinj h), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum, Finset.sum_boole]
  ring

/-- The Gauss linking integral of the two curves of the pair at a corner of the cube of
parameters: `-4π` times the number of parameters equal to `-1`. -/
theorem linkingIntegral_wavyFamily_corner (hk : k ≠ 0) (ε : Fin k → Bool) :
    linkingIntegral (wavyFamily k (fun j => if ε j then 1 else -1) 0)
        (wavyFamily k (fun j => if ε j then 1 else -1) 1) =
      -(4 * Real.pi * ((Finset.univ.filter fun j => ε j = false).card : ℝ)) := by
  rw [wavyFamily_zero_apply, wavyFamily_one_apply, linkingIntegral_unknotCurve_wavyCurve hk]
  · have e : (Finset.univ.filter fun j : Fin k => (if ε j then (1 : ℝ) else -1) < 0) =
        Finset.univ.filter fun j => ε j = false := by
      refine Finset.filter_congr fun j _ => ?_
      cases ε j <;> simp
    rw [e]
  · intro j
    split_ifs <;> norm_num

/-! ### An alternating sum over the cube -/

/-- The alternating sum of the powers `x ^ m` over the corners of the cube with `m` entries
false is `(1 - x) ^ k`. -/
theorem sum_neg_one_pow_card_smul_pow {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      x ^ (Finset.univ.filter fun j => ε j = false).card = (1 - x) ^ k := by
  have h : ∀ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      x ^ (Finset.univ.filter fun j => ε j = false).card =
        ∏ j, (if ε j = false then -x else 1) := by
    intro ε
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, zsmul_eq_mul,
      neg_pow x]
    push_cast
    ring
  simp only [h]
  have h2 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
    (fun _ b => if b = false then -x else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp only [Fintype.sum_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

/-- The alternating sum over the corners of the cube of the exponentials of the Gauss linking
integrals of the pairs of curves is `(1 - exp (-4π)) ^ k`, which is not zero. -/
theorem sum_neg_one_pow_card_smul_exp_linkingIntegral_wavyFamily (hk : k ≠ 0) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      Real.exp (linkingIntegral (wavyFamily k (fun j => if ε j then 1 else -1) 0)
        (wavyFamily k (fun j => if ε j then 1 else -1) 1)) =
      (1 - Real.exp (-(4 * Real.pi))) ^ k := by
  rw [← sum_neg_one_pow_card_smul_pow]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [linkingIntegral_wavyFamily_corner hk, ← Real.exp_nat_mul]
  congr 2
  ring

/-- The number `(1 - exp (-4π)) ^ k` is not zero. -/
theorem one_sub_exp_neg_four_pi_pow_ne_zero (k : ℕ) : (1 - Real.exp (-(4 * Real.pi))) ^ k ≠ 0 := by
  apply pow_ne_zero
  have : Real.exp (-(4 * Real.pi)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  linarith

/-- The alternating sum, over the corners of the cube, of the product of the `k` numbers
`x + 4πm`, `m < k`, formed with the Gauss linking integral `x` of the pair of curves is
`(4π) ^ k k!`: the product vanishes unless all `k` parameters are `-1`. -/
theorem sum_neg_one_pow_card_smul_prod_linkingIntegral_wavyFamily (hk : k ≠ 0) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      ∏ m ∈ Finset.range k, (linkingIntegral (wavyFamily k (fun j => if ε j then 1 else -1) 0)
        (wavyFamily k (fun j => if ε j then 1 else -1) 1) + 4 * Real.pi * m) =
      (4 * Real.pi) ^ k * (k.factorial : ℝ) := by
  simp only [linkingIntegral_wavyFamily_corner hk]
  rw [Finset.sum_eq_single (fun _ => false)]
  · have h1 : (Finset.univ.filter fun _ : Fin k => false = false).card = k := by simp
    rw [h1]
    have h2 : ∀ m ∈ Finset.range k, -(4 * Real.pi * (k : ℝ)) + 4 * Real.pi * m =
        (4 * Real.pi) * (-1) * ((k - 1 - m : ℕ) + 1 : ℝ) := by
      intro m hm
      have hm' : m + 1 ≤ k := Finset.mem_range.1 hm
      have : ((k - 1 - m : ℕ) : ℝ) = (k : ℝ) - 1 - m := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [this]
      ring
    rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_range_reflect (fun j => ((j : ℝ) + 1)) k]
    have h3 : ∏ j ∈ Finset.range k, ((j : ℝ) + 1) = (k.factorial : ℝ) := by
      rw [← Finset.prod_range_add_one_eq_factorial]
      push_cast
      rfl
    rw [h3, zsmul_eq_mul, mul_pow]
    push_cast
    rw [← mul_assoc, ← mul_assoc, mul_comm ((-1 : ℝ) ^ k) ((4 * Real.pi) ^ k),
      mul_assoc ((4 * Real.pi) ^ k), ← mul_pow]
    norm_num
  · intro ε _ hε
    have hlt : (Finset.univ.filter fun j => ε j = false).card < k := by
      by_contra hge
      have hle : (Finset.univ.filter fun j => ε j = false).card ≤ k := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun j => ε j = false
      have hcard : (Finset.univ.filter fun j => ε j = false).card =
          (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have huniv := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
      apply hε
      funext j
      have := Finset.mem_univ j
      rw [← huniv] at this
      exact (Finset.mem_filter.1 this).2
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hlt), smul_zero]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

end Knot

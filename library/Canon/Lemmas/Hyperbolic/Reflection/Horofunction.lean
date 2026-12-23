/-
Horofunctions, and their behaviour under reflections.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Sphere

/-!
# Horofunctions and reflections

The horofunction of a point `x` of the sphere at infinity is the function on hyperbolic space whose
sublevel sets are the horoballs at `x`: `1 / t` for `∞` and `(|z - x|² + t²) / t` for `x` in `ℂ`.
It is unchanged by the reflections in the planes through `x`, a plane missing `x` has its sign
constant on a small horoball, and small horoballs at two points are disjoint.

## Main results

* `Hyperbolic.horofunction_refl`: invariance under reflections.
* `Hyperbolic.Wall.exists_value_pos_of_horofunction_lt`: planes miss small horoballs.
* `Hyperbolic.exists_le_horofunction_mul`: small horoballs at two points are disjoint.
* `Hyperbolic.eq_of_eventually_horofunction_lt`: a horoball has one point at infinity.
-/

open Set Complex ComplexConjugate Filter Topology
open scoped OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The horofunction of a point at infinity: its sublevel sets are the horoballs there. -/
def horofunction (x : OnePoint ℂ) (p : UpperHalfSpace) : ℝ :=
  x.elim (Wall.coordD p) fun z =>
    Wall.coordN p - 2 * (conj z * Wall.coordW p).re + normSq z * Wall.coordD p

/-- The horofunction of `∞` is the inverse height. -/
@[simp]
theorem horofunction_infty (p : UpperHalfSpace) : horofunction ∞ p = 1 / p.t := rfl

/-- The horofunction of a point of `ℂ`. -/
theorem horofunction_coe (x : ℂ) (p : UpperHalfSpace) :
    horofunction (x : OnePoint ℂ) p = (normSq (p.z - x) + p.t ^ 2) / p.t := by
  have hp : p.t ≠ 0 := p.t_pos.ne'
  simp only [horofunction, OnePoint.elim_some, Wall.coordN, Wall.coordW, Wall.coordD,
    normSq_apply, mul_re, sub_re, sub_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- A horofunction is positive. -/
theorem horofunction_pos (x : OnePoint ℂ) (p : UpperHalfSpace) : 0 < horofunction x p := by
  induction x using OnePoint.rec with
  | infty => exact one_div_pos.2 p.t_pos
  | coe x =>
    rw [horofunction_coe]
    exact div_pos (add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos p.t_pos 2)) p.t_pos

/-- A horofunction is continuous. -/
theorem continuous_horofunction (x : OnePoint ℂ) : Continuous (horofunction x) := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
  induction x using OnePoint.rec with
  | infty => exact continuous_const.div ht fun p => p.t_pos.ne'
  | coe x =>
    simp only [funext (horofunction_coe x)]
    exact ((continuous_normSq.comp (hz.sub continuous_const)).add (ht.pow 2)).div ht
      fun p => p.t_pos.ne'

/-- The reflection in a plane through the point leaves its horofunction unchanged. -/
theorem horofunction_refl {u : Wall} {x : OnePoint ℂ} (h : u.idealValue x = 0)
    (p : UpperHalfSpace) : horofunction x (u.refl p) = horofunction x p := by
  induction x using OnePoint.rec with
  | infty =>
    change Wall.coordD (u.refl p) = Wall.coordD p
    rw [Wall.coordD_refl, show u.a = 0 from h, zero_mul, add_zero]
  | coe x =>
    simp only [Wall.idealValue_coe, Wall.boundaryValue, mul_re, conj_re, conj_im] at h
    simp only [horofunction, OnePoint.elim_some, Wall.coordN_refl, Wall.coordW_refl,
      Wall.coordD_refl, normSq_apply, mul_re, sub_re, sub_im, mul_im, conj_re, conj_im, ofReal_re,
      ofReal_im] at h ⊢
    linear_combination (u.value p) * h

/-- The reflection in the unit circle about `x` carries the horofunction of `∞` to that of
`x`. -/
theorem horofunction_infty_circle_refl (x : ℂ) (p : UpperHalfSpace) :
    horofunction ∞ ((Wall.circle x).refl p) = horofunction (x : OnePoint ℂ) p := by
  change Wall.coordD ((Wall.circle x).refl p) = _
  rw [Wall.coordD_refl]
  simp only [horofunction, OnePoint.elim_some, Wall.value, Wall.circle, map_neg, neg_mul, neg_re,
    one_mul]
  ring

/-- A plane that misses the point is positive on a small horoball there, if it is positive at the
point. -/
theorem Wall.exists_value_pos_of_horofunction_lt {u : Wall} {x : OnePoint ℂ}
    (h : 0 < u.idealValue x) :
    ∃ ε > 0, ∀ p, horofunction x p < ε → 0 < u.value p := by
  have key : ∀ w : Wall, 0 < w.a → ∀ p, horofunction ∞ p < w.a → 0 < w.value p := by
    intro w hw p hp
    rw [horofunction_infty, div_lt_iff₀ p.t_pos] at hp
    have h1 : w.a * (p.t * w.value p) =
        normSq ((w.a : ℂ) * p.z + w.b) - 1 + (w.a * p.t) ^ 2 := by
      rw [mul_value]
      simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
        conj_re, conj_im]
      have := w.normal
      simp only [normSq_apply] at this
      linear_combination -this
    have h2 : 0 < w.a * (p.t * w.value p) := by
      rw [h1]
      nlinarith [normSq_nonneg ((w.a : ℂ) * p.z + w.b)]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h2 hw.le) p.t_pos.le
  induction x using OnePoint.rec with
  | infty => exact ⟨u.a, h, key u h⟩
  | coe x =>
    have ha : 0 < ((circle x).reflect u).a := by
      rw [(reflect_circle u x).1]
      exact h
    refine ⟨_, ha, fun p hp => ?_⟩
    have := key _ ha ((circle x).refl p) (by rwa [horofunction_infty_circle_refl])
    rwa [value_reflect, refl_refl] at this

/-- The horofunctions of two points have product bounded below. -/
theorem exists_le_horofunction_mul {x y : OnePoint ℂ} (h : x ≠ y) :
    ∃ c > 0, ∀ p, c ≤ horofunction x p * horofunction y p := by
  have key : ∀ (z : ℂ) (p : UpperHalfSpace),
      1 ≤ horofunction ∞ p * horofunction (z : OnePoint ℂ) p := fun z p => by
    rw [horofunction_infty, horofunction_coe, ← mul_div_assoc, le_div_iff₀ p.t_pos, one_mul,
      div_mul_eq_mul_div, one_mul, le_div_iff₀ p.t_pos]
    nlinarith [normSq_nonneg (p.z - z)]
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe y => exact ⟨1, one_pos, key y⟩
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact ⟨1, one_pos, fun p => (key x p).trans_eq (mul_comm _ _)⟩
    | coe y =>
      refine ⟨normSq (x - y), normSq_pos.2 (sub_ne_zero.2 fun e => h (by rw [e])), fun p => ?_⟩
      rw [horofunction_coe, horofunction_coe, div_mul_div_comm,
        le_div_iff₀ (mul_pos p.t_pos p.t_pos)]
      simp only [normSq_apply, sub_re, sub_im]
      nlinarith [sq_nonneg ((p.z.re - x.re) * (p.z.re - y.re) + (p.z.im - x.im) * (p.z.im - y.im) +
          p.t ^ 2),
        sq_nonneg ((p.z.re - x.re) * (p.z.im - y.im) - (p.z.im - x.im) * (p.z.re - y.re))]

/-- A point at infinity approached inside a horoball is the point of the horoball. -/
theorem eq_of_eventually_horofunction_lt {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → UpperHalfSpace} {x y : OnePoint ℂ} (hf : Tendsto f l (idealNhds y)) {ε : ℝ}
    (hh : ∀ᶠ a in l, horofunction x (f a) < ε) : y = x := by
  by_cases hxy : y = x
  · exact hxy
  exfalso
  induction y using OnePoint.rec with
  | infty =>
    induction x using OnePoint.rec with
    | infty => exact hxy rfl
    | coe x =>
      have hb : ∀ᶠ a in l, (((f a).z, (f a).t) : ℂ × ℝ) ∈
          Metric.closedBall x (|ε| + 1) ×ˢ Icc (0 : ℝ) (|ε| + 1) := hh.mono fun a ha => by
        rw [horofunction_coe, div_lt_iff₀ (f a).t_pos] at ha
        have he : 0 ≤ |ε| := abs_nonneg ε
        have hle : ε * (f a).t ≤ |ε| * (f a).t :=
          mul_le_mul_of_nonneg_right (le_abs_self ε) (f a).t_pos.le
        have ht : (f a).t ≤ |ε| + 1 := by
          nlinarith [normSq_nonneg ((f a).z - x), (f a).t_pos]
        refine ⟨?_, (f a).t_pos.le, ht⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [← normSq_eq_norm_sq]
        nlinarith [(f a).t_pos, mul_le_mul_of_nonneg_left ht he]
      have hout := (tendsto_idealNhds_infty_iff.1 hf).eventually
        (((isCompact_closedBall x (|ε| + 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := |ε| + 1))).compl_mem_cocompact)
      obtain ⟨a, h1, h2⟩ := (hb.and hout).exists
      exact h2 h1
  | coe b =>
    have h2 := tendsto_idealNhds_coe_iff.1 hf
    have htz : Tendsto (fun a => (f a).t) l (𝓝 0) := (continuous_snd.tendsto _).comp h2
    have hzz : Tendsto (fun a => (f a).z) l (𝓝 b) := (continuous_fst.tendsto _).comp h2
    induction x using OnePoint.rec with
    | infty =>
      have hlim : Tendsto (fun a => ε * (f a).t) l (𝓝 (ε * 0)) := htz.const_mul ε
      have : (1 : ℝ) ≤ ε * 0 := ge_of_tendsto hlim (hh.mono fun a ha => by
        rw [horofunction_infty, div_lt_iff₀ (f a).t_pos] at ha
        linarith)
      linarith
    | coe x =>
      have hlhs : Tendsto (fun a => normSq ((f a).z - x)) l (𝓝 (normSq (b - x))) :=
        (continuous_normSq.tendsto _).comp (hzz.sub_const x)
      have : normSq (b - x) ≤ ε * 0 := le_of_tendsto_of_tendsto hlhs (htz.const_mul ε)
        (hh.mono fun a ha => by
          rw [horofunction_coe, div_lt_iff₀ (f a).t_pos] at ha
          have := sq_nonneg (f a).t
          show normSq ((f a).z - x) ≤ ε * (f a).t
          linarith)
      have h0 : 0 < normSq (b - x) := normSq_pos.2 (sub_ne_zero.2 fun e => hxy (by rw [e]))
      linarith

end Hyperbolic

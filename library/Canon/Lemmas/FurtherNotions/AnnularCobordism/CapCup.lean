/-
A strand that turns down below a strand that turns up.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations

/-!
# A cap below a cup

The composition of a cap with a cup is the class of every surface that turns down and up again
between vertical strands, with the turning strands at a constant distance from the others.

## Main results

* `FurtherNotions.AnnularCobordism.comp_cap_cup`: the composition.
-/

open Set Function FoamCat TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

namespace Block

/-- The squared radius of a strand that turns up at the level `1 / 2`, made constant below the level
`1 / 8`. -/
def lateSq (t : ℝ) : ℝ := cupWidth t * (cupSq t + 3 / 2) - 3 / 2

/-- Up to the level `1 / 8` the late squared radius is `-3 / 2`. -/
theorem lateSq_of_le {t : ℝ} (h : t ≤ 1 / 8) : lateSq t = -(3 / 2) := by
  rw [lateSq, cupWidth_of_le h]
  ring

/-- From the level `1 / 4` on the late squared radius is that of a strand that turns up. -/
theorem lateSq_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : lateSq t = cupSq t := by
  rw [lateSq, cupWidth_of_ge h]
  ring

/-- The late squared radius is a smooth function of the level. -/
theorem contDiff_lateSq : ContDiff ℝ ∞ lateSq :=
  (contDiff_cupWidth.mul (contDiff_cupSq.add contDiff_const)).sub contDiff_const

/-- The late squared radius does not decrease with the level. -/
theorem monotone_lateSq : Monotone lateSq := by
  intro x y hxy
  rcases le_total x (1 / 8) with hx | hx
  · rw [lateSq_of_le hx, lateSq]
    rcases le_total y (1 / 8) with hy | hy
    · rw [cupWidth_of_le hy]
      linarith
    · have h1 := monotone_cupSq hy
      rw [cupSq_of_le (by norm_num)] at h1
      have h2 : 0 ≤ cupWidth y := Real.smoothTransition.nonneg _
      nlinarith
  · have h1 := monotone_cupSq hx
    rw [cupSq_of_le (by norm_num)] at h1
    have h2 : cupWidth x ≤ cupWidth y := Real.smoothTransition.monotone (by linarith)
    have h3 : 0 ≤ cupWidth x := Real.smoothTransition.nonneg _
    have h4 := monotone_cupSq hxy
    unfold lateSq
    nlinarith [mul_le_mul h2 (add_le_add_left h4 (3 / 2)) (by linarith) (h3.trans h2)]

/-- Below the level `1 / 2` the late squared radius is negative. -/
theorem lateSq_neg {t : ℝ} (h : t < 1 / 2) : lateSq t < 0 := by
  refine (monotone_lateSq (le_max_left t (1 / 4))).trans_lt ?_
  rw [lateSq_of_ge (le_max_right _ _), cupSq_of_le (max_le (by linarith) (by norm_num))]
  have : max t (1 / 4) < 1 / 2 := max_lt h (by norm_num)
  linarith

/-- The late squared radius is less than the half width of a strand that turns up minus `1 / 4`. -/
theorem lateSq_lt (t : ℝ) : lateSq t < cupWidth t - 1 / 4 := by
  rcases le_total t (1 / 4) with h | h
  · have h1 : 0 ≤ cupWidth t := Real.smoothTransition.nonneg _
    have h2 := monotone_lateSq h
    rw [lateSq_of_ge le_rfl, cupSq_of_le (by norm_num)] at h2
    linarith
  · rw [lateSq_of_ge h]
    exact cupSq_lt t

/-- The late squared radius describes the same points as that of a strand that turns up. -/
theorem sq_sub_lateSq {x t : ℝ} : x ^ 2 - lateSq t = 0 ↔ x ^ 2 - cupSq t = 0 := by
  rcases le_total (1 / 4) t with h | h
  · rw [lateSq_of_ge h]
  · have h1 := lateSq_neg (show t < 1 / 2 by linarith)
    have h2 : cupSq t < 0 := by
      rw [cupSq_of_le (by linarith)]
      linarith
    constructor <;> intro h3 <;> nlinarith [sq_nonneg x]

/-- The product of the level with the derivative of the late squared radius is not negative. -/
theorem mul_deriv_lateSq_nonneg (t : ℝ) : 0 ≤ t * deriv lateSq t := by
  rcases le_total 0 t with h | h
  · exact mul_nonneg h monotone_lateSq.deriv_nonneg
  · have h1 : lateSq =ᶠ[𝓝 t] fun _ => -(3 / 2) := by
      filter_upwards [Iio_mem_nhds (show t < 1 / 8 by linarith)] with u hu
      exact lateSq_of_le (le_of_lt hu)
    rw [h1.deriv_eq, deriv_const, mul_zero]

/-- At the level `1 / 2` the late squared radius has the derivative `4`. -/
theorem deriv_lateSq_half : deriv lateSq (1 / 2) = 4 := by
  have h1 : lateSq =ᶠ[𝓝 (1 / 2)] cupSq := by
    filter_upwards [Ioi_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with u hu
    exact lateSq_of_ge (le_of_lt hu)
  rw [h1.deriv_eq, hasDerivAt_cupSq.deriv]

/-- The half width of a strand that turns down below a strand that turns up. -/
def capCupWidth (t : ℝ) : ℝ := cupWidth (1 - 2 * t) + cupWidth (2 * t - 1)

/-- The squared radius of a strand that turns down below a strand that turns up. -/
def capCupSq (t : ℝ) : ℝ := lateSq (1 - 2 * t) + lateSq (2 * t - 1) + 3 / 2

/-- Up to the level `1 / 2` the half width of a cap below a cup is that of the cap. -/
theorem capCupWidth_of_le {t : ℝ} (h : t ≤ 1 / 2) : capCupWidth t = cupWidth (1 - 2 * t) := by
  rw [capCupWidth, cupWidth_of_le (t := 2 * t - 1) (by linarith), add_zero]

/-- From the level `1 / 2` on the half width of a cap below a cup is that of the cup. -/
theorem capCupWidth_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : capCupWidth t = cupWidth (2 * t - 1) := by
  rw [capCupWidth, cupWidth_of_le (t := 1 - 2 * t) (by linarith), zero_add]

/-- Up to the level `1 / 2` the squared radius of a cap below a cup is that of the cap. -/
theorem capCupSq_of_le {t : ℝ} (h : t ≤ 1 / 2) : capCupSq t = lateSq (1 - 2 * t) := by
  rw [capCupSq, lateSq_of_le (t := 2 * t - 1) (by linarith)]
  ring

/-- From the level `1 / 2` on the squared radius of a cap below a cup is that of the cup. -/
theorem capCupSq_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : capCupSq t = lateSq (2 * t - 1) := by
  rw [capCupSq, lateSq_of_le (t := 1 - 2 * t) (by linarith)]
  ring

/-- The squared radius of a cap below a cup is less than its half width minus `1 / 4`. -/
theorem capCupSq_lt (t : ℝ) : capCupSq t < capCupWidth t - 1 / 4 := by
  rcases le_total t (1 / 2) with h | h
  · rw [capCupSq_of_le h, capCupWidth_of_le h]
    exact lateSq_lt _
  · rw [capCupSq_of_ge h, capCupWidth_of_ge h]
    exact lateSq_lt _

/-- The half width of a cap below a cup is a smooth function of the level. -/
theorem contDiff_capCupWidth : ContDiff ℝ ∞ capCupWidth :=
  (contDiff_cupWidth.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
    (contDiff_cupWidth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The squared radius of a cap below a cup is a smooth function of the level. -/
theorem contDiff_capCupSq : ContDiff ℝ ∞ capCupSq :=
  ((contDiff_lateSq.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
    (contDiff_lateSq.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).add contDiff_const

/-- The half width of a cap below a cup is not negative. -/
theorem capCupWidth_nonneg (t : ℝ) : 0 ≤ capCupWidth t :=
  add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Near the levels `0` and `1` the strands are in standard places. -/
theorem capCup_end {t : ℝ} (h : 3 / 8 ≤ |t - 1 / 2|) : capCupWidth t = 1 ∧ capCupSq t = 1 / 4 := by
  rcases le_total t (1 / 2) with h1 | h1
  · rw [abs_of_nonpos (by linarith)] at h
    rw [capCupWidth_of_le h1, capCupSq_of_le h1, lateSq_of_ge (by linarith)]
    exact ⟨cupWidth_of_ge (by linarith), cupSq_of_ge (by linarith)⟩
  · rw [abs_of_nonneg (by linarith)] at h
    rw [capCupWidth_of_ge h1, capCupSq_of_ge h1, lateSq_of_ge (by linarith)]
    exact ⟨cupWidth_of_ge (by linarith), cupSq_of_ge (by linarith)⟩

/-- The derivative of the squared radius of a cap below a cup, multiplied by the distance from the
middle level, in terms of the late squared radius. -/
theorem mul_deriv_capCupSq (t : ℝ) :
    (t - 1 / 2) * deriv capCupSq t =
      (1 - 2 * t) * deriv lateSq (1 - 2 * t) + (2 * t - 1) * deriv lateSq (2 * t - 1) := by
  have hd : ∀ u, HasDerivAt lateSq (deriv lateSq u) u := fun u =>
    (contDiff_lateSq.differentiable (by simp) u).hasDerivAt
  have h0 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have h1 : HasDerivAt capCupSq _ t := (((hd (1 - 2 * t)).comp t (h0.const_sub 1)).add
    ((hd (2 * t - 1)).comp t (h0.sub_const 1))).add_const (3 / 2)
  rw [h1.deriv]
  ring

/-- The squared radius of a cap below a cup does not decrease as the level moves away from `1 / 2`.
-/
theorem mul_deriv_capCupSq_nonneg (t : ℝ) : 0 ≤ (t - 1 / 2) * deriv capCupSq t := by
  rw [mul_deriv_capCupSq]
  exact add_nonneg (mul_deriv_lateSq_nonneg _) (mul_deriv_lateSq_nonneg _)

/-- Where the squared radius of a cap below a cup vanishes, its derivative is not zero. -/
theorem deriv_capCupSq_ne_zero {t : ℝ} (h : capCupSq t = 0) : deriv capCupSq t ≠ 0 := by
  have key : ∀ {u : ℝ}, lateSq u = 0 → u * deriv lateSq u = 2 := fun {u} hu => by
    have h1 : ¬u < 1 / 2 := fun h1 => (lateSq_neg h1).ne hu
    rw [lateSq_of_ge (by linarith)] at hu
    rw [eq_half_of_cupSq_eq_zero hu, deriv_lateSq_half]
    norm_num
  intro h0
  have h1 := mul_deriv_capCupSq t
  rw [h0, mul_zero] at h1
  have h2 := mul_deriv_lateSq_nonneg (1 - 2 * t)
  have h3 := mul_deriv_lateSq_nonneg (2 * t - 1)
  rcases le_total t (1 / 2) with ht | ht
  · rw [capCupSq_of_le ht] at h
    have := key h
    linarith
  · rw [capCupSq_of_ge ht] at h
    have := key h
    linarith

section

variable {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hmid : v (1 / 2) < 0)
  (hends : ∀ t, 3 / 8 ≤ |t - 1 / 2| → v t = 1 / 4)
  (hder : ∀ t, t ≠ 1 / 2 → |t - 1 / 2| < 3 / 8 → 0 < (t - 1 / 2) * deriv v t)

include hv hends hder in
/-- A function that increases on both sides of `1 / 2` to the constant `1 / 4`. -/
theorem le_of_mul_deriv_pos (t : ℝ) : v t ≤ 1 / 4 := by
  have hc := hv.continuous
  by_cases ht : 3 / 8 ≤ |t - 1 / 2|
  · exact (hends t ht).le
  have ht := abs_lt.1 (not_le.1 ht)
  rcases le_total t (1 / 2) with h1 | h1
  · have h2 : StrictAntiOn v (Icc (1 / 8) (1 / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun u hu => ?_
      rw [interior_Icc] at hu
      have h3 := hder u hu.2.ne (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (neg_iff_neg_of_mul_pos h3).1 (by linarith [hu.2])
    have h3 := h2.antitoneOn (left_mem_Icc.2 (by norm_num)) ⟨by linarith, h1⟩
      (show (1 / 8 : ℝ) ≤ t by linarith)
    exact h3.trans (hends _ (by norm_num [abs_of_neg])).le
  · have h2 : StrictMonoOn v (Icc (1 / 2) (7 / 8)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun u hu => ?_
      rw [interior_Icc] at hu
      have h3 := hder u hu.1.ne' (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      exact (pos_iff_pos_of_mul_pos h3).1 (by linarith [hu.1])
    have h3 := h2.monotoneOn ⟨h1, by linarith⟩ (right_mem_Icc.2 (by norm_num))
      (show t ≤ (7 / 8 : ℝ) by linarith)
    exact h3.trans (hends _ (by norm_num)).le

include hmid hends hder in
/-- The convex combinations of the squared radii are regular. -/
theorem deriv_capCupSq_combination {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (h : (1 - σ) * capCupSq t + σ * v t = 0) : (1 - σ) * deriv capCupSq t + σ * deriv v t ≠ 0 := by
  rcases hσ.1.eq_or_lt with h0 | h0
  · rw [← h0, sub_zero, one_mul, zero_mul, add_zero] at h ⊢
    exact deriv_capCupSq_ne_zero h
  have ht : t ≠ 1 / 2 := by
    rintro rfl
    have h1 : capCupSq (1 / 2) < 0 := by
      rw [capCupSq_of_le le_rfl]
      exact lateSq_neg (by norm_num)
    nlinarith [hσ.2]
  have h1 := mul_nonneg (sub_nonneg.2 hσ.2) (mul_deriv_capCupSq_nonneg t)
  by_cases h2 : 3 / 8 ≤ |t - 1 / 2|
  · rw [(capCup_end h2).2, hends t h2] at h
    linarith
  · have h3 := mul_pos h0 (hder t ht (not_le.1 h2))
    intro h4
    have h5 : (t - 1 / 2) * ((1 - σ) * deriv capCupSq t + σ * deriv v t) = 0 := by rw [h4, mul_zero]
    linarith

/-- Two turning strands between a cap below a cup, at `σ = 0`, and strands at a constant distance
from the others, at `σ = 1`. -/
def capCupAt (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : Block :=
  turning 2 2 (fun t => (1 - σ) * capCupWidth t + σ) (fun t => (1 - σ) * capCupSq t + σ * v t)
    ((contDiff_const.mul contDiff_capCupWidth).add contDiff_const)
    ((contDiff_const.mul contDiff_capCupSq).add (contDiff_const.mul hv))
    (fun t => add_nonneg (mul_nonneg (sub_nonneg.2 hσ.2) (capCupWidth_nonneg t)) hσ.1)
    (fun t => by
      have h1 := capCupSq_lt t
      have h2 := le_of_mul_deriv_pos hv hends hder t
      rcases hσ.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · have h3 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hσ.2)
        have h4 := mul_le_mul_of_nonneg_left h2 h0.le
        linarith)
    (fun t h => by
      have h1 : HasDerivAt (fun t => (1 - σ) * capCupSq t + σ * v t)
          ((1 - σ) * deriv capCupSq t + σ * deriv v t) t :=
        ((contDiff_capCupSq.differentiable (by simp) t).hasDerivAt.const_mul _).add
          ((hv.differentiable (by simp) t).hasDerivAt.const_mul _)
      rw [h1.deriv]
      exact deriv_capCupSq_combination hmid hends hder hσ h)
    ⟨1 / 8, by norm_num, by
      have key : ∀ {t : ℝ}, 3 / 8 ≤ |t - 1 / 2| →
          IsEnd 2 ((1 - σ) * capCupWidth t + σ) ((1 - σ) * capCupSq t + σ * v t) := fun {t} ht =>
        Or.inr ⟨rfl, by rw [(capCup_end ht).1]; ring, by rw [(capCup_end ht).2, hends t ht]; ring⟩
      exact fun t => ⟨fun ht => key (le_abs.2 (Or.inr (by linarith))),
        fun ht => key (le_abs.2 (Or.inl (by linarith)))⟩⟩

/-- The family of the turning strands, from a cap below a cup at the parameter `0` to strands at a
constant distance from the others at the parameter `1`. -/
def capCup : Block where
  dom := 2
  cod := 2
  width s t := (capCupAt hv hmid hends hder _ (smoothTransition_mem s)).width 0 t
  fn s t x := (capCupAt hv hmid hends hder _ (smoothTransition_mem s)).fn 0 t x
  contDiff_width := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_const.mul
      (((contDiff_const.sub h0).mul (contDiff_capCupWidth.comp contDiff_snd)).add h0)
  contDiff_fn := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact ((h2.sub (((contDiff_const.sub h0).mul (contDiff_capCupWidth.comp h1)).add h0)).pow 2).sub
      (((contDiff_const.sub h0).mul (contDiff_capCupSq.comp h1)).add (h0.mul (hv.comp h1)))
  width_nonneg s := (capCupAt hv hmid hends hder _ (smoothTransition_mem s)).width_nonneg 0
  mem_Ioo s := (capCupAt hv hmid hends hder _ (smoothTransition_mem s)).mem_Ioo 0
  regular s := (capCupAt hv hmid hends hder _ (smoothTransition_mem s)).regular 0
  exists_collar := by
    have h2 : ∀ x : ℝ, (x - 1) ^ 2 - 1 / 4 = 0 ↔ ∃ i < (2 : ℕ), x = i + 1 / 2 := by
      obtain ⟨ε, hε, h⟩ := cup.exists_collar
      have h1 : ∀ x, (x - cupWidth 1) ^ 2 - cupSq 1 = 0 ↔ ∃ i < (2 : ℕ), x = i + 1 / 2 :=
        ((h 0 1).2 (by linarith)).2
      rwa [cupWidth_of_ge (by norm_num), cupSq_of_ge (by norm_num)] at h1
    have key : ∀ {s t : ℝ}, 3 / 8 ≤ |t - 1 / 2| →
        2 * ((1 - Real.smoothTransition s) * capCupWidth t + Real.smoothTransition s) = (2 : ℕ) ∧
          ∀ x, (x - ((1 - Real.smoothTransition s) * capCupWidth t + Real.smoothTransition s)) ^ 2 -
            ((1 - Real.smoothTransition s) * capCupSq t + Real.smoothTransition s * v t) = 0 ↔
              ∃ i < (2 : ℕ), x = i + 1 / 2 := fun {s t} ht => by
      have e1 : (1 - Real.smoothTransition s) * 1 + Real.smoothTransition s = 1 := by ring
      have e2 : (1 - Real.smoothTransition s) * (1 / 4) + Real.smoothTransition s * (1 / 4) =
        1 / 4 := by ring
      rw [(capCup_end ht).1, (capCup_end ht).2, hends t ht, e1, e2]
      exact ⟨by norm_num, h2⟩
    exact ⟨1 / 8, by norm_num, fun s t => ⟨fun ht => key (le_abs.2 (Or.inr (by linarith))),
      fun ht => key (le_abs.2 (Or.inl (by linarith)))⟩⟩

/-- At the parameter `0` the strands look like a cup. -/
theorem sameSlice_capCup {t u : ℝ} (h1 : capCupWidth t = cupWidth u) (h2 : capCupSq t = lateSq u) :
    SameSlice [capCup hv hmid hends hder] [cup] 0 t 0 u := by
  have e1 : (1 - Real.smoothTransition 0) * capCupWidth t + Real.smoothTransition 0 =
      cupWidth u := by
    rw [Real.smoothTransition.zero, h1]
    ring
  have e2 : (1 - Real.smoothTransition 0) * capCupSq t + Real.smoothTransition 0 * v t =
      lateSq u := by
    rw [Real.smoothTransition.zero, h2]
    ring
  refine ⟨congrArg (fun ξ : ℝ => 2 * ξ + 0) e1, ext fun x => or_congr_left ?_⟩
  change (x - ((1 - Real.smoothTransition 0) * capCupWidth t + Real.smoothTransition 0)) ^ 2 -
    ((1 - Real.smoothTransition 0) * capCupSq t + Real.smoothTransition 0 * v t) = 0 ↔ _
  rw [e1, e2]
  exact sq_sub_lateSq

end

end Block

open Block

variable {k : Type*} [CommRing k]

/-- **A cap below a cup.**  The composition is the class of every surface of two strands that turn
down and up again at a constant distance from the others. -/
theorem comp_cap_cup (a b : ℕ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hmid : v (1 / 2) < 0)
    (hends : ∀ t, 3 / 8 ≤ |t - 1 / 2| → v t = 1 / 4)
    (hder : ∀ t, t ≠ 1 / 2 → |t - 1 / 2| < 3 / 8 → 0 < (t - 1 / 2) * deriv v t)
    {W : DottedSurface (roundCurve (a + 2 + b)) (roundCurve (a + 2 + b))} (hP : W.dots = ∅)
    (hW : ∀ q, q ∈ W.carrier ↔ (∃ i < a + 2 + b, i ≠ a ∧ i ≠ a + 1 ∧ ‖q.1‖ = i + 1) ∨
      (‖q.1‖ - (a + 3 / 2)) ^ 2 = v q.2) (h1 : a + DottedTLGen.cap.dom + b = a + 2 + b)
    (h2 : a + DottedTLGen.cap.cod + b = a + b) (h3 : a + DottedTLGen.cup.dom + b = a + b)
    (h4 : a + DottedTLGen.cup.cod + b = a + 2 + b) :
    comp _ _ _ (genMor k .cap a b h1 h2) (genMor k .cup a b h3 h4) = cls k W := by
  have hle : ∀ t ≤ 1 / 2, SameSlice [capCup hv hmid hends hder] [cap] 0 t 0 (2 * t) := by
    intro t ht
    have h := (sameSlice_capCup hv hmid hends hder (capCupWidth_of_le ht) (capCupSq_of_le ht)).trans
      (sameSlice_cup _)
    rwa [sub_sub_cancel] at h
  have hge : ∀ t, 1 / 2 ≤ t → SameSlice [capCup hv hmid hends hder] [cup] 0 t 0 (2 * t - 1) :=
    fun t ht => sameSlice_capCup hv hmid hends hder (capCupWidth_of_ge ht) (capCupSq_of_ge ht)
  have key := comp_picture (k := k) (L := layer a (capCup hv hmid hends hder) b) (s := 0)
    (hn := (dom_layer _ _ _).trans h1) (hl := (cod_layer _ _ _).trans h4)
    (L₁ := layer a cap b) (L₂ := layer a cup b) (hn' := (dom_layer _ _ _).trans h1)
    (hm := (cod_layer _ _ _).trans h2) (hm' := (dom_layer _ _ _).trans h3)
    (hl' := (cod_layer _ _ _).trans h4)
    (fun t ht => (hle t ht).layer a b) fun t ht => (hge t ht).layer a b
  refine key.trans ((cls_picture_eq _ _ _).trans
    (congrArg (cls k) (DottedSurface.ext (ext fun q => ?_) hP.symm)))
  rw [hW]
  change ‖q.1‖ - 1 / 2 ∈ slice (layer a (capCup hv hmid hends hder) b) 1 q.2 ↔ _
  have e1 : (capCup hv hmid hends hder).width 1 q.2 = 2 := by
    change 2 * ((1 - Real.smoothTransition 1) * capCupWidth q.2 + Real.smoothTransition 1) = 2
    rw [Real.smoothTransition.one]
    ring
  have e2 : ∀ x, (capCup hv hmid hends hder).fn 1 q.2 x = (x - 1) ^ 2 - v q.2 := fun x => by
    change (x - ((1 - Real.smoothTransition 1) * capCupWidth q.2 + Real.smoothTransition 1)) ^ 2 -
      ((1 - Real.smoothTransition 1) * capCupSq q.2 + Real.smoothTransition 1 * v q.2) = _
    rw [Real.smoothTransition.one]
    ring
  rw [mem_slice_layer, e1, e2, sub_eq_zero,
    show ‖q.1‖ - 1 / 2 - a - 1 = ‖q.1‖ - (a + 3 / 2) by ring]
  constructor
  · rintro (⟨i, hi, h⟩ | h | ⟨i, hi, h⟩)
    · exact Or.inl ⟨i, by omega, by omega, by omega, by linarith⟩
    · exact Or.inr h
    · exact Or.inl ⟨a + 2 + i, by omega, by omega, by omega, by push_cast; linarith⟩
  · rintro (⟨i, hi, h5, h6, h⟩ | h)
    · rcases lt_or_ge i a with h7 | h7
      · exact Or.inl ⟨i, h7, by linarith⟩
      · refine Or.inr (Or.inr ⟨i - (a + 2), by omega, ?_⟩)
        rw [Nat.cast_sub (by omega), h]
        push_cast
        ring
    · exact Or.inr (Or.inl h)

end FurtherNotions.AnnularCobordism

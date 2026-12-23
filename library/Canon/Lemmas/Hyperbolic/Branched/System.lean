/-
Systems of ends and the tubes about them.
-/
import Canon.Lemmas.Hyperbolic.Branched.Free
import Canon.Lemmas.Geometry.Metric.HypConvex.Tubes
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Systems of ends

An end system lists all the ends of a branched developing map, all of small displacement, and is
carried to itself by every meridian.  If the tubes of some level are disjoint, so are the tubes of
level `1/20`, and inside a tube the meridian moves the points as in hyperbolic space.

## Main definitions

* `Hyperbolic.Branched.IsEndSystem`.

## Main results

* `IsEndSystem.radius_add_le_infDist`: **the tubes are disjoint**.
* `IsEndSystem.free`: a point of a tube is free.
* `IsEndSystem.ten_thousand_lt_radius`: the tubes are wide.
-/

open Real Set Metric HypConvex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.Branched

variable {X : Type*} [MetricSpace X]

namespace EndData

variable {E : EndData X} (hA : 0 < E.outer) (hB : 0 ≤ E.inner)
include hA hB

/-- A bound below for the radius. -/
theorem le_radius {s t : ℝ} (ht : 0 < t) (h : E.profile s ≤ t) : s ≤ E.radius t :=
  (strictMono_profile hA hB).le_iff_le.1 (h.trans_eq (profile_radius hA hB ht).symm)

/-- A bound above for the radius. -/
theorem radius_le {s t : ℝ} (ht : 0 < t) (h : t ≤ E.profile s) : E.radius t ≤ s :=
  (strictMono_profile hA hB).le_iff_le.1 ((profile_radius hA hB ht).trans_le h)

/-- The radius grows with the level. -/
theorem radius_mono {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') : E.radius t ≤ E.radius t' :=
  le_radius hA hB (ht.trans_le htt) ((profile_radius hA hB ht).trans_le htt)

omit hA in
/-- The profile grows at least exponentially. -/
theorem exp_mul_profile_le (r : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    exp s * E.profile r ≤ E.profile (r + s) := by
  have h : exp (-(r + s)) ≤ exp s * exp (-r) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h' := mul_le_mul_of_nonneg_left h hB
  have e : exp (r + s) = exp s * exp r := by rw [exp_add, mul_comm]
  simp only [profile, e]
  linarith

/-- The radius grows at most logarithmically. -/
theorem radius_le_add_log {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    E.radius t' ≤ E.radius t + log (t' / t) := by
  have h0 : 0 ≤ log (t' / t) := log_nonneg ((one_le_div ht).2 htt)
  refine radius_le hA hB (ht.trans_le htt) (le_trans ?_ (exp_mul_profile_le hB _ h0))
  rw [exp_log (div_pos (ht.trans_le htt) ht), profile_radius hA hB ht,
    div_mul_cancel₀ _ ht.ne']

omit hA in
/-- The profile grows at most exponentially up to the inner coefficient. -/
theorem profile_add_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    E.profile (r + s) ≤ exp s * (E.profile r + E.inner) := by
  have h1 : exp (-r) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hr)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hB (exp_pos s).le)
  have h3 := mul_nonneg hB (exp_pos (-(r + s))).le
  simp only [profile, exp_add r s]
  linarith

end EndData

/-- **An end system**: every singular point lies on an end, every meridian carries ends to ends of
the same size, moving all but its own, the displacements at the ends are small, and the tubes of
level `t₁` are disjoint. -/
structure IsEndSystem {ι : Type*} (D : X → UpperHalfSpace) (Sing : Set X) (E : ι → EndData X)
    (t₁ : ℝ) : Prop where
  developing : IsDeveloping D Sing
  isEnd : ∀ i, IsEnd D Sing (E i)
  sing_subset : ∀ y ∈ Sing, ∃ i, y ∈ (E i).carrier
  permuted : ∀ i j, ∃ k, (E k).carrier = (E i).mer '' (E j).carrier ∧
    (E k).outer = (E j).outer ∧ (E k).inner = (E j).inner ∧ (i ≠ j → k ≠ j)
  level_pos : 0 < t₁
  level_le : t₁ ≤ 1 / 20
  outer_le : ∀ i, (E i).outer ≤ exp (-10000) / 40
  outer_sub_inner_le : ∀ i, (E i).outer - (E i).inner ≤ t₁ / 8
  separated : ∀ i j, i ≠ j → ∀ a ∈ (E i).carrier, ∀ b ∈ (E j).carrier,
    (E i).radius t₁ + (E j).radius t₁ ≤ dist a b

namespace IsEndSystem

variable {ι : Type*} {D : X → UpperHalfSpace} {Sing : Set X} {E : ι → EndData X} {t₁ : ℝ}
  (hS : IsEndSystem D Sing E t₁)
include hS

/-- The outer coefficients are tiny. -/
theorem outer_le_forty (i : ι) : (E i).outer ≤ 1 / 40 :=
  (hS.outer_le i).trans (div_le_div_of_nonneg_right (exp_le_one_iff.2 (by norm_num)) (by norm_num))

/-- **The tubes are wide.** -/
theorem ten_thousand_lt_radius (i : ι) : 10000 < (E i).radius (1 / 20) := by
  have hA := (hS.isEnd i).outer_pos
  have hB := (hS.isEnd i).inner_nonneg
  refine (EndData.strictMono_profile hA hB).lt_iff_lt.1 ?_
  rw [EndData.profile_radius hA hB (by norm_num), EndData.profile]
  have h := mul_le_mul_of_nonneg_right (hS.outer_le i) (exp_pos 10000).le
  have e : exp (-10000) / 40 * exp 10000 = 1 / 40 := by
    rw [div_mul_eq_mul_div, ← exp_add]; norm_num
  linarith [mul_nonneg hB (exp_pos (-10000)).le]

/-- The profile is below the level at twice the level. -/
theorem two_mul_lt_radius (i : ι) {t : ℝ} (ht₁ : t₁ ≤ t) (ht : t ≤ 1 / 20) :
    2 * t < (E i).radius t := by
  have hA := (hS.isEnd i).outer_pos
  have hB := (hS.isEnd i).inner_nonneg
  have ht0 : 0 < t := hS.level_pos.trans_le ht₁
  refine (EndData.strictMono_profile hA hB).lt_iff_lt.1 ?_
  rw [EndData.profile_radius hA hB ht0, EndData.profile]
  have e1 : exp (2 * t) ≤ 1 / (1 - 2 * t) := exp_bound_div_one_sub_of_interval (by linarith)
    (by linarith)
  have e2 : 1 / (1 - 2 * t) ≤ 1 + 3 * t := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have e3 : 1 - 2 * t ≤ exp (-(2 * t)) := one_sub_le_exp_neg _
  have h1 := mul_le_mul_of_nonneg_left (e1.trans e2) hA.le
  have h2 := mul_le_mul_of_nonneg_left e3 hB
  have h3 := hS.outer_sub_inner_le i
  have h4 := hS.outer_le_forty i
  nlinarith [mul_le_mul_of_nonneg_right h4 ht0.le, mul_le_mul_of_nonneg_right (hS.isEnd i).inner_le
    ht0.le]

variable [CompleteSpace X] (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- A lower bound for the sum of the distances from two ends by the gap. -/
theorem le_add_infDist (i j : ι) {g : ℝ} (h : ∀ a ∈ (E i).carrier, ∀ b ∈ (E j).carrier,
    g ≤ dist a b) (x : X) : g ≤ infDist x (E i).carrier + infDist x (E j).carrier := by
  obtain ⟨a, ha, had⟩ :=
    exists_foot hX (hS.isEnd i).convex (hS.isEnd i).nonempty (hS.isEnd i).isClosed x
  obtain ⟨b, hb, hbd⟩ :=
    exists_foot hX (hS.isEnd j).convex (hS.isEnd j).nonempty (hS.isEnd j).isClosed x
  linarith [h a ha b hb, dist_triangle_left a b x]

omit [CompleteSpace X] hX in
/-- Inside a tube of a level at which all are disjoint, or just outside it, a point is free. -/
theorem free_of_disjoint {t : ℝ} (ht₁ : t₁ ≤ t) (ht : t ≤ 1 / 20)
    (hdis : ∀ i j, i ≠ j → ∀ x,
      0 ≤ infDist x (E i).carrier - (E i).radius t + (infDist x (E j).carrier - (E j).radius t))
    {i : ι} {x : X} (hx : infDist x (E i).carrier ≤ (E i).radius t + 2 * t) :
    ∀ y ∈ Sing, y ∉ (E i).carrier → ∀ a ∈ (E i).carrier,
      infDist x (E i).carrier < dist a y := by
  intro y hy hyi a ha
  obtain ⟨j, hj⟩ := hS.sing_subset y hy
  have hij : i ≠ j := fun e => hyi (e ▸ hj)
  have h := hdis i j hij a
  rw [infDist_zero_of_mem ha] at h
  linarith [infDist_le_dist_of_mem (x := a) hj, hS.two_mul_lt_radius j ht₁ ht]

/-- **The tubes of level `1/20` are disjoint.** -/
theorem radius_add_le_infDist {i j : ι} (hij : i ≠ j) (x : X) :
    (E i).radius (1 / 20) + (E j).radius (1 / 20) ≤
      infDist x (E i).carrier + infDist x (E j).carrier := by
  choose act hact using hS.permuted
  have hA := fun i => (hS.isEnd i).outer_pos
  have hB := fun i => (hS.isEnd i).inner_nonneg
  suffices 0 ≤ infDist x (E i).carrier - (E i).radius (1 / 20) +
      (infDist x (E j).carrier - (E j).radius (1 / 20)) by linarith
  refine tubes_disjoint (h := fun t k y => infDist y (E k).carrier - (E k).radius t)
    (m := fun k => (E k).mer) (act := act) hS.level_pos hS.level_le ?_ ?_ ?_ ?_
    (fun A B h => (hact A B).2.2.2 h) ?_ ?_ hij x
  · intro t A y z; linarith [infDist_le_infDist_add_dist (x := y) (y := z) (s := (E A).carrier)]
  · intro t t' A y ht htt ht'
    have ht0 := hS.level_pos.trans_le ht
    exact ⟨by linarith [EndData.radius_mono (hA A) (hB A) ht0 htt],
      by linarith [EndData.radius_le_add_log (hA A) (hB A) ht0 htt]⟩
  · intro t A y s ht ht' hs0 hs ε hε
    have h2t := hS.two_mul_lt_radius A ht ht'
    obtain ⟨a, ha, had⟩ :=
      exists_foot hX (hS.isEnd A).convex (hS.isEnd A).nonempty (hS.isEnd A).isClosed y
    set r := infDist y (E A).carrier with hr
    rcases hs0.eq_or_lt with rfl | hs'
    · exact ⟨y, by simp [hε.le], by simp [hr]⟩
    obtain ⟨c, hc⟩ := exists_segment_of_forall hX y a
    have hsr : s ≤ r := by linarith
    have hτ : s / r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs0 (by linarith), (div_le_one (by linarith)).2 hsr⟩
    refine ⟨c (s / r), ?_, ?_⟩
    · rw [hc.dist_left hτ, had, div_mul_cancel₀ _ (by linarith)]; linarith
    · have h := infDist_le_dist_of_mem (x := c (s / r)) ha
      rw [hc.dist_right hτ, had, sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at h
      linarith
  · intro t A B y
    rw [(hact A B).1, infDist_image (E A).mer.isometry, EndData.radius, EndData.radius,
      (hact A B).2.1, (hact A B).2.2.1]
  · intro t ht ht' hdis A q hq
    have ht0 : 0 < t := hS.level_pos.trans_le ht
    have hA40 := hS.outer_le_forty A
    have hsinh := IsEnd.sinh_dist_mer_le hX hS.developing (hS.isEnd A)
      (hS.free_of_disjoint ht ht' hdis (i := A) (x := q) (by linarith)) (by linarith)
    have hR0 : 0 < (E A).radius t := lt_trans (by positivity) (hS.two_mul_lt_radius A ht ht')
    have hp : (E A).profile (infDist q (E A).carrier) ≤
        (E A).profile ((E A).radius t + 2 * t) :=
      (EndData.strictMono_profile (hA A) (hB A)).monotone (by linarith)
    have hR := EndData.profile_radius (hA A) (hB A) ht0
    simp only [EndData.profile, exp_add, neg_add] at hp hsinh hR
    have u1 : exp (2 * t) - 1 ≤ 3 * t := by
      have e1 : exp (2 * t) ≤ 1 / (1 - 2 * t) := exp_bound_div_one_sub_of_interval
        (by linarith) (by linarith)
      have e2 : 1 / (1 - 2 * t) ≤ 1 + 3 * t := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have u2 : 1 - exp (-(2 * t)) ≤ 2 * t := by linarith [one_sub_le_exp_neg (2 * t)]
    set R := (E A).radius t
    have hb : (E A).inner * exp (-R) ≤ 1 / 40 :=
      (mul_le_of_le_one_right (hB A) (exp_le_one_iff.2 (by linarith))).trans
        ((hS.isEnd A).inner_le.trans hA40)
    have hoe : 0 ≤ (E A).outer * exp R := mul_nonneg (hA A).le (exp_pos _).le
    have hie : 0 ≤ (E A).inner * exp (-R) := mul_nonneg (hB A) (exp_pos _).le
    have hs : sinh (dist q ((E A).mer q) / 2) ≤ 3 * t / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left u1 hoe, mul_le_mul_of_nonneg_left u2 hie]
    linarith [self_le_sinh_iff.2 (div_nonneg (dist_nonneg (x := q) (y := (E A).mer q)) zero_le_two)]
  · intro A B hAB y
    linarith [hS.le_add_infDist hX A B (hS.separated A B hAB) y]

/-- **The gap of two ends.** -/
theorem radius_add_le_dist {i j : ι} (hij : i ≠ j) {a b : X} (ha : a ∈ (E i).carrier)
    (hb : b ∈ (E j).carrier) : (E i).radius (1 / 20) + (E j).radius (1 / 20) ≤ dist a b := by
  have h := hS.radius_add_le_infDist hX hij a
  rw [infDist_zero_of_mem ha] at h
  linarith [infDist_le_dist_of_mem (x := a) hb]

/-- A point of a tube, or within `10000` outside it, is free. -/
theorem free {i : ι} {x : X} (hx : infDist x (E i).carrier ≤ (E i).radius (1 / 20) + 10000) :
    ∀ y ∈ Sing, y ∉ (E i).carrier → ∀ a ∈ (E i).carrier,
      infDist x (E i).carrier < dist a y := by
  intro y hy hyi a ha
  obtain ⟨j, hj⟩ := hS.sing_subset y hy
  linarith [hS.radius_add_le_dist hX (fun e : i = j => hyi (e ▸ hj)) ha hj,
    hS.ten_thousand_lt_radius j]

end IsEndSystem

end Hyperbolic.Branched

/-
Every trivalent ribbon graph has a drawing in space.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A drawing of every thickened trivalent graph

The vertices are combs with three upright legs, side by side along the first axis. Every edge
rises straight from its two legs and is closed by a rainbow. Before the rainbows begin, each edge
is sheared in depth into a layer of its own, so that rainbows do not meet.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_base_eq`: a trivalent ribbon graph has a drawing
  with any chosen dart at each vertex as the first leg.
* `LatticeConjectures.Skein.ThickGraph.nonempty`: a trivalent ribbon graph has a drawing.
-/

open CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

namespace Rainbow

/-- How far a rainbow has turned at a time, as a share of the half turn. -/
def turnShare (s : ℝ) : ℝ :=
  smoothTransition (4 * s - 3 / 2)

/-- The height of a rainbow before the turn is added: up at unit speed, and down again. -/
def rise (s : ℝ) : ℝ :=
  s + turnShare s * (1 - 2 * s)

/-- The turn is symmetric in time. -/
theorem turnShare_one_sub (s : ℝ) : turnShare (1 - s) = 1 - turnShare s := by
  rw [turnShare, turnShare, ← Real.smoothTransition_one_sub]
  ring_nf

/-- The height is symmetric in time. -/
theorem rise_one_sub (s : ℝ) : rise (1 - s) = rise s := by
  rw [rise, rise, turnShare_one_sub]
  ring

/-- Up to three eighths the edge is straight. -/
theorem turnShare_eq_zero {s : ℝ} (h : s ≤ 3 / 8) : turnShare s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- From five eighths on the edge is straight. -/
theorem turnShare_eq_one {s : ℝ} (h : 5 / 8 ≤ s) : turnShare s = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- While the edge turns, it is high up. -/
theorem three_eighths_le_rise {s : ℝ} (h1 : 3 / 8 ≤ s) (h2 : s ≤ 5 / 8) : 3 / 8 ≤ rise s := by
  have h := smoothTransition.nonneg (4 * s - 3 / 2)
  have h' := smoothTransition.le_one (4 * s - 3 / 2)
  simp only [rise, turnShare]
  nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h1), mul_nonneg h (sub_nonneg.2 h2)]

/-- The first half turns less than half way, and climbs. -/
theorem turnShare_lt_half {s : ℝ} (h : s < 1 / 2) : turnShare s < 1 / 2 :=
  Real.smoothTransition_lt_half (by linarith)

/-- Half way the turn is half done. -/
theorem turnShare_half : turnShare (1 / 2) = 1 / 2 := by
  rw [turnShare, show 4 * (1 / 2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, Real.smoothTransition_half]

/-- The height increases up to the middle. -/
theorem rise_lt_rise {s t : ℝ} (hst : s < t) (ht : t ≤ 1 / 2) : rise s < rise t := by
  have hmono : turnShare s ≤ turnShare t := smoothTransition.monotone (by linarith)
  have hs : turnShare s < 1 / 2 := turnShare_lt_half (by linarith)
  simp only [rise]
  nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 hs), mul_nonneg (sub_nonneg.2 hmono)
    (show 0 ≤ 1 - 2 * t by linarith)]

/-- The sign that makes the radius of a rainbow positive. -/
def side (h : ℝ) : ℝ :=
  if 0 < h then 1 else -1

/-- The radius of a rainbow with half width `h` at the place `u` across it is positive. -/
theorem radius_pos {h u : ℝ} (hh : 1 / 2 ≤ |h|) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < side h * (h - u / 4) := by
  obtain ⟨h1, h2⟩ := hu
  unfold side
  split_ifs with hpos
  · rw [abs_of_pos hpos] at hh
    linarith
  · rw [abs_of_nonpos (not_lt.1 hpos)] at hh
    linarith

/-- The first coordinate of a rainbow from the leg at `a` to the leg at `b`. -/
def planeX (a b s u : ℝ) : ℝ :=
  (a + b) / 2 + ((a - b) / 2 - u / 4) * cos (π * turnShare s)

/-- The second coordinate of a rainbow from the leg at `a` to the leg at `b`. -/
def planeY (a b s u : ℝ) : ℝ :=
  1 + 4 * rise s + side ((a - b) / 2) * ((a - b) / 2 - u / 4) * sin (π * turnShare s)

/-- The rainbow from the leg at `a` to the leg at `b`, sheared to the depth `H` as it rises. -/
def chart (a b H : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (planeX a b q.1 q.2.1, planeY a b q.1 q.2.1,
    q.2.2 + H * smoothTransition (2 * (planeY a b q.1 q.2.1 - 2)))

/-- A rainbow is smooth. -/
theorem contDiff_chart (a b H : ℝ) : ContDiff ℝ ∞ (chart a b H) := by
  unfold chart planeX planeY rise turnShare
  fun_prop

variable {a b H : ℝ}

/-- A rainbow starts straight up from its first leg. -/
theorem plane_of_le {s : ℝ} (hs : s ≤ 3 / 8) (u : ℝ) :
    planeX a b s u = a - u / 4 ∧ planeY a b s u = 1 + 4 * s := by
  simp only [planeX, planeY, rise, turnShare_eq_zero hs]
  norm_num
  ring

/-- A rainbow comes straight down to its second leg. -/
theorem plane_of_ge {s : ℝ} (hs : 5 / 8 ≤ s) (u : ℝ) :
    planeX a b s u = b + u / 4 ∧ planeY a b s u = 1 + 4 * (1 - s) := by
  simp only [planeX, planeY, rise, turnShare_eq_one hs]
  norm_num
  constructor <;> ring

/-- A rainbow is low only where it is straight. -/
theorem straight_of_low {s u : ℝ} (hab : 1 / 2 ≤ |(a - b) / 2|) (hu : u ∈ Ioo (-1 : ℝ) 1)
    (hy : planeY a b s u < 5 / 2) :
    (s < 3 / 8 ∧ planeX a b s u = a - u / 4 ∧ planeY a b s u = 1 + 4 * s) ∨
      (5 / 8 < s ∧ planeX a b s u = b + u / 4 ∧ planeY a b s u = 1 + 4 * (1 - s)) := by
  by_cases h1 : s < 3 / 8
  · exact Or.inl ⟨h1, plane_of_le h1.le u⟩
  by_cases h2 : 5 / 8 < s
  · exact Or.inr ⟨h2, plane_of_ge h2.le u⟩
  push Not at h1 h2
  exfalso
  have h3 := three_eighths_le_rise h1 h2
  have h4 : 0 ≤ side ((a - b) / 2) * ((a - b) / 2 - u / 4) * sin (π * turnShare s) :=
    mul_nonneg (radius_pos hab hu).le (sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le (smoothTransition.nonneg _))
      (mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)))
  simp only [planeY] at hy
  linarith

/-- The cosine of the turn is positive before the middle. -/
theorem cos_turn_pos {s : ℝ} (h : s < 1 / 2) : 0 < cos (π * turnShare s) := by
  refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have := mul_nonneg pi_pos.le (smoothTransition.nonneg (4 * s - 3 / 2))
    simp only [turnShare]
    linarith [pi_pos]
  · nlinarith [turnShare_lt_half h, pi_pos]

/-- On one half a point of the plane determines the time and the radius. -/
theorem eq_of_half {s t r r' : ℝ} (hr : 0 < r) (hst : s < t) (ht : t < 1 / 2)
    (hx : r * cos (π * turnShare s) = r' * cos (π * turnShare t))
    (hy : 4 * rise s + r * sin (π * turnShare s) = 4 * rise t + r' * sin (π * turnShare t)) :
    False := by
  have hmono : turnShare s ≤ turnShare t := smoothTransition.monotone (by linarith)
  have h0 : 0 ≤ π * turnShare s := mul_nonneg pi_pos.le (smoothTransition.nonneg _)
  have hle : π * turnShare s ≤ π * turnShare t := mul_le_mul_of_nonneg_left hmono pi_pos.le
  have hhalf : π * turnShare t ≤ π / 2 := by nlinarith [turnShare_lt_half ht, pi_pos]
  have hc : 0 < cos (π * turnShare t) := cos_turn_pos ht
  have hcc : cos (π * turnShare t) ≤ cos (π * turnShare s) :=
    cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [pi_pos]) hle
  have hrr : r ≤ r' := by nlinarith [mul_le_mul_of_nonneg_left hcc hr.le]
  have hss : sin (π * turnShare s) ≤ sin (π * turnShare t) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hhalf hle
  have hs0 : 0 ≤ sin (π * turnShare s) :=
    sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  nlinarith [rise_lt_rise hst ht.le, mul_le_mul hrr hss hs0 (by linarith : 0 ≤ r')]

/-- A point of the plane determines time and place across a rainbow. -/
theorem plane_injective {s t u w : ℝ} (hab : 1 / 2 ≤ |(a - b) / 2|) (hu : u ∈ Ioo (-1 : ℝ) 1)
    (hw : w ∈ Ioo (-1 : ℝ) 1) (hx : planeX a b s u = planeX a b t w)
    (hy : planeY a b s u = planeY a b t w) : s = t ∧ u = w := by
  have hsig : side ((a - b) / 2) * side ((a - b) / 2) = 1 := by unfold side; split_ifs <;> norm_num
  set σ := side ((a - b) / 2)
  set r := σ * ((a - b) / 2 - u / 4) with hrdef
  set r' := σ * ((a - b) / 2 - w / 4) with hrdef'
  have hr : 0 < r := radius_pos hab hu
  have hr' : 0 < r' := radius_pos hab hw
  have hx' : r * cos (π * turnShare s) = r' * cos (π * turnShare t) := by
    simp only [planeX] at hx
    rw [hrdef, hrdef', mul_assoc, mul_assoc]
    congr 1
    linarith
  have hy' : 4 * rise s + r * sin (π * turnShare s) = 4 * rise t + r' * sin (π * turnShare t) := by
    change 1 + 4 * rise s + r * sin (π * turnShare s) =
      1 + 4 * rise t + r' * sin (π * turnShare t) at hy
    linarith
  have hu' : r = r' → u = w := fun h => by
    have h' : σ * r = σ * r' := by rw [h]
    rw [hrdef, hrdef', ← mul_assoc, ← mul_assoc, hsig] at h'
    linarith
  have hsign : ∀ z : ℝ, 1 / 2 < z → cos (π * turnShare z) < 0 := fun z hz => by
    have h := cos_turn_pos (show 1 - z < 1 / 2 by linarith)
    rw [turnShare_one_sub, mul_sub, mul_one, cos_pi_sub] at h
    linarith
  have hzero : cos (π * turnShare (1 / 2)) = 0 := by
    rw [turnShare_half, ← cos_pi_div_two]
    ring_nf
  have key : s = t := by
    rcases lt_trichotomy s (1 / 2) with hs | hs | hs <;>
      rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rcases lt_trichotomy s t with h | h | h
      · exact (eq_of_half hr h ht hx' hy').elim
      · exact h
      · exact (eq_of_half hr' h hs hx'.symm hy'.symm).elim
    · subst ht; nlinarith [cos_turn_pos hs]
    · nlinarith [cos_turn_pos hs, hsign t ht]
    · subst hs; nlinarith [cos_turn_pos ht]
    · rw [hs, ht]
    · subst hs; nlinarith [hsign t ht]
    · nlinarith [hsign s hs, cos_turn_pos ht]
    · subst ht; nlinarith [hsign s hs]
    · have e : ∀ z, turnShare z = 1 - turnShare (1 - z) := fun z => by
        rw [turnShare_one_sub]; ring
      rw [e s, e t, mul_sub, mul_sub, mul_one, cos_pi_sub, cos_pi_sub] at hx'
      rw [e s, e t, ← rise_one_sub s, ← rise_one_sub t, mul_sub, mul_sub, mul_one, sin_pi_sub,
        sin_pi_sub] at hy'
      have hx'' : r * cos (π * turnShare (1 - s)) = r' * cos (π * turnShare (1 - t)) := by
        linarith
      rcases lt_trichotomy (1 - s) (1 - t) with h | h | h
      · exact (eq_of_half hr h (by linarith) hx'' hy').elim
      · linarith
      · exact (eq_of_half hr' h (by linarith) hx''.symm hy'.symm).elim
  subst key
  refine ⟨rfl, hu' ?_⟩
  rcases lt_trichotomy s (1 / 2) with hs | hs | hs
  · exact mul_right_cancel₀ (cos_turn_pos hs).ne' hx'
  · subst hs
    rw [turnShare_half, show π * (1 / 2) = π / 2 by ring, sin_pi_div_two] at hy'
    linarith
  · exact mul_right_cancel₀ (hsign s hs).ne hx'

/-- The turn has a nonnegative speed, positive in the middle. -/
theorem deriv_turnShare (s : ℝ) :
    ∃ θ' : ℝ, HasDerivAt turnShare θ' s ∧ 0 ≤ θ' ∧ (s = 1 / 2 → 0 < θ') := by
  have h1 : HasDerivAt smoothTransition (deriv smoothTransition (4 * s - 3 / 2)) (4 * s - 3 / 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt turnShare (deriv smoothTransition (4 * s - 3 / 2) * 4) s :=
    (h1.comp s (((hasDerivAt_id s).const_mul (4 : ℝ)).sub_const (3 / 2))).congr_deriv (by ring)
  refine ⟨_, h2, mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num), fun hs => ?_⟩
  subst hs
  norm_num
  rw [Real.smoothTransition_hasDerivAt_half.deriv]
  exact two_pos

/-- A rainbow keeps the orientation. -/
theorem det_pos_chart (hab : 1 / 2 ≤ |(a - b) / 2|) {q : ℝ × ℝ × ℝ}
    (hu : q.2.1 ∈ Ioo (-1 : ℝ) 1) : 0 < det3 (fderiv ℝ (chart a b H) q (1, 0, 0))
      (fderiv ℝ (chart a b H) q (0, 1, 0)) (fderiv ℝ (chart a b H) q (0, 0, 1)) := by
  obtain ⟨s, u, z⟩ := q
  change u ∈ Ioo (-1 : ℝ) 1 at hu
  obtain ⟨θ', hθ, hθ0, hθ1⟩ := deriv_turnShare s
  have hd : HasFDerivAt (chart a b H) (fderiv ℝ (chart a b H) (s, u, z)) (s, u, z) :=
    ((contDiff_chart a b H).differentiable (by norm_num) _).hasFDerivAt
  set L := fderiv ℝ (chart a b H) (s, u, z)
  have ls := hd.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s ((u, z) : ℝ × ℝ)))
  have lu := hd.comp_hasDerivAt u
    ((hasDerivAt_const u s).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u z)))
  have lz := hd.comp_hasDerivAt z
    ((hasDerivAt_const z s).prodMk ((hasDerivAt_const z u).prodMk (hasDerivAt_id z)))
  have hz : L (0, 0, 1) = (0, 0, 1) := by
    refine lz.unique ?_
    exact (hasDerivAt_const z (planeX a b s u)).prodMk ((hasDerivAt_const z (planeY a b s u)).prodMk
      ((hasDerivAt_id z).add_const (H * smoothTransition (2 * (planeY a b s u - 2)))))
  set σ := side ((a - b) / 2)
  set c := cos (π * turnShare s) with hc
  set S := sin (π * turnShare s) with hS
  set h := (a - b) / 2 - u / 4 with hh
  have hπθ : HasDerivAt (fun x => π * turnShare x) (π * θ') s := hθ.const_mul π
  have hrise : HasDerivAt rise (1 + (θ' * (1 - 2 * s) + turnShare s * (-2))) s := by
    unfold rise
    refine (hasDerivAt_id s).add (hθ.mul ?_)
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
  have xs : (L (1, 0, 0)).1 = h * (-S * (π * θ')) := by
    refine (hasFDerivAt_fst.comp_hasDerivAt s ls).unique ?_
    exact ((hπθ.cos.const_mul h).const_add _)
  have ys : (L (1, 0, 0)).2.1 =
      4 * (1 + (θ' * (1 - 2 * s) + turnShare s * (-2))) + σ * h * (c * (π * θ')) := by
    refine (hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s ls)).unique ?_
    exact ((hrise.const_mul 4).const_add 1).add (hπθ.sin.const_mul (σ * h))
  have hinner : HasDerivAt (fun x : ℝ => (a - b) / 2 - x / 4) (-(1 / 4)) u := by
    simpa using ((hasDerivAt_id u).div_const (4 : ℝ)).const_sub ((a - b) / 2)
  have xu : (L (0, 1, 0)).1 = -(1 / 4) * c := by
    refine (hasFDerivAt_fst.comp_hasDerivAt u lu).unique ?_
    exact (hinner.mul_const c).const_add _
  have yu : (L (0, 1, 0)).2.1 = σ * -(1 / 4) * S := by
    refine (hasFDerivAt_fst.comp_hasDerivAt u (hasFDerivAt_snd.comp_hasDerivAt u lu)).unique ?_
    exact ((hinner.const_mul σ).mul_const S).const_add (1 + 4 * rise s)
  have key : det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) = 1 / 4 * (σ * h * (π * θ')) +
      c * (1 + (θ' * (1 - 2 * s) + turnShare s * (-2))) := by
    rw [hz]
    simp only [det3, xs, ys, xu, yu]
    have hcs : S ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    linear_combination (1 / 4 * σ * h * π * θ') * hcs
  rw [key]
  have hr : 0 < σ * h := radius_pos hab hu
  have hA : 0 ≤ 1 / 4 * (σ * h * (π * θ')) := by positivity
  rcases lt_trichotomy s (1 / 2) with hs | hs | hs
  · have hg : 0 < 1 + (θ' * (1 - 2 * s) + turnShare s * (-2)) := by
      nlinarith [turnShare_lt_half hs]
    nlinarith [mul_pos (cos_turn_pos hs) hg]
  · have : c = 0 := by
      rw [hc, hs, turnShare_half, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]
    rw [this, zero_mul, add_zero]
    have := hθ1 hs
    positivity
  · have h1 := turnShare_lt_half (show 1 - s < 1 / 2 by linarith)
    have h2 := cos_turn_pos (show 1 - s < 1 / 2 by linarith)
    rw [turnShare_one_sub] at h1
    rw [turnShare_one_sub, mul_sub, mul_one, cos_pi_sub] at h2
    have hg : 1 + (θ' * (1 - 2 * s) + turnShare s * (-2)) < 0 := by nlinarith
    nlinarith [mul_pos_of_neg_of_neg (show c < 0 by linarith) hg]

/-- A rainbow is a positive map of the chart of an edge. -/
theorem isPositiveMap_chart (hab : 1 / 2 ≤ |(a - b) / 2|) :
    IsPositiveMap (chart a b H) bandDom where
  contDiffOn := (contDiff_chart a b H).contDiffOn
  injOn := by
    rintro ⟨s, u, z⟩ hq ⟨t, w, z'⟩ hq' he
    simp only [chart, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := plane_injective hab hq.2.1 hq'.2.1 he.1 he.2.1
    exact Prod.ext rfl (Prod.ext rfl (by simpa using he.2.2))
  det_pos _ hq := det_pos_chart hab hq.2.1

/-- Rainbows with separated legs in different layers are disjoint. -/
theorem disjoint_chart {a' b' H' : ℝ} (hab : 1 / 2 ≤ |(a - b) / 2|)
    (hab' : 1 / 2 ≤ |(a' - b') / 2|) (hH : 2 ≤ |H - H'|) (h1 : 1 / 2 ≤ |a - a'|)
    (h2 : 1 / 2 ≤ |a - b'|) (h3 : 1 / 2 ≤ |b - a'|) (h4 : 1 / 2 ≤ |b - b'|) :
    Disjoint (chart a b H '' bandDom) (chart a' b' H' '' bandDom) := by
  rw [disjoint_left]
  rintro _ ⟨⟨s, u, z⟩, hq, rfl⟩ ⟨⟨t, w, z'⟩, hq', he⟩
  obtain ⟨-, ⟨hu1, hu2⟩, hz1, hz2⟩ := hq
  obtain ⟨-, ⟨hw1, hw2⟩, hz1', hz2'⟩ := hq'
  dsimp only at hu1 hu2 hz1 hz2 hw1 hw2 hz1' hz2'
  simp only [chart, Prod.mk.injEq] at he
  obtain ⟨hx, hy, hz⟩ := he
  by_cases hlow : planeY a b s u < 5 / 2
  · rcases straight_of_low hab ⟨hu1, hu2⟩ hlow with ⟨-, ha, -⟩ | ⟨-, ha, -⟩ <;>
      rcases straight_of_low hab' ⟨hw1, hw2⟩ (hy ▸ hlow) with ⟨-, hb, -⟩ | ⟨-, hb, -⟩
    · rcases le_abs'.1 h1 with h | h <;> linarith
    · rcases le_abs'.1 h2 with h | h <;> linarith
    · rcases le_abs'.1 h3 with h | h <;> linarith
    · rcases le_abs'.1 h4 with h | h <;> linarith
  · rw [hy, smoothTransition.one_of_one_le (by linarith)] at hz
    rcases le_abs'.1 hH with h | h <;> linarith

/-- Where a rainbow has not risen above a comb it runs straight, without a shear. -/
theorem chart_of_lt {q : ℝ × ℝ × ℝ} (hab : 1 / 2 ≤ |(a - b) / 2|)
    (hu : q.2.1 ∈ Ioo (-1 : ℝ) 1) (hy : planeY a b q.1 q.2.1 < 2) :
    (q.1 < 1 / 4 ∧ (chart a b H q).1 = a - q.2.1 / 4) ∨
      (3 / 4 < q.1 ∧ (chart a b H q).1 = b + q.2.1 / 4) := by
  rcases straight_of_low (s := q.1) (u := q.2.1) hab hu (by linarith) with
    ⟨-, hx, hy'⟩ | ⟨-, hx, hy'⟩
  · exact Or.inl ⟨by linarith, hx⟩
  · exact Or.inr ⟨by linarith, hx⟩

/-- The start of a rainbow. -/
theorem chart_start {q : ℝ × ℝ × ℝ} (h : q.1 < 1 / 4) :
    chart a b H q = (a - q.2.1 / 4, 1 + 4 * q.1, q.2.2) := by
  obtain ⟨hx, hy⟩ := plane_of_le (a := a) (b := b) (show q.1 ≤ 3 / 8 by linarith) q.2.1
  rw [chart, hx, hy, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The end of a rainbow. -/
theorem chart_end {q : ℝ × ℝ × ℝ} (h : 3 / 4 < q.1) :
    chart a b H q = (b + q.2.1 / 4, 1 + 4 * (1 - q.1), q.2.2) := by
  obtain ⟨hx, hy⟩ := plane_of_ge (a := a) (b := b) (show 5 / 8 ≤ q.1 by linarith) q.2.1
  rw [chart, hx, hy, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

end Rainbow

namespace ThickGraph

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

open Rainbow

/-- A leg stands at one of `1`, `0`, `-1`. -/
theorem legPosition_cases (base : V → D) (d : D) :
    legPosition Γ base d = 1 ∨ legPosition Γ base d = 0 ∨ legPosition Γ base d = -1 := by
  unfold legPosition
  split_ifs <;> simp

/-- The three legs of a vertex of a trivalent graph stand apart. -/
theorem legPosition_injective (hΓ : Γ.IsTrivalent) {base : V → D}
    (hbase : ∀ v, Γ.vert (base v) = v) {d d' : D} (hv : Γ.vert d = Γ.vert d')
    (h : legPosition Γ base d = legPosition Γ base d') : d = d' := by
  unfold legPosition at h
  rw [hv] at h
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := base (Γ.vert d')) (d := d)
      (by rw [hbase, hv]) with e | e | e <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := base (Γ.vert d')) (d := d')
        (by rw [hbase]) with e' | e' | e' <;>
    · refine e.trans (Eq.trans ?_ e'.symm)
      generalize base (Γ.vert d') = r at e e' h
      subst e e'
      first
        | rfl
        | norm_num [hΓ.rot_ne, hΓ.rot_rot_ne, hΓ.rot_rot_ne_rot] at h

/-- With places eight apart the feet of different legs are one apart. -/
theorem one_le_abs_sub_foot (hΓ : Γ.IsTrivalent) {base : V → D} (hbase : ∀ v, Γ.vert (base v) = v)
    {place : V → ℝ} (hplace : ∀ v w, v ≠ w → 8 ≤ |place v - place w|) {d d' : D} (h : d ≠ d') :
    1 ≤ |place (Γ.vert d) + legPosition Γ base d -
      (place (Γ.vert d') + legPosition Γ base d')| := by
  rcases legPosition_cases (Γ := Γ) base d with e | e | e <;>
    rcases legPosition_cases (Γ := Γ) base d' with e' | e' | e' <;>
  · by_cases hv : Γ.vert d = Γ.vert d'
    · first
        | exact absurd (legPosition_injective hΓ hbase hv (e.trans e'.symm)) h
        | (simp only [hv, e, e']; norm_num)
    · rcases le_abs'.1 (hplace _ _ hv) with h8 | h8
      · exact le_abs'.2 (Or.inl (by simp only [e, e']; linarith))
      · exact le_abs'.2 (Or.inr (by simp only [e, e']; linarith))

/-- **Every trivalent ribbon graph has a drawing in space**, with any chosen dart at each
vertex as the first leg. -/
theorem exists_base_eq (hΓ : Γ.IsTrivalent) (base : V → D) (hbase : ∀ v, Γ.vert (base v) = v) :
    ∃ G : ThickGraph Γ, G.base = base := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have : Finite E := Finite.of_surjective Γ.edge Γ.edge_surjective
  obtain ⟨nV, ⟨iV⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨nE, ⟨iE⟩⟩ := Finite.exists_equiv_fin E
  let tail : E → D := Function.surjInv Γ.edge_surjective
  have htail : ∀ e, Γ.edge (tail e) = e := Function.surjInv_eq Γ.edge_surjective
  let place : V → ℝ := fun v => 8 * ((iV v).val : ℝ)
  let leg : D → ℝ := fun d => place (Γ.vert d) + legPosition Γ base d
  have hplace : ∀ v w, v ≠ w → 8 ≤ |place v - place w| := fun v w h => by
    have hne : (iV v).val ≠ (iV w).val := fun e => h (iV.injective (Fin.ext e))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : ((iV v).val : ℝ) + 1 ≤ (iV w).val := by exact_mod_cast hlt
      exact le_abs'.2 (Or.inl (by simp only [place]; linarith))
    · have : ((iV w).val : ℝ) + 1 ≤ (iV v).val := by exact_mod_cast hlt
      exact le_abs'.2 (Or.inr (by simp only [place]; linarith))
  have hleg : ∀ d d', d ≠ d' → 1 ≤ |leg d - leg d'| := fun d d' h =>
    one_le_abs_sub_foot hΓ hbase hplace h
  have hfoot : ∀ e, 1 / 2 ≤ |(leg (tail e) - leg (Γ.flip (tail e))) / 2| := fun e => by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hleg _ _ (Γ.flip_ne (tail e)).symm]
  let depth : E → ℝ := fun e => 3 * ((iE e).val : ℝ)
  have hvert : ∀ v, IsPositiveMap (fun p : ℝ × ℝ × ℝ => (place v + p.1, p.2)) vertexDom := fun v =>
    { contDiffOn := ContDiff.contDiffOn (by fun_prop)
      injOn := fun p _ q _ h => by
        simp only [Prod.mk.injEq, add_right_inj] at h
        exact Prod.ext h.1 h.2
      det_pos := fun p _ => by
        have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (place v + p.1, p.2))
            (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
          have := (hasFDerivAt_id (𝕜 := ℝ) p).const_add ((place v, 0, 0) : ℝ × ℝ × ℝ)
          simpa [Prod.ext_iff] using this.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q => by simp [Prod.ext_iff])
        simp [hd.fderiv, det3] }
  refine ⟨{
    base := base
    tail := tail
    vertexMap := fun v p => (place v + p.1, p.2)
    bandMap := fun e => chart (leg (tail e)) (leg (Γ.flip (tail e))) (depth e)
    vert_base := hbase
    edge_tail := htail
    vertexMap_positive := hvert
    bandMap_positive := fun e => isPositiveMap_chart (hfoot e)
    bandMap_start := fun e q _ h => by
      rw [chart_start h]
      simp only [leg, add_sub_assoc]
    bandMap_end := fun e q _ h => by
      rw [chart_end h]
      simp only [leg, add_assoc]
    vertexMap_disjoint := ?_
    bandMap_disjoint := ?_
    overlap := ?_ }, rfl⟩
  · intro v w h
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨hp1, hp2⟩, -⟩ := hp
    obtain ⟨⟨hp1', hp2'⟩, -⟩ := hp'
    rcases le_abs'.1 (hplace v w h) with h8 | h8 <;> linarith [he.1]
  · intro e e' h
    have hd : 2 ≤ |depth e - depth e'| := by
      have hne : (iE e).val ≠ (iE e').val := fun h' => h (iE.injective (Fin.ext h'))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : ((iE e).val : ℝ) + 1 ≤ (iE e').val := by exact_mod_cast hlt
        exact le_abs'.2 (Or.inl (by simp only [depth]; linarith))
      · have : ((iE e').val : ℝ) + 1 ≤ (iE e).val := by exact_mod_cast hlt
        exact le_abs'.2 (Or.inr (by simp only [depth]; linarith))
    have hsep : ∀ x y, Γ.edge x = e → Γ.edge y = e' → 1 / 2 ≤ |leg x - leg y| :=
      fun x y hx hy => by
        linarith [hleg x y fun hxy => h (by rw [← hx, ← hy, hxy])]
    have hfl : ∀ e, Γ.edge (Γ.flip (tail e)) = e := fun e => by
      rw [CombinatorialMapB.edge_flip_apply, htail]
    exact disjoint_chart (hfoot e) (hfoot e') hd (hsep _ _ (htail e) (htail e'))
      (hsep _ _ (htail e) (hfl e')) (hsep _ _ (hfl e) (htail e')) (hsep _ _ (hfl e) (hfl e'))
  · intro e q hq v p hp he
    obtain ⟨⟨hp1, hp2⟩, ⟨-, hp4⟩, -⟩ := hp
    have hy : planeY (leg (tail e)) (leg (Γ.flip (tail e))) q.1 q.2.1 < 2 := by
      have : planeY (leg (tail e)) (leg (Γ.flip (tail e))) q.1 q.2.1 = p.2.1 :=
        congrArg (fun x => x.2.1) he
      linarith
    have hx : (chart (leg (tail e)) (leg (Γ.flip (tail e))) (depth e) q).1 = place v + p.1 :=
      congrArg Prod.fst he
    obtain ⟨-, ⟨hu1, hu2⟩, -⟩ := hq
    have hsame : ∀ x, |leg x - place v| < 5 / 2 → v = Γ.vert x := fun x hx => by
      by_contra hne
      obtain ⟨h1, h2⟩ := abs_lt.1 hx
      rcases le_abs'.1 (hplace _ _ hne) with h8 | h8 <;>
        rcases legPosition_cases (Γ := Γ) base x with e1 | e1 | e1 <;>
        · simp only [leg, e1] at h1 h2
          linarith
    rcases chart_of_lt (H := depth e) (hfoot e) ⟨hu1, hu2⟩ hy with ⟨hs, h⟩ | ⟨hs, h⟩
    · exact Or.inl ⟨hs, hsame _ (abs_lt.2 ⟨by linarith, by linarith⟩)⟩
    · exact Or.inr ⟨hs, hsame _ (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

/-- A trivalent ribbon graph has a drawing in space. -/
theorem nonempty (hΓ : Γ.IsTrivalent) : Nonempty (ThickGraph Γ) :=
  let ⟨G, _⟩ := exists_base_eq hΓ (Function.surjInv Γ.vert_surjective)
    (Function.surjInv_eq Γ.vert_surjective)
  ⟨G⟩

end ThickGraph

end LatticeConjectures.Skein

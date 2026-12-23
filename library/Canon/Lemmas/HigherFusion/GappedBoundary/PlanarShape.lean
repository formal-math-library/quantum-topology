/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarCuts
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSpace

/-!
# The space of planar surfaces with prescribed cuts

A planar surface is prescribed near its cuts in the direction `1`: at each point of the plane it
belongs to a sheet that falls in the direction `x`, or it is above or below the cut, or it is the
graph of a given function.  These conditions are convex, also when the levels of the cuts and the
slope of the sheet move, and so the surfaces form a convex space of planar bordisms.

## Main definitions

* `HigherFusion.PlanarShape`: what is prescribed.
* `HigherFusion.PlanarShape.IsSurface`: the surfaces of this shape.
* `HigherFusion.PlanarShape.space`: the convex space of planar bordisms that they form.
-/

open HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

/-- **Shapes of planar surfaces**: cuts in the directions `0` and `2`, the part of the plane with
the sheet, and for each cut in the direction `1` the parts where the surface is above or below it,
and the functions whose graphs it contains in the rest. -/
structure PlanarShape (k : Fin 3 → ℕ) where
  /-- The cuts in the direction `0`. -/
  d : Fin (k 0 + 1) → ℝ × ℝ
  /-- The cuts in the direction `2`. -/
  e : Fin (k 2 + 1) → ℝ × ℝ
  /-- The part with the sheet. -/
  sheet : Set (ℝ × ℝ)
  /-- The part where the surface is above a cut. -/
  above : Fin (k 1 + 1) → Set (ℝ × ℝ)
  /-- The part where the surface is below a cut. -/
  below : Fin (k 1 + 1) → Set (ℝ × ℝ)
  /-- The graphs in a cut. -/
  ι : Fin (k 1 + 1) → Type
  /-- The functions, measured from the level of the cut. -/
  g : ∀ j, ι j → ℝ × ℝ → ℝ
  /-- A bound for the sheet and the levels of the cuts. -/
  R : ℝ
  /-- A lower bound for the slope of the sheet. -/
  slope : ℝ
  slope_pos : 0 < slope
  lt_d : ∀ j, (d j).1 < (d j).2
  lt_e : ∀ j, (e j).1 < (e j).2
  mono_d : Monotone d
  mono_e : Monotone e
  isOpen : IsOpen sheet
  continuous : ∀ j i, Continuous (g j i)
  regular : ∀ j i q, g j i q ∈ Icc 0 1 → ∃ v, fderiv ℝ (g j i) q v ≠ 0
  cover : ∀ j q, q ∈ sheet ∨ q ∈ above j ∨ q ∈ below j ∨ ∃ i, g j i q ∈ Ioo (-1 / 8) (9 / 8)
  cover_cut : ∀ j x t, t ∈ Icc (d j).1 (d j).2 →
    (x, t) ∈ sheet ∨ (x, t) ∈ above (Fin.last _) ∨ (x, t) ∈ below 0
  bounded : ∀ x t, t ∈ Ioo (d 0).1 (d (Fin.last _)).2 →
    (x, t) ∈ sheet ∨ (x, t) ∈ above (Fin.last _) ∨ (x, t) ∈ below 0 ∨ |x| ≤ R

namespace PlanarShape

variable {k : Fin 3 → ℕ} (G : PlanarShape k)

/-- The surfaces of a shape, with cuts in the direction `1` at any levels in order. -/
structure IsSurface (c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ c.2
  zero : c.1 0 = G.d
  two : c.1 2 = G.e
  one : ∀ j, (c.1 1 j).2 = (c.1 1 j).1 + 1
  mono : Monotone (c.1 1)
  abs_le : ∀ j, |(c.1 1 j).1| ≤ G.R
  sheet : ∃ r m : ℝ, G.slope ≤ r ∧ |m| ≤ G.R ∧ ∀ q ∈ G.sheet, c.2 q = m - r * q.1
  above : ∀ j, ∀ q ∈ G.above j, (c.1 1 j).2 < c.2 q
  below : ∀ j, ∀ q ∈ G.below j, c.2 q < (c.1 1 j).1
  near : ∀ j i q, G.g j i q ∈ Ioo (-1 / 8) (9 / 8) → c.2 q = G.g j i q + (c.1 1 j).1

theorem convex : Convex ℝ {c | G.IsSurface c} := by
  intro c hc c' hc' a b ha hb hab
  obtain ⟨r, m, hr, hm, hs⟩ := hc.sheet
  obtain ⟨r', m', hr', hm', hs'⟩ := hc'.sheet
  have hpos : 0 < a ∨ 0 < b := by
    by_contra! H
    linarith
  have hlt {x x' y y' : ℝ} (h : x < y) (h' : x' < y') : a * x + b * x' < a * y + b * y' := by
    rcases hpos with h0 | h0
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
        (mul_le_mul_of_nonneg_left h'.le hb)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le ha)
        (mul_lt_mul_of_pos_left h' h0)
  have habs {x x' : ℝ} (h : |x| ≤ G.R) (h' : |x'| ≤ G.R) : |a * x + b * x'| ≤ G.R := by
    have h1 := convex_Icc (-G.R) G.R (abs_le.1 h) (abs_le.1 h') ha hb hab
    exact abs_le.2 h1
  refine ⟨(contDiff_const.smul hc.contDiff).add (contDiff_const.smul hc'.contDiff), ?_, ?_,
    fun j => ?_, fun j j' hj => ?_, fun j => habs (hc.abs_le j) (hc'.abs_le j),
    ⟨a * r + b * r', a * m + b * m', ?_, habs hm hm', fun q hq => ?_⟩,
    fun j q hq => hlt (hc.above j q hq) (hc'.above j q hq),
    fun j q hq => hlt (hc.below j q hq) (hc'.below j q hq), fun j i q hq => ?_⟩
  · change a • c.1 0 + b • c'.1 0 = _
    rw [hc.zero, hc'.zero, ← add_smul, hab, one_smul]
  · change a • c.1 2 + b • c'.1 2 = _
    rw [hc.two, hc'.two, ← add_smul, hab, one_smul]
  · change a * (c.1 1 j).2 + b * (c'.1 1 j).2 = a * (c.1 1 j).1 + b * (c'.1 1 j).1 + 1
    rw [hc.one, hc'.one]
    linear_combination hab
  · exact ⟨add_le_add (mul_le_mul_of_nonneg_left (hc.mono hj).1 ha)
      (mul_le_mul_of_nonneg_left (hc'.mono hj).1 hb), add_le_add
        (mul_le_mul_of_nonneg_left (hc.mono hj).2 ha)
          (mul_le_mul_of_nonneg_left (hc'.mono hj).2 hb)⟩
  · calc G.slope = a * G.slope + b * G.slope := by rw [← add_mul, hab, one_mul]
      _ ≤ a * r + b * r' := add_le_add (mul_le_mul_of_nonneg_left hr ha)
        (mul_le_mul_of_nonneg_left hr' hb)
  · change a * c.2 q + b * c'.2 q = _
    rw [hs q hq, hs' q hq]
    ring
  · change a * c.2 q + b * c'.2 q = _ + (a * (c.1 1 j).1 + b * (c'.1 1 j).1)
    rw [hc.near j i q hq, hc'.near j i q hq]
    linear_combination G.g j i q * hab

variable {G} in
theorem IsSurface.fderiv_sheet {c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : G.IsSurface c) {q : ℝ × ℝ} (hq : q ∈ G.sheet) : fderiv ℝ c.2 q (1, 0) ≠ 0 := by
  obtain ⟨r, m, hr, -, hs⟩ := hc.sheet
  have h1 : c.2 =ᶠ[𝓝 q] fun p => m - r * p.1 :=
    Filter.eventually_of_mem (G.isOpen.mem_nhds hq) hs
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => m - r * p.1) (-(r • ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_mul r).const_sub m
  rw [h1.fderiv_eq, h2.fderiv]
  have h3 : (-(r • ContinuousLinearMap.fst ℝ ℝ ℝ)) ((1 : ℝ), (0 : ℝ)) = -r := by simp
  rw [h3]
  exact neg_ne_zero.2 (G.slope_pos.trans_le hr).ne'

/-- The convex space of planar bordisms with the prescribed cuts. -/
def space : PlanarSpace k where
  carrier := {c | G.IsSurface c}
  convex := G.convex
  lt c hc i j := by
    fin_cases i
    · exact (congrFun hc.zero j).symm ▸ G.lt_d j
    · exact (hc.one j).symm ▸ lt_add_one _
    · exact (congrFun hc.two j).symm ▸ G.lt_e j
  mono c hc i := by
    fin_cases i
    · exact hc.zero.symm ▸ G.mono_d
    · exact hc.mono
    · exact hc.two.symm ▸ G.mono_e
  contDiff c hc := hc.contDiff
  bounded := ⟨G.R + (2 * G.R + 1) / G.slope, fun c hc x t ht hx => by
    obtain ⟨r, m, hr, hm, hs⟩ := hc.sheet
    have h0 := abs_le.1 (hc.abs_le 0)
    have h1 := abs_le.1 (hc.abs_le (Fin.last _))
    have hm' := abs_le.1 hm
    rw [mem_Ioo, hc.one] at hx
    rcases G.bounded x t (hc.zero ▸ ht) with h | h | h | h
    · rw [hs _ h] at hx
      have h2 : G.slope * |x| ≤ 2 * G.R + 1 := by
        refine (mul_le_mul_of_nonneg_right hr (abs_nonneg x)).trans ?_
        rw [← abs_of_pos (G.slope_pos.trans_le hr), ← abs_mul]
        exact abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
      have h3 : |x| ≤ (2 * G.R + 1) / G.slope := (le_div_iff₀' G.slope_pos).2 h2
      linarith [abs_nonneg m]
    · exact absurd (hc.above _ _ h) (by rw [hc.one]; exact hx.2.not_gt)
    · exact absurd (hc.below _ _ h) hx.1.not_gt
    · have h2 : 0 ≤ (2 * G.R + 1) / G.slope :=
        div_nonneg (by linarith [abs_nonneg m]) G.slope_pos.le
      linarith⟩
  cut_zero c hc j x t _ hx hj := by
    rcases G.cover_cut j x t (hc.zero ▸ hj) with h | h | h
    · exact hc.fderiv_sheet h
    · exact absurd (hc.above _ _ h) hx.2.not_gt
    · exact absurd (hc.below _ _ h) hx.1.not_gt
  cut_one c hc j x t _ _ hj := by
    rcases G.cover j (x, t) with h | h | h | ⟨i, h⟩
    · exact ⟨_, hc.fderiv_sheet h⟩
    · exact absurd (hc.above _ _ h) hj.2.not_gt
    · exact absurd (hc.below _ _ h) hj.1.not_gt
    · have hn : c.2 =ᶠ[𝓝 (x, t)] fun p => G.g j i p + (c.1 1 j).1 := Filter.eventually_of_mem
        ((isOpen_Ioo.preimage (G.continuous j i)).mem_nhds h) fun p hp => hc.near j i p hp
      rw [hc.one, hc.near j i _ h] at hj
      obtain ⟨v, hv⟩ := G.regular j i (x, t) ⟨by linarith [hj.1], by linarith [hj.2]⟩
      exact ⟨v, by rwa [hn.fderiv_eq, fderiv_add_const]⟩

/-- The shape of a surface between circles: there is no sheet, and in its cuts in the direction `1`
the surface consists of given graphs only. -/
def ofCuts (d : Fin (k 0 + 1) → ℝ × ℝ) (e : Fin (k 2 + 1) → ℝ × ℝ) {ι : Fin (k 1 + 1) → Type}
    (g : ∀ j, ι j → ℝ × ℝ → ℝ) (R : ℝ) (lt_d : ∀ j, (d j).1 < (d j).2)
    (lt_e : ∀ j, (e j).1 < (e j).2) (mono_d : Monotone d) (mono_e : Monotone e)
    (continuous : ∀ j i, Continuous (g j i))
    (regular : ∀ j i q, g j i q ∈ Icc 0 1 → ∃ v, fderiv ℝ (g j i) q v ≠ 0)
    (hd : ∀ j x t i, t ∈ Icc (d j).1 (d j).2 → 9 / 8 ≤ g (Fin.last _) i (x, t))
    (hR : ∀ x t i, t ∈ Ioo (d 0).1 (d (Fin.last _)).2 → g (Fin.last _) i (x, t) < 9 / 8 → |x| ≤ R) :
    PlanarShape k where
  d := d
  e := e
  sheet := ∅
  above j := {q | ∀ i, 9 / 8 ≤ g j i q}
  below j := {q | ∃ i, g j i q ≤ -1 / 8}
  ι := ι
  g := g
  R := R
  slope := 1
  slope_pos := one_pos
  lt_d := lt_d
  lt_e := lt_e
  mono_d := mono_d
  mono_e := mono_e
  isOpen := isOpen_empty
  continuous := continuous
  regular := regular
  cover j q := by
    by_cases h : ∀ i, 9 / 8 ≤ g j i q
    · exact Or.inr (Or.inl h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (Or.inr ((le_or_gt (g j i q) (-1 / 8)).imp (fun h => ⟨i, h⟩)
        fun h => ⟨i, h, hi⟩))
  cover_cut j x t ht := Or.inr (Or.inl fun i => hd j x t i ht)
  bounded x t ht := by
    by_cases h : ∀ i, 9 / 8 ≤ g (Fin.last _) i (x, t)
    · exact Or.inr (Or.inl h)
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact Or.inr (Or.inr (Or.inr (hR x t i ht hi)))

/-- A height with given cuts is a surface of a shape without sheet. -/
theorem isSurface_of_isCut {c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hs : G.sheet = ∅) (ha : ∀ j, G.above j ⊆ {q | ∀ i, 9 / 8 ≤ G.g j i q})
    (hb : ∀ j, G.below j ⊆ {q | ∃ i, G.g j i q ≤ -1 / 8}) (contDiff : ContDiff ℝ ∞ c.2)
    (zero : c.1 0 = G.d) (two : c.1 2 = G.e) (one : ∀ j, (c.1 1 j).2 = (c.1 1 j).1 + 1)
    (mono : Monotone (c.1 1)) (abs_le : ∀ j, |(c.1 1 j).1| ≤ G.R)
    (isCut : ∀ j, IsCut (G.g j) (c.1 1 j).1 c.2) : G.IsSurface c where
  contDiff := contDiff
  zero := zero
  two := two
  one := one
  mono := mono
  abs_le := abs_le
  sheet := ⟨G.slope, 0, le_rfl, by simpa using (abs_nonneg _).trans (abs_le 0), by simp [hs]⟩
  above j q hq := by linarith [one j, (isCut j).above (ha j hq)]
  below j q hq := (hb j hq).elim fun _ h => (isCut j).below h
  near j i q hq := (isCut j).near hq.1 hq.2

end PlanarShape

end HigherFusion

end

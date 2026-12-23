/-
Coordinates on the configurations of a thin ring with a given order of closest pairs.
-/
import Canon.Jacobi.KnotIntegral
import Canon.Lemmas.Jacobi.Convergence.Chart
import Canon.Lemmas.Jacobi.Ring.Curve
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Sectors of a thin ring

A sector lists the vertices, gives each after the first a partner among the earlier ones and cuts
the list at three places: the scales of the steps are large before the first, between the distance
`ε` of the ring and one before the second, comparable to `ε` before the third, and smaller after
it.  The coordinates are the ratios of successive scales, `ε` being one of them, the directions of
the steps, and for the steps of scale `ε` the differences divided by `ε`.

## Main definitions

* `Jacobi.ThinRing.Sector`: the combinatorial data.
* `Jacobi.ThinRing.Sector.chart`, `Jacobi.ThinRing.Sector.eps`: the configuration and the distance
  of the ring with given coordinates.
* `Jacobi.ThinRing.Sector.coordinates`: the coordinates of a configuration.

## Main results

* `Jacobi.ThinRing.Sector.scale_coordinates`, `Jacobi.ThinRing.Sector.eps_coordinates`,
  `Jacobi.ThinRing.Sector.chart_coordinates`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config)

variable {t s n : ℕ}

/-- The coordinates of a configuration and of the distance of the ring. -/
abbrev Coord (t s : ℕ) : Type := Config t s × ℝ

/-- The data of a sector of configurations on a ring of `n` laps. -/
structure Sector (t s n : ℕ) where
  /-- The order of the vertices. -/
  order : Fin (t + s) ≃ Fin t ⊕ Fin s
  /-- The partner of each vertex. -/
  par : Fin (t + s) → Fin (t + s)
  /-- The largest coordinate of the difference of a trivalent vertex to its partner. -/
  face : Fin t → Fin 3
  /-- The sign of that coordinate, or of the rest of the difference of the parameters. -/
  positive : Fin t ⊕ Fin s → Bool
  /-- The laps between a leg and its partner, plus `n`. -/
  lap : Fin s → Fin (2 * n + 1)
  /-- The first place of a scale below one. -/
  cut : Fin (t + s + 1)
  /-- The first place of a scale comparable to the distance of the ring. -/
  pinFrom : Fin (t + s + 1)
  /-- The first place of a smaller scale. -/
  pinTo : Fin (t + s + 1)

instance : Finite (Sector t s n) :=
  Finite.of_injective
    (fun S => (S.order, S.par, S.face, S.positive, S.lap, S.cut, S.pinFrom, S.pinTo))
    fun S S' h => by
      cases S
      cases S'
      simp_all

namespace Sector

variable (S : Sector t s n)

/-- The number of laps between a leg and its partner. -/
def winding (l : Fin s) : ℤ := (S.lap l : ℕ) - (n : ℤ)

theorem abs_winding_le (l : Fin s) : |S.winding l| ≤ n :=
  abs_le.2 ⟨by unfold winding; omega, by have := (S.lap l).isLt; unfold winding; omega⟩

/-- A place of scale comparable to the distance of the ring. -/
def Pinned (k : ℕ) : Prop := (S.pinFrom : ℕ) ≤ k ∧ k < (S.pinTo : ℕ)

instance (k : ℕ) : Decidable (S.Pinned k) := inferInstanceAs (Decidable (_ ∧ _))

/-- The order of the cuts, the first vertex a leg, partners earlier and legs for legs, no leg of
large scale, and the small legs on the lap of their partners. -/
structure Valid : Prop where
  one_le_cut : 1 ≤ (S.cut : ℕ)
  cut_le : (S.cut : ℕ) ≤ S.pinFrom
  pinFrom_le : (S.pinFrom : ℕ) ≤ S.pinTo
  root : ∀ k : Fin (t + s), (k : ℕ) = 0 → (S.order k).isRight = true
  par_lt : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → S.par k < k
  leg : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (S.order k).isRight = true →
    (S.order (S.par k)).isRight = true ∧ (S.cut : ℕ) ≤ k
  same_lap : ∀ k : Fin (t + s), (S.pinTo : ℕ) ≤ k → ∀ l, S.order k = Sum.inr l →
    (n : ℤ) ∣ S.winding l

/-- The sign `1` or `-1` of a vertex. -/
def sign (v : Fin t ⊕ Fin s) : ℝ := if S.positive v then 1 else -1

theorem sign_mul_sign (v : Fin t ⊕ Fin s) : S.sign v * S.sign v = 1 := by
  unfold sign
  split <;> norm_num

theorem abs_sign (v : Fin t ⊕ Fin s) : |S.sign v| = 1 := by
  unfold sign
  split <;> simp

/-! ### The chart -/

/-- The coordinate at a vertex. -/
def coord (p : Config t s) : Fin t ⊕ Fin s → ℝ :=
  Sum.elim (fun v => p.2 v (S.face v)) p.1

/-- The coordinate at a place. -/
def ratioAt (p : Config t s) (k : ℕ) : ℝ :=
  if h : k < t + s then S.coord p (S.order ⟨k, h⟩) else 1

/-- The factor from one scale to the next. -/
def factor (y : Coord t s) (k : ℕ) : ℝ :=
  (if k = (S.pinFrom : ℕ) then y.2 else 1) * if S.Pinned k then 1 else S.ratioAt y.1 k

/-- A scale below one. -/
def small (y : Coord t s) (k : ℕ) : ℝ := ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.factor y l

/-- The inverse of a scale above one. -/
def large (y : Coord t s) (k : ℕ) : ℝ := ∏ l ∈ Finset.Ico k (S.cut : ℕ), S.ratioAt y.1 l

/-- The product of the ratios from one to the distance of the ring, that one left out. -/
def midProduct (p : Config t s) : ℝ :=
  ∏ l ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), S.ratioAt p l

/-- The distance of the ring. -/
def eps (y : Coord t s) : ℝ := y.2 * S.midProduct y.1

/-- The scale at a place. -/
def scale (y : Coord t s) (k : ℕ) : ℝ :=
  if k < (S.cut : ℕ) then (S.large y k)⁻¹ else S.small y k

/-- The ratio of the scale at `k` to that at an earlier place `i`. -/
def ratio (y : Coord t s) (i k : ℕ) : ℝ :=
  if (S.cut : ℕ) ≤ i then ∏ l ∈ Finset.Ico (i + 1) (k + 1), S.factor y l
  else if k < (S.cut : ℕ) then ∏ l ∈ Finset.Ico i k, S.ratioAt y.1 l
  else S.large y i * S.small y k

/-- The ratio of the distance of the ring to the scale at a place `k` with `S.cut ≤ k < S.pinFrom`,
where the scale is below one and above that distance. -/
def ratioEps (y : Coord t s) (k : ℕ) : ℝ :=
  y.2 * ∏ l ∈ Finset.Ico (k + 1) (S.pinFrom : ℕ), S.ratioAt y.1 l

/-- The coordinates with positive ratios. -/
def positiveSet : Set (Coord t s) :=
  {y | 0 < y.2 ∧ ∀ l ∈ Finset.Ico 1 (t + s), ¬ S.Pinned l → 0 < S.ratioAt y.1 l}

variable {S}

theorem factor_pos {y : Coord t s} (hy : y ∈ S.positiveSet) {l : ℕ} (h1 : 1 ≤ l)
    (hl : l < t + s) : 0 < S.factor y l := by
  refine mul_pos ?_ ?_
  · split_ifs
    exacts [hy.1, one_pos]
  · split_ifs with h
    exacts [one_pos, hy.2 l (Finset.mem_Ico.2 ⟨h1, hl⟩) h]

theorem ratioAt_pos {y : Coord t s} (hy : y ∈ S.positiveSet) {l : ℕ} (h1 : 1 ≤ l)
    (hl : l < (S.pinFrom : ℕ)) : 0 < S.ratioAt y.1 l :=
  hy.2 l (Finset.mem_Ico.2 ⟨h1, by have := S.pinFrom.isLt; omega⟩) fun h => by
    have := h.1
    omega

theorem large_pos (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) {k : ℕ} (h1 : 1 ≤ k) :
    0 < S.large y k :=
  Finset.prod_pos fun l hl => by
    rw [Finset.mem_Ico] at hl
    exact ratioAt_pos hy (by omega) (by have := hS.cut_le; omega)

/-- The scales are positive. -/
theorem scale_pos (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < t + s) : 0 < S.scale y k := by
  have := hS.one_le_cut
  unfold scale
  split
  · exact inv_pos.2 (large_pos hS hy h1)
  · exact Finset.prod_pos fun l hl => by
      rw [Finset.mem_Ico] at hl
      exact factor_pos hy (by omega) (by omega)

/-- The scale at `k` is that at `i ≤ k` times the ratio. -/
theorem scale_eq_mul_ratio (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) {i k : ℕ}
    (h1 : 1 ≤ i) (hik : i ≤ k) : S.scale y k = S.scale y i * S.ratio y i k := by
  unfold scale ratio
  by_cases hi : (S.cut : ℕ) ≤ i
  · rw [if_neg (by omega), if_neg (by omega), if_pos hi]
    exact (Finset.prod_Ico_consecutive _ (by omega) (by omega)).symm
  · rw [if_pos (by omega : i < _), if_neg hi]
    by_cases hk : k < (S.cut : ℕ)
    · rw [if_pos hk, if_pos hk]
      have h : S.large y i = (∏ l ∈ Finset.Ico i k, S.ratioAt y.1 l) * S.large y k :=
        (Finset.prod_Ico_consecutive _ hik hk.le).symm
      have h' := (large_pos hS hy h1).ne'
      rw [h] at h' ⊢
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (left_ne_zero_of_mul h'), one_mul]
    · rw [if_neg hk, if_neg hk, inv_mul_cancel_left₀ (large_pos hS hy h1).ne']

theorem small_of_lt_pinFrom {k : ℕ} (hk : k < (S.pinFrom : ℕ)) (y : Coord t s) :
    S.small y k = ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.ratioAt y.1 l := by
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Finset.mem_Ico] at hl
  rw [factor, if_neg (by omega), if_neg (fun h => by have := h.1; omega), one_mul]

/-- Before the distance of the ring the scale times the ratio to it is that distance. -/
theorem small_mul_ratioEps {k : ℕ} (h1 : (S.cut : ℕ) ≤ k) (hk : k < (S.pinFrom : ℕ))
    (y : Coord t s) : S.small y k * S.ratioEps y k = S.eps y := by
  rw [small_of_lt_pinFrom hk, ratioEps, eps, midProduct, mul_left_comm,
    Finset.prod_Ico_consecutive _ (by omega) (by omega)]

/-- At the places pinned to the distance of the ring the scale is that distance. -/
theorem small_of_pinned (hS : S.Valid) {k : ℕ} (hk : S.Pinned k) (y : Coord t s) :
    S.small y k = S.eps y := by
  have := hS.cut_le
  have hk1 := hk.1
  rw [small, ← Finset.prod_Ico_consecutive (m := (S.cut : ℕ)) (n := (S.pinFrom : ℕ))
    (k := k + 1) _ (by omega) (by omega), Finset.prod_eq_prod_Ico_succ_bot (by omega : _ < k + 1),
    Finset.prod_eq_one (s := Finset.Ico ((S.pinFrom : ℕ) + 1) (k + 1)) fun l hl => ?_,
    factor, if_pos rfl, if_pos (show S.Pinned S.pinFrom from ⟨le_rfl, hk1.trans_lt hk.2⟩),
    mul_one, mul_one, mul_comm, eps, midProduct]
  · congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [factor, if_neg (by omega), if_neg (fun h => by have := h.1; omega), one_mul]
  · rw [Finset.mem_Ico] at hl
    rw [factor, if_neg (by omega), if_pos (show S.Pinned l from ⟨by omega, by
      have := hk.2; omega⟩), one_mul]

variable (S)

/-- The rest of the difference of the parameters of a leg and its partner. -/
def chartOffset (y : Coord t s) (k : Fin (t + s)) : ℝ :=
  if S.Pinned k then S.eps y * S.coord y.1 (S.order k) else S.sign (S.order k) * S.small y k

/-- The parameter of a leg in the chart. -/
def chartAngle (y : Coord t s) (k : Fin (t + s)) : ℝ :=
  if _h : S.par k < k then
    chartAngle y (S.par k) +
      Sum.elim (fun _ => 0) (fun l => (S.winding l : ℝ) * (2 * Real.pi / n)) (S.order k) +
      S.chartOffset y k
  else S.coord y.1 (S.order k)
termination_by k.val
decreasing_by assumption

/-- The direction of the difference of a trivalent vertex to its partner, of largest coordinate
`± 1`, and at the distance of the ring the difference divided by that distance. -/
def direction (y : Coord t s) (k : Fin (t + s)) (v : Fin t) : Space :=
  if S.Pinned k then y.1.2 v
  else y.1.2 v + (S.sign (Sum.inl v) - y.1.2 v (S.face v)) •
    EuclideanSpace.single (S.face v) (1 : ℝ)

variable (R : RingData)

/-- The point of a vertex in the chart. -/
def chartPoint (y : Coord t s) (k : Fin (t + s)) : Space :=
  if _h : S.par k < k then
    Sum.elim (fun v => chartPoint y (S.par k) + S.scale y k • S.direction y k v)
      (fun _ => ringCurve R (S.eps y) (S.chartAngle y k)) (S.order k)
  else Sum.elim y.1.2 (fun _ => ringCurve R (S.eps y) (S.chartAngle y k)) (S.order k)
termination_by k.val
decreasing_by assumption

/-- The configuration with given coordinates. -/
def chart (y : Coord t s) : Config t s :=
  (fun l => S.chartAngle y (S.order.symm (Sum.inr l)),
    fun v => S.chartPoint R y (S.order.symm (Sum.inl v)))

theorem chartPoint_inr {y : Coord t s} {k : Fin (t + s)} {l : Fin s}
    (h : S.order k = Sum.inr l) :
    S.chartPoint R y k = ringCurve R (S.eps y) (S.chartAngle y k) := by
  rw [chartPoint]
  split <;> simp [h]

/-- The chart places the vertices at the points of the chart. -/
theorem knotPosition_chart (y : Coord t s) (k : Fin (t + s)) :
    Diagram.knotPosition (ringCurve R (S.eps y)) (S.chart R y) (S.order k) =
      S.chartPoint R y k := by
  cases h : S.order k with
  | inl v =>
    change S.chartPoint R y (S.order.symm (Sum.inl v)) = _
    rw [← h, Equiv.symm_apply_apply]
  | inr l =>
    change ringCurve R (S.eps y) (S.chartAngle y (S.order.symm (Sum.inr l))) = _
    rw [← h, Equiv.symm_apply_apply, S.chartPoint_inr R h]

/-! ### The coordinates of a configuration -/

variable (ε : ℝ)

/-- The point of the vertex at a place. -/
def point (c : Config t s) (k : Fin (t + s)) : Space :=
  Diagram.knotPosition (ringCurve R ε) c (S.order k)

/-- The parameter of the leg at a place. -/
def angle (c : Config t s) (k : Fin (t + s)) : ℝ :=
  Sum.elim (fun _ => 0) c.1 (S.order k)

/-- The signed largest coordinate of the difference to the partner, or the signed rest of the
difference of the parameters. -/
def width (c : Config t s) (k : Fin (t + s)) : ℝ :=
  Sum.elim (fun v => S.sign (Sum.inl v) * (S.point R ε c k - S.point R ε c (S.par k)) (S.face v))
    (fun l => S.sign (Sum.inr l) *
      (c.1 l - S.angle c (S.par k) - (S.winding l : ℝ) * (2 * Real.pi / n)))
    (S.order k)

/-- The scale of a step: its width, and at least `ε` for legs on two laps. -/
def size (c : Config t s) (k : Fin (t + s)) : ℝ :=
  Sum.elim (fun _ => S.width R ε c k)
    (fun l => if (n : ℤ) ∣ S.winding l then S.width R ε c k else max (S.width R ε c k) ε)
    (S.order k)

/-- The scale at a natural number. -/
def sizeAt (c : Config t s) (k : ℕ) : ℝ :=
  if h : k < t + s then S.size R ε c ⟨k, h⟩ else 1

/-- The scale before a place below one. -/
def previous (c : Config t s) (k : ℕ) : ℝ :=
  if k = (S.pinTo : ℕ) then ε else if k = (S.cut : ℕ) then 1 else S.sizeAt R ε c (k - 1)

/-- The ratio of successive scales of a configuration. -/
def sizeRatio (c : Config t s) (k : ℕ) : ℝ :=
  if (S.cut : ℕ) ≤ k then S.sizeAt R ε c k / S.previous R ε c k
  else if k + 1 = (S.cut : ℕ) then (S.sizeAt R ε c k)⁻¹
  else S.sizeAt R ε c (k + 1) / S.sizeAt R ε c k

/-- The coordinates of a configuration. -/
def coordinates (c : Config t s) : Coord t s :=
  ((fun l =>
      let k := S.order.symm (Sum.inr l)
      if (k : ℕ) = 0 then c.1 l
      else if S.Pinned k then ε⁻¹ * (S.sign (Sum.inr l) * S.width R ε c k)
      else S.sizeRatio R ε c k,
    fun v =>
      let k := S.order.symm (Sum.inl v)
      if S.Pinned k then ε⁻¹ • (S.point R ε c k - S.point R ε c (S.par k))
      else (S.width R ε c k)⁻¹ • (S.point R ε c k - S.point R ε c (S.par k)) +
        (S.sizeRatio R ε c k -
          (S.width R ε c k)⁻¹ * (S.point R ε c k - S.point R ε c (S.par k)) (S.face v)) •
          EuclideanSpace.single (S.face v) (1 : ℝ)),
  ε / if (S.pinFrom : ℕ) = (S.cut : ℕ) then 1 else S.sizeAt R ε c ((S.pinFrom : ℕ) - 1))

variable {S R ε}

theorem ratioAt_coordinates (c : Config t s) {k : ℕ} (h1 : 1 ≤ k) (hk : k < t + s)
    (hp : ¬ S.Pinned k) : S.ratioAt (S.coordinates R ε c).1 k = S.sizeRatio R ε c k := by
  rw [ratioAt, dif_pos hk]
  cases h : S.order ⟨k, hk⟩ with
  | inl v =>
    have e : S.order.symm (Sum.inl v) = ⟨k, hk⟩ := by rw [← h, Equiv.symm_apply_apply]
    simp [coord, coordinates, e, hp]
  | inr l =>
    have e : S.order.symm (Sum.inr l) = ⟨k, hk⟩ := by rw [← h, Equiv.symm_apply_apply]
    simp only [coord, Sum.elim_inr, coordinates, e]
    rw [if_neg (by omega), if_neg hp]

/-- The coordinates have the distance of the ring. -/
theorem eps_coordinates (hS : S.Valid) (c : Config t s)
    (hw : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.size R ε c k) :
    S.eps (S.coordinates R ε c) = ε := by
  have h1 := hS.one_le_cut
  have h2 := hS.cut_le
  have h3 := hS.pinFrom_le
  have h4 := S.pinTo.is_le
  have hne : ∀ j, 1 ≤ j → j < t + s → S.sizeAt R ε c j ≠ 0 := fun j hj hj' => by
    rw [sizeAt, dif_pos hj']
    exact (hw ⟨j, hj'⟩ (by simp; omega)).ne'
  have key : ∀ k, (S.cut : ℕ) ≤ k → k ≤ (S.pinFrom : ℕ) →
      ∏ l ∈ Finset.Ico (S.cut : ℕ) k, S.ratioAt (S.coordinates R ε c).1 l =
        if k = (S.cut : ℕ) then 1 else S.sizeAt R ε c (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro hk'
      rw [Finset.prod_Ico_succ_top hk, ih (by omega), if_neg (by omega : k + 1 ≠ _),
        S.ratioAt_coordinates c (by omega) (by omega) (fun h => by have := h.1; omega),
        sizeRatio, if_pos hk, previous,
        if_neg (show k ≠ (S.pinTo : ℕ) by omega), Nat.add_sub_cancel]
      split_ifs with e
      · rw [div_one, one_mul]
      · exact mul_div_cancel₀ _ (hne (k - 1) (by omega) (by omega))
  rw [eps, midProduct, key _ h2 le_rfl]
  change ε / (if (S.pinFrom : ℕ) = (S.cut : ℕ) then (1 : ℝ) else _) * _ = ε
  split_ifs with e
  · simp
  · exact div_mul_cancel₀ _ (hne _ (by omega) (by omega))

/-- The coordinates have the scales of the configuration, and `ε` at the pinned places. -/
theorem scale_coordinates (hS : S.Valid) (c : Config t s) (hε : ε ≠ 0)
    (hw : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.size R ε c k) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k < t + s) :
    S.scale (S.coordinates R ε c) k = if S.Pinned k then ε else S.sizeAt R ε c k := by
  have := hS.one_le_cut
  have := hS.cut_le
  have := hS.pinFrom_le
  have hne : ∀ j, 1 ≤ j → j < t + s → S.sizeAt R ε c j ≠ 0 := fun j hj hj' => by
    rw [sizeAt, dif_pos hj']
    exact (hw ⟨j, hj'⟩ (by simp; omega)).ne'
  set y := S.coordinates R ε c with hy
  have heps : S.eps y = ε := eps_coordinates hS c hw
  have hfac : ∀ j, 1 ≤ j → j < t + s → j ≠ (S.pinFrom : ℕ) → ¬ S.Pinned j →
      S.factor y j = S.sizeRatio R ε c j := fun j hj hj' hne hp => by
    rw [factor, if_neg hne, if_neg hp, one_mul, S.ratioAt_coordinates c hj hj' hp]
  have hsmall : ∀ j, (S.cut : ℕ) ≤ j → j < t + s →
      S.small y j = if S.Pinned j then ε else S.sizeAt R ε c j := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj'
      by_cases hp : S.Pinned j
      · rw [if_pos hp, small_of_pinned hS hp, heps]
      rw [if_neg hp]
      rcases lt_trichotomy j (S.pinTo : ℕ) with hlt | rfl | hgt
      · have hjf : j < (S.pinFrom : ℕ) := not_le.1 fun h => hp ⟨h, hlt⟩
        rw [small, Finset.prod_Ico_succ_top hj,
          hfac j (by omega) hj' (by omega) hp, sizeRatio, if_pos hj, previous,
          if_neg (show j ≠ (S.pinTo : ℕ) by omega)]
        rcases eq_or_lt_of_le hj with e | e
        · rw [if_pos e.symm, ← e, Finset.Ico_self, Finset.prod_empty, one_mul, div_one]
        · rw [if_neg (by omega), show j = j - 1 + 1 by omega, ← small, ih (j - 1) (by omega)
            (by omega) (by omega), if_neg (fun h => by have := h.1; omega), Nat.add_sub_cancel,
            mul_div_cancel₀ _ (hne (j - 1) (by omega) (by omega))]
      · rw [small, Finset.prod_Ico_succ_top hj]
        have hr : S.ratioAt y.1 (S.pinTo : ℕ) = S.sizeAt R ε c (S.pinTo : ℕ) / ε := by
          rw [S.ratioAt_coordinates c (by omega) hj' hp, sizeRatio, if_pos hj, previous,
            if_pos rfl]
        rcases eq_or_lt_of_le hS.pinFrom_le with e | e
        · have hpre : ∏ l ∈ Finset.Ico (S.cut : ℕ) (S.pinTo : ℕ), S.factor y l =
              S.midProduct y.1 := by
            rw [midProduct, e]
            refine Finset.prod_congr rfl fun l hl => ?_
            rw [Finset.mem_Ico] at hl
            rw [factor, if_neg (by omega), if_neg (fun h => by have := h.1; omega), one_mul]
          rw [hpre, factor, if_pos e.symm, if_neg hp, hr, ← mul_assoc, mul_comm (S.midProduct _),
            show y.2 * S.midProduct y.1 = S.eps y from rfl, heps, mul_div_cancel₀ _ hε]
        · rw [show (S.pinTo : ℕ) = (S.pinTo : ℕ) - 1 + 1 by omega, ← small,
            show (S.pinTo : ℕ) - 1 + 1 = (S.pinTo : ℕ) by omega,
            small_of_pinned hS ⟨by omega, by omega⟩, heps, factor, if_neg (by omega), if_neg hp,
            one_mul, hr, mul_div_cancel₀ _ hε]
      · rw [small, Finset.prod_Ico_succ_top hj, hfac j (by omega) hj' (by omega) hp, sizeRatio,
          if_pos hj, previous, if_neg (show j ≠ (S.pinTo : ℕ) by omega),
          if_neg (show j ≠ (S.cut : ℕ) by omega),
          show j = j - 1 + 1 by omega, ← small, ih (j - 1) (by omega) (by omega) (by omega),
          if_neg (fun h => by have := h.2; omega), Nat.add_sub_cancel,
          mul_div_cancel₀ _ (hne (j - 1) (by omega) (by omega))]
  have hlarge : ∀ d j, 1 ≤ j → j + d + 1 = (S.cut : ℕ) →
      S.large y j = (S.sizeAt R ε c j)⁻¹ := by
    intro d
    induction d with
    | zero =>
      intro j hj e
      rw [large, show (S.cut : ℕ) = j + 1 by omega, Nat.Ico_succ_singleton, Finset.prod_singleton,
        S.ratioAt_coordinates c hj (by have := S.cut.is_le; omega)
          (fun h => by have := h.1; omega), sizeRatio, if_neg (by omega), if_pos (by omega)]
    | succ d ih =>
      intro j hj e
      have := S.cut.is_le
      rw [large, Finset.prod_eq_prod_Ico_succ_bot (by omega : j < (S.cut : ℕ)), ← large,
        ih (j + 1) (by omega) (by omega), S.ratioAt_coordinates c hj (by omega)
          (fun h => by have := h.1; omega), sizeRatio, if_neg (by omega), if_neg (by omega),
        div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (hne (j + 1) (by omega) (by omega)),
        one_mul]
  unfold scale
  split
  · rw [hlarge ((S.cut : ℕ) - k - 1) k h1 (by omega), inv_inv,
      if_neg (fun h => by have := h.1; omega)]
  · exact hsmall k (by omega) hk

/-- The chart sends the coordinates of a configuration to the configuration. -/
theorem chart_coordinates (hS : S.Valid) (c : Config t s) (hε : ε ≠ 0)
    (hw : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S.size R ε c k)
    (hsize : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ¬ S.Pinned k →
      S.size R ε c k = S.width R ε c k) :
    S.chart R (S.coordinates R ε c) = c := by
  set y := S.coordinates R ε c with hy
  have heps : S.eps y = ε := eps_coordinates hS c hw
  have hscale : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → ¬ S.Pinned k →
      S.scale y k = S.width R ε c k := fun k hk hp => by
    rw [scale_coordinates hS c hε hw (Nat.one_le_iff_ne_zero.2 hk) k.isLt, if_neg hp, sizeAt,
      dif_pos k.isLt, hsize k hk hp]
  have hangle : ∀ (m : ℕ) (k : Fin (t + s)), (k : ℕ) = m → (S.order k).isRight = true →
      S.chartAngle y k = S.angle c k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk hr
      obtain ⟨l, hl⟩ := Sum.isRight_iff.1 hr
      have e : S.order.symm (Sum.inr l) = k := by rw [← hl, Equiv.symm_apply_apply]
      rw [chartAngle]
      split
      · next hlt =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simp [Fin.lt_def, h] at hlt
        obtain ⟨hpr, hcut⟩ := hS.leg k hk0 hr
        rw [ih _ (hk ▸ hlt) _ rfl hpr]
        have hoff : S.chartOffset y k = S.sign (Sum.inr l) * S.width R ε c k := by
          rw [chartOffset, hl]
          split_ifs with hp
          · rw [heps]
            simp only [coord, Sum.elim_inr, hy, coordinates, e]
            rw [if_neg hk0, if_pos hp, mul_inv_cancel_left₀ hε]
          · have h := hscale k hk0 hp
            rw [scale, if_neg (by omega)] at h
            rw [h]
        rw [hoff, width, hl]
        simp only [Sum.elim_inr, ← mul_assoc, S.sign_mul_sign, one_mul]
        simp only [angle, hl, Sum.elim_inr]
        ring
      · next hlt =>
        have hk0 : (k : ℕ) = 0 := by_contra fun h => hlt (hS.par_lt k h)
        simp [coord, hy, coordinates, angle, hl, e, hk0]
  have hpoint : ∀ (m : ℕ) (k : Fin (t + s)), (k : ℕ) = m →
      S.chartPoint R y k = S.point R ε c k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      cases hv : S.order k with
      | inr l =>
        rw [S.chartPoint_inr R hv, hangle m k hk (by simp [hv]), heps, point, angle, hv]
        rfl
      | inl v =>
        have hk0 : (k : ℕ) ≠ 0 := fun h => by simpa [hv] using hS.root k h
        have hlt := hS.par_lt k hk0
        have e : S.order.symm (Sum.inl v) = k := by rw [← hv, Equiv.symm_apply_apply]
        rw [chartPoint, dif_pos hlt, hv, Sum.elim_inl, ih _ (hk ▸ hlt) _ rfl]
        by_cases hp : S.Pinned k
        · rw [scale_coordinates hS c hε hw (Nat.one_le_iff_ne_zero.2 hk0) k.isLt, if_pos hp,
            direction, if_pos hp]
          simp only [hy, coordinates, e]
          rw [if_pos hp, smul_inv_smul₀ hε, add_sub_cancel]
        · have hW : S.width R ε c k ≠ 0 := by
            rw [← hsize k hk0 hp]
            exact (hw k hk0).ne'
          have hface : (S.width R ε c k)⁻¹ *
              (S.point R ε c k - S.point R ε c (S.par k)) (S.face v) = S.sign (Sum.inl v) := by
            have h : S.width R ε c k = S.sign (Sum.inl v) *
                (S.point R ε c k - S.point R ε c (S.par k)) (S.face v) := by
              rw [width, hv, Sum.elim_inl]
            rw [inv_mul_eq_iff_eq_mul₀ hW]
            linear_combination (S.point R ε c k - S.point R ε c (S.par k)) (S.face v) *
              (S.sign_mul_sign (Sum.inl v)).symm - S.sign (Sum.inl v) * h
          have hdir : S.direction y k v =
              (S.width R ε c k)⁻¹ • (S.point R ε c k - S.point R ε c (S.par k)) := by
            simp only [direction, if_neg hp, hy, coordinates, e]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true,
              mul_one, hface]
            rw [add_assoc, ← add_smul]
            simp
          rw [hscale k hk0 hp, hdir, smul_inv_smul₀ hW, add_sub_cancel]
  refine Prod.ext (funext fun l => ?_) (funext fun v => ?_)
  · change S.chartAngle _ (S.order.symm (Sum.inr l)) = _
    rw [hangle _ _ rfl (by simp), angle, Equiv.apply_symm_apply]
    rfl
  · change S.chartPoint R _ (S.order.symm (Sum.inl v)) = _
    rw [hpoint _ _ rfl, point, Equiv.apply_symm_apply]
    rfl

end Sector

end Jacobi.ThinRing

end

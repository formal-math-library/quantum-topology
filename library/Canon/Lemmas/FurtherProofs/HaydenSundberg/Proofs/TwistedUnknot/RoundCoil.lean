/-
A coil in the class of the round polygon.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CoordinateBox
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.SplitPosition
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedUnknot.Coil
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedUnknot.RoundRun

/-!
# The round coil

A coil about the first ring runs along the round polygon, in boxes off the ring.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.roundCoil`: the coil.
* `FurtherProofs.HaydenSundberg.isRoundedWithin_roundCoil`: it is in the class of the polygon.
-/

noncomputable section

open Real Set Knot Knot.PolygonChain PolyLink Braid.ClosedBraid
open FarFloer.HaydenSundberg
open scoped Manifold ContDiff InnerProductSpace

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The coil -/

/-- The azimuth of the round coil. -/
def roundAzimuth (t : ℝ) : ℝ := t - 5 * π / 8

theorem contDiff_roundAzimuth : ContDiff ℝ ∞ roundAzimuth :=
  contDiff_id.sub contDiff_const

theorem roundAzimuth_add_pi (t : ℝ) : roundAzimuth (t + π) = roundAzimuth t + (1 : ℤ) * π := by
  rw [roundAzimuth, roundAzimuth]
  push_cast
  ring

/-- A coil with one turn about the axis of the first ring. -/
def roundCoil : Link 𝓘(ℝ, E3) E3 1 :=
  coilKnot (left_mem_Icc.2 zero_le_one) odd_one contDiff_roundAzimuth roundAzimuth_add_pi

theorem roundCoil_apply (i : Fin 1) (t : ℝ) :
    roundCoil i t = cyl (36 + 16 * sin (2 * t), 3 + 7 * cos (2 * t)) (roundAzimuth t) := by
  rw [roundCoil, coilKnot_apply, coil]
  simp [coilRadius, coilHeight, mul_comm]

/-! ### The cells -/

/-- The lower corners of the cells. -/
def lowCorners : List Point :=
  [(1, 0, -20), (0, 1, 4), (-60, 33, -20), (-60, 0, -20), (-25, -18, -20), (-60, -60, 4),
    (0, -60, -20), (1, -60, -20)]

/-- The upper corners of the cells. -/
def highCorners : List Point :=
  [(25, 18, 20), (60, 60, 20), (0, 60, 20), (-1, 60, 2), (-1, 0, 20), (0, -1, 20), (60, -33, 20),
    (60, 0, 2)]

/-- The entry of number `k` of a list of eight points repeated without end. -/
def octantPoint (l : List Point) (k : ℤ) : Point := l.getD (k % 8).toNat (0, 0, 0)

theorem octantPoint_add (l : List Point) (k q : ℤ) :
    octantPoint l (k + q * 8) = octantPoint l k := by
  rw [octantPoint, Int.add_mul_emod_self_right, octantPoint]

theorem exists_octant (k : ℤ) : ∃ (q : ℤ) (n : ℕ), n < 8 ∧ k = n + q * 8 :=
  ⟨k / 8, (k % 8).toNat, by omega, by omega⟩

theorem cyclicPoint_roundPolygon (k : ℤ) :
    cyclicPoint 1 roundPolygon k = point 1 (octantPoint roundPolygon k) := rfl

/-- The points of a box. -/
theorem mem_latticeBox_iff {a b : Point} {x y z : ℝ} : !₂[x, y, z] ∈ latticeBox a b ↔
    (a.1 ≤ x ∧ x ≤ b.1) ∧ (a.2.1 ≤ y ∧ y ≤ b.2.1) ∧ a.2.2 ≤ z ∧ z ≤ b.2.2 := by
  simp [latticeBox, Fin.forall_fin_succ, pointCoord]

/-- The boxes about the edges of the round polygon. -/
def roundCell (k : ℤ) : Set E3 := latticeBox (octantPoint lowCorners k) (octantPoint highCorners k)

theorem roundCell_add (k q : ℤ) : roundCell (k + q * 8) = roundCell k := by
  rw [roundCell, octantPoint_add, octantPoint_add, roundCell]

/-- The boxes are compact and convex and contain the ends of the edges. -/
theorem roundCell_spec (k : ℤ) : IsCompact (roundCell k) ∧ Convex ℝ (roundCell k) ∧
    cyclicPoint 1 roundPolygon k ∈ roundCell k ∧
      cyclicPoint 1 roundPolygon (k + 1) ∈ roundCell k := by
  have h : ∀ n : ℕ, n < 8 → ∀ i, (pointCoord (octantPoint lowCorners n) i ≤
        pointCoord (octantPoint roundPolygon n) i ∧
      pointCoord (octantPoint roundPolygon n) i ≤ pointCoord (octantPoint highCorners n) i) ∧
      pointCoord (octantPoint lowCorners n) i ≤ pointCoord (octantPoint roundPolygon (n + 1)) i ∧
      pointCoord (octantPoint roundPolygon (n + 1)) i ≤
        pointCoord (octantPoint highCorners n) i := by decide
  obtain ⟨q, n, hn, rfl⟩ := exists_octant k
  rw [roundCell_add, add_right_comm]
  refine ⟨(isCompact_convex_coordinateBox _ _).1, (isCompact_convex_coordinateBox _ _).2,
    fun i => ?_, fun i => ?_⟩ <;>
  rw [cyclicPoint_roundPolygon, point_apply, octantPoint_add]
  exacts [(h n hn i).1.imp Int.cast_le.2 Int.cast_le.2,
    (h n hn i).2.imp Int.cast_le.2 Int.cast_le.2]

/-- The boxes about edges without a common end are disjoint. -/
theorem disjoint_roundCell {k l : ℤ} (h : EdgesApart 8 k l) :
    Disjoint (roundCell k) (roundCell l) := by
  have hd : ∀ m : ℕ, m < 8 → ∀ n : ℕ, n < 8 →
      (n = m ∨ n = (m + 1) % 8 ∨ m = (n + 1) % 8) ∨ ∃ i : Fin 3,
        pointCoord (octantPoint highCorners m) i < pointCoord (octantPoint lowCorners n) i ∨
          pointCoord (octantPoint highCorners n) i < pointCoord (octantPoint lowCorners m) i := by
    decide
  obtain ⟨q, m, hm, rfl⟩ := exists_octant k
  obtain ⟨r, n, hn, rfl⟩ := exists_octant l
  have h0 := h (r - q)
  have h1 := h (r - q + 1)
  have h2 := h (r - q - 1)
  rw [le_abs] at h0 h1 h2
  push_cast at h0 h1 h2
  rw [roundCell_add, roundCell_add]
  obtain ⟨i, hi | hi⟩ := (hd m hm n hn).resolve_left (by omega)
  exacts [disjoint_latticeBox i hi, (disjoint_latticeBox i hi).symm]

/-- The boxes are off the first ring. -/
theorem roundCell_subset (k : ℤ) : roundCell k ⊆ (ringSite 0 '' twistCircle)ᶜ := by
  obtain ⟨q, n, hn, rfl⟩ := exists_octant k
  rw [roundCell_add]
  rintro _ hx ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
  have h := Complex.sq_norm w
  rw [Complex.normSq_apply, show ‖w‖ = 1 from hw] at h
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [show s = 0 from hs] at h0 h1 h2
  interval_cases n <;> simp [ringSite, flatSite, ringCentre, ringRadius, pointCoord, octantPoint,
    lowCorners, highCorners] at h0 h1 h2 <;> nlinarith

/-! ### The run along the polygon -/

/-- The vertices of the round polygon have equally spaced azimuths. -/
theorem exists_roundPolygon_eq (k : ℤ) : ∃ ρ z, 0 < ρ ∧
    cyclicPoint 1 roundPolygon k = cyl (ρ, z) (k * (π / 4)) := by
  obtain ⟨q, n, hn, rfl⟩ := exists_octant k
  have e : ((n + q * 8 : ℤ) : ℝ) * (π / 4) = n * (π / 4) + q * (2 * π) := by push_cast; ring
  simp only [cyclicPoint_roundPolygon, octantPoint_add, e, cyl_add_int_mul_two_pi]
  have h2 : (16 : ℝ) * √2 * (√2 / 2) = 16 ∧ (40 : ℝ) * √2 * (√2 / 2) = 40 := by
    constructor <;> ring_nf <;> norm_num
  have key : ∀ (p : Point) (ρ θ θ' : ℝ), 0 < ρ → θ = θ' → ρ * cos θ' = p.1 → ρ * sin θ' = p.2.1 →
    ∃ ρ z, 0 < ρ ∧ point 1 p = cyl (ρ, z) θ := fun p ρ θ θ' h h' h1 h2 =>
      ⟨ρ, p.2.2, h, by simp [point, cyl, h', h1, h2]⟩
  interval_cases n
  · exact key (20, 0, 0) 20 _ 0 (by norm_num) (by simp) (by simp) (by simp)
  · exact key (16, 16, 8) (16 * √2) _ (π / 4) (by positivity) (by simp) (by simp [h2])
      (by simp [h2])
  · exact key (0, 40, 8) 40 _ (π / 2) (by norm_num) (by push_cast; ring) (by simp) (by simp)
  · exact key (-40, 40, 0) (40 * √2) _ (π / 4 + π / 2) (by positivity) (by push_cast; ring)
      (by simp [cos_add_pi_div_two, h2]) (by simp [sin_add_pi_div_two, h2])
  · exact key (-20, 0, 0) 20 _ π (by norm_num) (by push_cast; ring) (by simp) (by simp)
  · exact key (-16, -16, 8) (16 * √2) _ (π / 4 + π) (by positivity) (by push_cast; ring)
      (by simp [h2]) (by simp [h2])
  · exact key (0, -40, 8) 40 _ (π / 2 + π) (by norm_num) (by push_cast; ring) (by simp) (by simp)
  · exact key (40, -40, 0) (40 * √2) _ (π / 4 + π / 2 + π) (by positivity) (by push_cast; ring)
      (by simp [cos_add_pi_div_two, h2]) (by simp [sin_add_pi_div_two, h2])

/-- The times at which the coil passes from one cell to the next. -/
def roundTime (k : ℤ) : ℝ := k * (π / 4) + 5 * π / 8

/-- A point and a horizontal direction in cylindrical coordinates. -/
theorem inner_cyl (ρ z θ φ : ℝ) : ⟪cyl (ρ, z) θ, cyl (1, 0) φ⟫_ℝ = ρ * cos (θ - φ) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, cyl, cos_sub]
  ring

/-- **The coil advances as the edges do.** -/
theorem exists_roundCoil_advances (k : ℤ) : ∃ w : E3,
    0 < ⟪cyclicPoint 1 roundPolygon (k + 1) - cyclicPoint 1 roundPolygon k, w⟫_ℝ ∧
      0 < ⟪cyclicPoint 1 roundPolygon (k + 2) - cyclicPoint 1 roundPolygon (k + 1), w⟫_ℝ ∧
      ∀ t ∈ Icc (roundTime k) (roundTime (k + 2)), 0 < ⟪deriv (roundCoil 0) t, w⟫_ℝ := by
  obtain ⟨ρ₀, z₀, h0, e0⟩ := exists_roundPolygon_eq k
  obtain ⟨ρ₁, z₁, -, e1⟩ := exists_roundPolygon_eq (k + 1)
  obtain ⟨ρ₂, z₂, h2, e2⟩ := exists_roundPolygon_eq (k + 2)
  have hs : 0 < √2 / 2 := by positivity
  have a0 : cos (k * (π / 4) - ((k + 1) * (π / 4) + π / 2)) = -(√2 / 2) := by
    rw [show k * (π / 4) - ((k + 1) * (π / 4) + π / 2) = -(π / 4 + π / 2) by ring, cos_neg,
      cos_add_pi_div_two, sin_pi_div_four]
  have a1 : cos ((k + 1) * (π / 4) - ((k + 1) * (π / 4) + π / 2)) = 0 := by
    rw [sub_add_cancel_left, cos_neg, cos_pi_div_two]
  have a2 : cos ((k + 2) * (π / 4) - ((k + 1) * (π / 4) + π / 2)) = √2 / 2 := by
    rw [show (k + 2) * (π / 4) - ((k + 1) * (π / 4) + π / 2) = -(π / 4) by ring, cos_neg,
      cos_pi_div_four]
  refine ⟨cyl (1, 0) ((k + 1) * (π / 4) + π / 2), ?_, ?_, fun t ht => ?_⟩
  · rw [e0, e1, inner_sub_left, inner_cyl, inner_cyl, a0]
    push_cast
    rw [a1, mul_zero, zero_sub, mul_neg, neg_neg]
    exact mul_pos h0 hs
  · rw [e1, e2, inner_sub_left, inner_cyl, inner_cyl]
    push_cast
    rw [a1, a2, mul_zero, sub_zero]
    exact mul_pos h2 hs
  · set φ := (k + 1) * (π / 4) + π / 2 with hφ
    have hd := (((roundCoil.contDiff 0).differentiable (by simp) t).hasDerivAt.inner ℝ
      (hasDerivAt_const t (cyl (1, 0) φ))).deriv
    rw [inner_zero_right, zero_add] at hd
    rw [← hd]
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hf : (fun t => ⟪roundCoil 0 t, cyl (1, 0) φ⟫_ℝ) =
        fun t => (36 + 16 * sin (2 * t)) * cos (roundAzimuth t - φ) := by
      funext t
      rw [roundCoil_apply, inner_cyl]
    have h3 : HasDerivAt roundAzimuth 1 t := (hasDerivAt_id t).sub_const _
    obtain ⟨δ, hδ⟩ : ∃ δ, roundAzimuth t = δ + (k + 1) * (π / 4) :=
      ⟨_, (sub_add_cancel _ ((k + 1) * (π / 4))).symm⟩
    have hδ' : δ + π / 4 ∈ Icc 0 (π / 2) := by
      simp only [roundTime, roundAzimuth, mem_Icc] at ht hδ ⊢
      push_cast at ht
      constructor <;> linarith
    have h4 := sin_nonneg_of_nonneg_of_le_pi hδ'.1 (by linarith [hδ'.2, pi_pos])
    have h5 := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hδ'.1, pi_pos]) hδ'.2
    rw [sin_add, cos_pi_div_four, sin_pi_div_four, ← add_mul] at h4
    rw [cos_add, cos_pi_div_four, sin_pi_div_four, ← sub_mul] at h5
    have h6 := nonneg_of_mul_nonneg_left h4 hs
    have h7 := nonneg_of_mul_nonneg_left h5 hs
    rw [hf, (((h2.sin.const_mul 16).const_add 36).fun_mul (h3.sub_const φ).cos).deriv, hδ, hφ,
      show δ + (k + 1) * (π / 4) - ((k + 1) * (π / 4) + π / 2) = δ - π / 2 by ring,
      cos_sub_pi_div_two, sin_sub_pi_div_two]
    have h8 := sin_sq_add_cos_sq (2 * t)
    have h9 := sin_sq_add_cos_sq δ
    have h10 : 32 * cos (2 * t) < 36 + 16 * sin (2 * t) := by
      nlinarith [sq_nonneg (32 * sin (2 * t) + 16 * cos (2 * t))]
    have h11 : -(32 * cos (2 * t)) < 36 + 16 * sin (2 * t) := by
      nlinarith [sq_nonneg (32 * sin (2 * t) - 16 * cos (2 * t))]
    have h12 : 0 < cos δ := lt_of_le_of_ne (by linarith) fun h => by
      rw [← h] at h6 h7 h9
      rw [show sin δ = 0 by linarith] at h9
      norm_num at h9
    rw [show 16 * (cos (2 * t) * 2) * sin δ + (36 + 16 * sin (2 * t)) * (- -cos δ * 1) =
      ((36 + 16 * sin (2 * t) - 32 * cos (2 * t)) * (cos δ - sin δ) +
        (36 + 16 * sin (2 * t) - -(32 * cos (2 * t))) * (sin δ + cos δ)) / 2 by ring]
    refine half_pos ?_
    rcases h7.eq_or_lt with h | h
    · rw [← h, mul_zero, zero_add]
      exact mul_pos (sub_pos.2 h11) (by linarith)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h10) h)
        (mul_nonneg (sub_pos.2 h11).le h6)

/-- Bounds for the points of an eighth of a circle. -/
theorem octant_bounds {c s r : ℝ} (hr : 0 ≤ r) (h0 : 0 ≤ s) (h1 : s ≤ c) (h : s ^ 2 + c ^ 2 = 1) :
    1 ≤ 2 * s * c + c ^ 2 - s ^ 2 ∧ r * (7 / 10) ≤ r * c ∧ r * c ≤ r ∧ 0 ≤ r * s ∧
      r * s ≤ r * (5 / 7) :=
  ⟨by nlinarith, mul_le_mul_of_nonneg_left (by nlinarith) hr,
    mul_le_of_le_one_right hr (by nlinarith), mul_nonneg hr h0,
    mul_le_mul_of_nonneg_left (by nlinarith) hr⟩

/-- The azimuth lies between those of the ends of an edge. -/
theorem between_azimuths (k : ℤ) {θ : ℝ} (h : θ ∈ Icc (k * (π / 4)) ((k + 1) * (π / 4))) :
    cyclicPoint 1 roundPolygon k 1 * cos θ ≤ cyclicPoint 1 roundPolygon k 0 * sin θ ∧
      cyclicPoint 1 roundPolygon (k + 1) 0 * sin θ ≤
        cyclicPoint 1 roundPolygon (k + 1) 1 * cos θ := by
  obtain ⟨ρ₀, z₀, h0, e0⟩ := exists_roundPolygon_eq k
  obtain ⟨ρ₁, z₁, h1, e1⟩ := exists_roundPolygon_eq (k + 1)
  have hπ := pi_pos
  have s0 := mul_nonneg h0.le (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h.1)
    (by linarith [h.2]))
  have s1 := mul_nonneg h1.le (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h.2)
    (by linarith [h.1]))
  rw [sin_sub] at s0 s1
  rw [e0, e1]
  simp only [cyl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  constructor <;> linarith

/-- **The coil is in the boxes in turn.** -/
theorem roundCoil_mem_roundCell (k : ℤ) {t : ℝ} (ht : t ∈ Icc (roundTime k) (roundTime (k + 1))) :
    roundCoil 0 t ∈ roundCell k := by
  obtain ⟨s0, s1⟩ := between_azimuths k (θ := roundAzimuth t) (by
    simp only [roundTime, roundAzimuth, mem_Icc] at ht ⊢
    push_cast at ht
    constructor <;> linarith)
  have h2 : 2 * t = 2 * roundAzimuth t + π / 4 + π := by rw [roundAzimuth]; ring
  have hs2 : 7 / 10 ≤ √2 / 2 := by
    have : 7 / 5 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
    linarith
  have hp := sin_sq_add_cos_sq (roundAzimuth t)
  have hsin : sin (2 * t) = -(√2 / 2) * (2 * sin (roundAzimuth t) * cos (roundAzimuth t) +
      cos (roundAzimuth t) ^ 2 - sin (roundAzimuth t) ^ 2) := by
    rw [h2, sin_add_pi, sin_add, sin_two_mul, cos_two_mul', cos_pi_div_four, sin_pi_div_four]
    ring
  have hcos : cos (2 * t) = √2 / 2 * (2 * sin (roundAzimuth t) * cos (roundAzimuth t) -
      cos (roundAzimuth t) ^ 2 + sin (roundAzimuth t) ^ 2) := by
    rw [h2, cos_add_pi, cos_add, sin_two_mul, cos_two_mul', cos_pi_div_four, sin_pi_div_four]
    ring
  have hσ := neg_one_le_sin (2 * t)
  have hσ' := sin_le_one (2 * t)
  have hκ := neg_one_le_cos (2 * t)
  have hκ' := cos_le_one (2 * t)
  rw [roundCoil_apply, cyl]
  obtain ⟨q, n, hn, rfl⟩ := exists_octant k
  rw [add_right_comm] at s1
  rw [cyclicPoint_roundPolygon, octantPoint_add] at s0 s1
  rw [roundCell_add, roundCell, mem_latticeBox_iff]
  clear ht h2
  generalize sin (roundAzimuth t) = Y at *
  generalize cos (roundAzimuth t) = X at *
  generalize sin (2 * t) = σ at *
  generalize cos (2 * t) = κ at *
  have hr : 0 ≤ 36 + 16 * σ := by linarith
  have hS : 1 ≤ 2 * Y * X + X ^ 2 - Y ^ 2 → σ ≤ -(7 / 10) := fun h => by nlinarith
  have hS' : 1 ≤ -(2 * Y * X + X ^ 2 - Y ^ 2) → 7 / 10 ≤ σ := fun h => by nlinarith
  have hD : 1 ≤ 2 * Y * X - X ^ 2 + Y ^ 2 → 7 / 10 ≤ κ := fun h => by nlinarith
  have hD' : 1 ≤ -(2 * Y * X - X ^ 2 + Y ^ 2) → κ ≤ -(7 / 10) := fun h => by nlinarith
  clear hsin hcos hs2
  interval_cases n <;> simp [octantPoint, roundPolygon, lowCorners, highCorners] at s0 s1 ⊢
  · obtain ⟨o, b⟩ := octant_bounds (c := X) (s := Y) hr (by linarith) (by linarith) (by linarith)
    have := hS (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := Y) (s := X) hr (by linarith) (by linarith) (by linarith)
    have := hD (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := Y) (s := -X) hr (by linarith) (by linarith) (by linarith)
    have := hS' (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := -X) (s := Y) hr (by linarith) (by linarith) (by linarith)
    have := hD' (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := -X) (s := -Y) hr (by linarith) (by linarith) (by linarith)
    have := hS (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := -Y) (s := -X) hr (by linarith) (by linarith) (by linarith)
    have := hD (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := -Y) (s := X) hr (by linarith) (by linarith) (by linarith)
    have := hS' (by linarith)
    constructorm* _ ∧ _ <;> linarith
  · obtain ⟨o, b⟩ := octant_bounds (c := X) (s := -Y) hr (by linarith) (by linarith) (by linarith)
    have := hD' (by linarith)
    constructorm* _ ∧ _ <;> linarith

/-- **The coil is in the class of the round polygon.** -/
theorem isRoundedWithin_roundCoil (h : (polyLink 1 1 [roundPolygon]).Embedded) :
    IsRoundedWithin (ringSite 0 '' twistCircle)ᶜ (polyLink 1 1 [roundPolygon]) roundCoil := by
  have h0 : ∀ i : Fin 1, [roundPolygon].getD i [] = roundPolygon := fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have h8 : ((roundPolygon.length : ℕ) : ℤ) = 8 := rfl
  refine isRoundedWithin_polyLink_of_runsAlong h (C := fun _ => roundCell) (e := fun _ => roundTime)
    (fun i => ?_) (fun i k => ?_) (fun i k => ?_) (fun i j k l hc => ?_)
    isOpen_compl_ringSite_zero (fun _ => roundCell_subset) _ fun i => ?_ <;> simp only [h0] at *
  · decide
  · exact roundCell_add k 1
  · exact roundCell_spec k
  · exact disjoint_roundCell (hc.resolve_left fun h => h (Subsingleton.elim _ _))
  · rw [Subsingleton.elim i 0]
    refine ⟨fun k => ?_, fun k => ?_, fun k t => roundCoil_mem_roundCell k,
      exists_roundCoil_advances⟩ <;> simp only [roundTime, h8] <;> push_cast
    · linarith [pi_pos]
    · ring

end FurtherProofs.HaydenSundberg

end

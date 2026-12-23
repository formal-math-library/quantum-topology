/-
An integer polygon in position to the unit cylinder and its roundings.
-/
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Diagram.PolygonRounding
import Canon.Lemmas.Khovanov.Mutation.RadialWall
import Canon.Lemmas.Knot.TurnedRounding

/-!
# Integer polygons with radial edges at a circle

An integer polygon is in disc position if each edge stays well inside or well outside the circle
through the points `(±10, ±10)`, or is one of the four radial edges from `(±8, ±8, 0)` to
`(±12, ±12, 0)`.  Scaled to the unit circle it has roundings whose windows lie on the two sides of
the wall and which are radial near the wall.

## Main definitions and results

* `Diagram.IntPolygon.InDisc u inn`: the disc position.
* `Diagram.IntPolygon.exists_turnedRoundings`: roundings of such a polygon and of the turned one
  that differ by a cylinder turn.
-/

open Set Knot Knot.Link
open scoped Manifold

noncomputable section

namespace Diagram

namespace IntPolygon

variable {m : ℕ} {u : Fin (m + 1) → ℤ × ℤ × ℤ} {inn : Fin (m + 1) → Bool}

/-- The factor that takes `(±10, ±10, 0)` to the four points on the wall. -/
def discScale : ℝ := Real.sqrt 2 / 20

/-- The scale is positive. -/
theorem discScale_pos : 0 < discScale := by
  unfold discScale
  positivity

/-- The square of the scale. -/
theorem discScale_sq : discScale ^ 2 = 1 / 200 := by
  rw [discScale, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- The integer point that is scaled to the `k`-th point on the wall, divided by ten. -/
def diagonal (c : ℤ) (k : ZMod 4) : ℤ × ℤ × ℤ :=
  (if k = 0 ∨ k = 3 then c else -c, if k = 0 ∨ k = 1 then c else -c, 0)

/-- The scaled half turn of an integer point. -/
def turn (a : Fin 3) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (if (0 : Fin 3) = a then p.1 else -p.1, if (1 : Fin 3) = a then p.2.1 else -p.2.1,
    if (2 : Fin 3) = a then p.2.2 else -p.2.2)

/-- The edge from `i` to its successor is radial at the `k`-th point on the wall. -/
abbrev IsRadialEdge (u : Fin (m + 1) → ℤ × ℤ × ℤ) (inn : Fin (m + 1) → Bool) (i : Fin (m + 1))
    (k : ZMod 4) : Prop :=
  (inn i = true ∧ inn (i + 1) = false ∧ u i = diagonal 8 k ∧ u (i + 1) = diagonal 12 k) ∨
    (inn i = false ∧ inn (i + 1) = true ∧ u i = diagonal 12 k ∧ u (i + 1) = diagonal 8 k)

/-- The eight directions that show an edge to be outside, each with its least value. -/
def outerTests : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 17), (-1, 0, 17), (0, 1, 17), (0, -1, 17), (1, 1, 24), (-1, 1, 24), (-1, -1, 24),
    (1, -1, 24)]

/-- The polygon is in disc position: an edge between inner vertices stays inside the circle, one
between outer vertices outside, and the others are the four radial edges. -/
structure InDisc (u : Fin (m + 1) → ℤ × ℤ × ℤ) (inn : Fin (m + 1) → Bool) : Prop where
  /-- The inner vertices are well inside. -/
  inner : ∀ i, inn i = true → (u i).1 ^ 2 + (u i).2.1 ^ 2 ≤ 128
  /-- The outer edges are well outside. -/
  outer : ∀ i, inn i = false → inn (i + 1) = false → ∃ t ∈ outerTests,
    t.2.2 ≤ t.1 * (u i).1 + t.2.1 * (u i).2.1 ∧
      t.2.2 ≤ t.1 * (u (i + 1)).1 + t.2.1 * (u (i + 1)).2.1
  /-- An edge that changes the side is radial. -/
  radial : ∀ i, inn i ≠ inn (i + 1) → ∃ k, IsRadialEdge u inn i k
  /-- There is a radial edge at every point on the wall. -/
  surjective : ∀ k, ∃ i, IsRadialEdge u inn i k

/-- The tests are values of unit vectors at radius `6 / 5`. -/
theorem outerTests_spec {t : ℤ × ℤ × ℤ} (ht : t ∈ outerTests) :
    0 < t.2.2 ∧ 288 * (t.1 ^ 2 + t.2.1 ^ 2) ≤ t.2.2 ^ 2 := by
  revert t
  decide

/-- A scaled point of the diagonal is a multiple of the point on the wall. -/
theorem vertices_diagonal {i : Fin (m + 1)} {c : ℤ} {k : ZMod 4} (h : u i = diagonal c k) :
    vertices discScale u i = ((c : ℝ) / 10) • wallPoint k := by
  ext j
  fin_cases j <;> simp [vertices, h, diagonal, wallPoint, discScale] <;> split_ifs <;> ring

/-- The square of the distance of a scaled point from the axis. -/
theorem sq_norm_vertProj_polygonPoint (i : Fin (m + 1)) (x : ℝ) :
    ‖vertProj (AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x)‖ ^ 2 =
      (((1 - x) * (u i).1 + x * (u (i + 1)).1) ^ 2 +
        ((1 - x) * (u i).2.1 + x * (u (i + 1)).2.1) ^ 2) / 200 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vertProj, vertices, sq_abs,
    AffineMap.lineMap_apply_module]
  linear_combination (((1 - x) * (u i).1 + x * (u (i + 1)).1) ^ 2 +
    ((1 - x) * (u i).2.1 + x * (u (i + 1)).2.1) ^ 2) * discScale_sq

namespace InDisc

variable (h : InDisc u inn)
include h

/-- An edge between inner vertices has distance at most `4 / 5` from the axis. -/
theorem norm_inner_edge {i : Fin (m + 1)} (hi : inn i = true) (hi' : inn (i + 1) = true) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖vertProj (AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x)‖ ≤
      4 / 5 := by
  have e := sq_norm_vertProj_polygonPoint (u := u) i x
  have h0 : ((u i).1 : ℝ) ^ 2 + ((u i).2.1 : ℝ) ^ 2 ≤ 128 := by exact_mod_cast h.inner i hi
  have h1 : ((u (i + 1)).1 : ℝ) ^ 2 + ((u (i + 1)).2.1 : ℝ) ^ 2 ≤ 128 := by
    exact_mod_cast h.inner _ hi'
  have hx' : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero, e]
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hx.2), mul_le_mul_of_nonneg_left h1 hx.1,
    mul_nonneg hx' (sq_nonneg (((u (i + 1)).1 : ℝ) - (u i).1)),
    mul_nonneg hx' (sq_nonneg (((u (i + 1)).2.1 : ℝ) - (u i).2.1))]

/-- An edge between outer vertices has distance at least `6 / 5` from the axis. -/
theorem norm_outer_edge {i : Fin (m + 1)} (hi : inn i = false) (hi' : inn (i + 1) = false) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    6 / 5 ≤
      ‖vertProj (AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x)‖ := by
  obtain ⟨⟨p, q, K⟩, ht, h0, h1⟩ := h.outer i hi hi'
  obtain ⟨hK, hpq⟩ := outerTests_spec ht
  simp only at h0 h1 hK hpq
  have e := sq_norm_vertProj_polygonPoint (u := u) i x
  set X := (1 - x) * ((u i).1 : ℝ) + x * (u (i + 1)).1 with hX
  set Y := (1 - x) * ((u i).2.1 : ℝ) + x * (u (i + 1)).2.1 with hY
  have h0' : (K : ℝ) ≤ p * (u i).1 + q * (u i).2.1 := by exact_mod_cast h0
  have h1' : (K : ℝ) ≤ p * (u (i + 1)).1 + q * (u (i + 1)).2.1 := by exact_mod_cast h1
  have hpq' : 288 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hpq
  have hK' : (0 : ℝ) < K := Int.cast_pos.2 hK
  have hdot : (K : ℝ) ≤ p * X + q * Y := by
    rw [hX, hY]
    nlinarith [mul_le_mul_of_nonneg_left h0' (sub_nonneg.2 hx.2),
      mul_le_mul_of_nonneg_left h1' hx.1]
  have hCS : (K : ℝ) ^ 2 ≤ ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * (X ^ 2 + Y ^ 2) := by
    nlinarith [pow_le_pow_left₀ hK'.le hdot 2, sq_nonneg ((p : ℝ) * Y - q * X)]
  have hpos : 0 < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
    by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
      (add_nonneg (sq_nonneg X) (sq_nonneg Y))]
  rw [← pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero, e]
  nlinarith

end InDisc

/-- The distance from the axis along a radial edge, run through outwards or inwards. -/
theorem norm_radial_edge {i : Fin (m + 1)} {k : ZMod 4} (h : IsRadialEdge u inn i k) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x =
        (if inn i then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5) • wallPoint k ∧
      ‖vertProj (AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x)‖ =
        if inn i then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5 := by
  have e : AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x =
      (if inn i then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5) • wallPoint k := by
    rcases h with ⟨h0, -, e0, e1⟩ | ⟨h0, -, e0, e1⟩ <;>
      rw [vertices_diagonal e0, vertices_diagonal e1, h0, AffineMap.lineMap_apply_module] <;>
      simp only [Bool.false_eq_true, if_false, if_true, smul_smul, ← add_smul] <;>
      push_cast <;> congr 1 <;> ring
  refine ⟨e, ?_⟩
  rw [e, vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs, abs_of_pos]
  split_ifs <;> linarith [hx.1, hx.2]

section Rounding

variable (h : InDisc u inn)
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℝ}
  (hL : IsRounding (fun _ : Fin 1 => vertices discScale u) L r)
  (hnear : ∀ t, ‖L 0 t - polygonLoop (vertices discScale u) t‖ ≤ 1 / 20)

include h hL hnear

/-- The position of a rounding over an edge: inside, outside, or over a radial edge, exactly on it
except near its ends. -/
theorem edge_cases (z : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (inn (polygonEdgeAt m (z : ℝ)) = true ∧ inn (polygonEdgeAt m (z : ℝ) + 1) = true ∧
      ‖vertProj (L 0 (polygonAngle m (z + x)))‖ ≤ 17 / 20) ∨
    (inn (polygonEdgeAt m (z : ℝ)) = false ∧ inn (polygonEdgeAt m (z : ℝ) + 1) = false ∧
      23 / 20 ≤ ‖vertProj (L 0 (polygonAngle m (z + x)))‖) ∨
    ∃ k, IsRadialEdge u inn (polygonEdgeAt m (z : ℝ)) k ∧
      (x ∈ Icc r (1 - r) → L 0 (polygonAngle m (z + x)) =
        (if inn (polygonEdgeAt m (z : ℝ)) then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5) •
          wallPoint k) ∧
      |‖vertProj (L 0 (polygonAngle m (z + x)))‖ -
        if inn (polygonEdgeAt m (z : ℝ)) then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5| ≤
          1 / 20 := by
  set i := polygonEdgeAt m (z : ℝ)
  have hP := hnear (polygonAngle m (z + x))
  rw [polygonLoop_polygonAngle, polygonRun_forward _ z hx] at hP
  set P := AffineMap.lineMap (vertices discScale u i) (vertices discScale u (i + 1)) x with hPdef
  have hd : |‖vertProj (L 0 (polygonAngle m (z + x)))‖ - ‖vertProj P‖| ≤ 1 / 20 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [vertProj_sub]
    exact (norm_vertProj_le _).trans hP
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  by_cases hs : inn i = inn (i + 1)
  · rcases Bool.eq_false_or_eq_true (inn i) with hi | hi
    · refine Or.inl ⟨hi, hs ▸ hi, ?_⟩
      linarith [h.norm_inner_edge hi (hs ▸ hi) hx]
    · refine Or.inr (Or.inl ⟨hi, hs ▸ hi, ?_⟩)
      linarith [h.norm_outer_edge hi (hs ▸ hi) hx]
  · obtain ⟨k, hk⟩ := h.radial i hs
    obtain ⟨e1, e2⟩ := norm_radial_edge hk hx
    refine Or.inr (Or.inr ⟨k, hk, fun hxr => ?_, by rw [← e2]; exact hd⟩)
    rw [hL.apply_eq 0 _ (fract_mem_of_abs z hL.pos (by rwa [abs_of_nonneg hx.1])),
      polygonLoop_polygonAngle, polygonRun_forward _ z hx, e1]

/-- The windows of a rounding are on their sides. -/
theorem hasSides : HasSides inn L := by
  have hr8 := hL.lt
  -- the two halves of an edge
  have key : ∀ (y : ℤ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      (x ≤ 1 / 2 →
        (inn (polygonEdgeAt m (y : ℝ)) = true →
          ‖vertProj (L 0 (polygonAngle m (y + x)))‖ ≤ 1) ∧
        (inn (polygonEdgeAt m (y : ℝ)) = false →
          1 ≤ ‖vertProj (L 0 (polygonAngle m (y + x)))‖)) ∧
      (1 / 2 ≤ x →
        (inn (polygonEdgeAt m (y : ℝ) + 1) = true →
          ‖vertProj (L 0 (polygonAngle m (y + x)))‖ ≤ 1) ∧
        (inn (polygonEdgeAt m (y : ℝ) + 1) = false →
          1 ≤ ‖vertProj (L 0 (polygonAngle m (y + x)))‖)) ∧
      (‖vertProj (L 0 (polygonAngle m (y + x)))‖ = 1 → x = 1 / 2 ∧
        inn (polygonEdgeAt m (y : ℝ) + 1) ≠ inn (polygonEdgeAt m (y : ℝ))) := by
    intro y x hx
    rcases edge_cases h hL hnear y hx with ⟨h0, h1, hn⟩ | ⟨h0, h1, hn⟩ | ⟨k, hk, he, hd⟩
    · refine ⟨fun _ => ⟨fun _ => by linarith, fun hb => ?_⟩,
        fun _ => ⟨fun _ => by linarith, fun hb => ?_⟩, fun e => by linarith⟩
      · rw [h0] at hb; exact Bool.noConfusion hb
      · rw [h1] at hb; exact Bool.noConfusion hb
    · refine ⟨fun _ => ⟨fun hb => ?_, fun _ => by linarith⟩,
        fun _ => ⟨fun hb => ?_, fun _ => by linarith⟩, fun e => by linarith⟩
      · rw [h0] at hb; exact Bool.noConfusion hb
      · rw [h1] at hb; exact Bool.noConfusion hb
    set R := ‖vertProj (L 0 (polygonAngle m (y + x)))‖
    have hexact : x ∈ Icc r (1 - r) →
        R = if inn (polygonEdgeAt m (y : ℝ)) then 4 / 5 + 2 * x / 5 else 6 / 5 - 2 * x / 5 := by
      intro hxr
      simp only [R, he hxr, vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one,
        Real.norm_eq_abs]
      rw [abs_of_pos]
      split_ifs <;> linarith [hx.1, hx.2]
    obtain ⟨hd1, hd2⟩ := abs_le.1 hd
    rcases hk with ⟨h0, h1, -, -⟩ | ⟨h0, h1, -, -⟩ <;>
      simp only [h0, h1, Bool.false_eq_true, if_false, if_true] at hd1 hd2 hexact ⊢
    · have hlo : x < 1 / 2 → R < 1 := fun hlt => by
        by_cases hxr : x ∈ Icc r (1 - r)
        · rw [hexact hxr]; linarith
        · rcases not_and_or.1 hxr with hxr | hxr <;> linarith [not_le.1 hxr]
      have hhi : 1 / 2 < x → 1 < R := fun hlt => by
        by_cases hxr : x ∈ Icc r (1 - r)
        · rw [hexact hxr]; linarith
        · rcases not_and_or.1 hxr with hxr | hxr <;> linarith [not_le.1 hxr]
      have hmid : x = 1 / 2 → R = 1 := fun he => by
        rw [hexact ⟨by linarith, by linarith⟩, he]; norm_num
      refine ⟨fun hle => ⟨fun _ => ?_, by simp⟩, fun hle => ⟨by simp, fun _ => ?_⟩,
        fun e => ⟨?_, by simp⟩⟩
      · rcases hle.lt_or_eq with hlt | heq
        exacts [(hlo hlt).le, (hmid heq).le]
      · rcases hle.lt_or_eq with hlt | heq
        exacts [(hhi hlt).le, (hmid heq.symm).ge]
      · rcases lt_trichotomy x (1 / 2) with hlt | heq | hlt
        exacts [absurd e (hlo hlt).ne, heq, absurd e (hhi hlt).ne']
    · have hlo : x < 1 / 2 → 1 < R := fun hlt => by
        by_cases hxr : x ∈ Icc r (1 - r)
        · rw [hexact hxr]; linarith
        · rcases not_and_or.1 hxr with hxr | hxr <;> linarith [not_le.1 hxr]
      have hhi : 1 / 2 < x → R < 1 := fun hlt => by
        by_cases hxr : x ∈ Icc r (1 - r)
        · rw [hexact hxr]; linarith
        · rcases not_and_or.1 hxr with hxr | hxr <;> linarith [not_le.1 hxr]
      have hmid : x = 1 / 2 → R = 1 := fun he => by
        rw [hexact ⟨by linarith, by linarith⟩, he]; norm_num
      refine ⟨fun hle => ⟨by simp, fun _ => ?_⟩, fun hle => ⟨fun _ => ?_, by simp⟩,
        fun e => ⟨?_, by simp⟩⟩
      · rcases hle.lt_or_eq with hlt | heq
        exacts [(hlo hlt).le, (hmid heq).ge]
      · rcases hle.lt_or_eq with hlt | heq
        exacts [(hhi hlt).le, (hmid heq.symm).le]
      · rcases lt_trichotomy x (1 / 2) with hlt | heq | hlt
        exacts [absurd e (hlo hlt).ne', heq, absurd e (hhi hlt).ne]
  intro z s hs
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  rcases le_total 0 s with h0 | h0
  · obtain ⟨k1, -, k3⟩ := key z s ⟨h0, by linarith⟩
    exact ⟨(k1 hs2).1, (k1 hs2).2, fun e => Or.inl (k3 e)⟩
  · obtain ⟨-, k2, k3⟩ := key (z - 1) (1 + s) ⟨by linarith, by linarith⟩
    rw [polygonEdgeAt_intCast_pred, Int.cast_sub, Int.cast_one, sub_add_cancel,
      show (z : ℝ) - 1 + (1 + s) = z + s by ring] at k2 k3
    obtain ⟨k2a, k2b⟩ := k2 (by linarith)
    refine ⟨k2a, k2b, fun e => Or.inr ?_⟩
    obtain ⟨e1, e2⟩ := k3 e
    exact ⟨by linarith, e2.symm⟩

/-- Near the wall a rounding consists of the four radial segments. -/
theorem wall : ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ p, |‖vertProj p‖ - 1| ≤ δ →
    (p ∈ L.carrier ↔ ∃ k, p = ‖vertProj p‖ • wallPoint k) := by
  have hr8 := hL.lt
  refine ⟨1 / 40, by norm_num, by norm_num, fun p hp => ?_⟩
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  constructor
  · intro hmem
    obtain ⟨j, θ, rfl⟩ : ∃ j θ, L j θ = p := by simpa [Knot.Link.carrier] using hmem
    rw [Subsingleton.elim j 0] at hp1 hp2 ⊢
    set t := angleTime m θ
    have et : θ = polygonAngle m ((⌊t⌋ : ℝ) + Int.fract t) := by
      rw [Int.floor_add_fract, polygonAngle_angleTime]
    have hx : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rcases edge_cases h hL hnear ⌊t⌋ hx with ⟨-, -, hn⟩ | ⟨-, -, hn⟩ | ⟨k, -, he, hd⟩
    · rw [← et] at hn; linarith
    · rw [← et] at hn; linarith
    · rw [← et] at he hd
      obtain ⟨hd1, hd2⟩ := abs_le.1 hd
      have hxr : Int.fract t ∈ Icc r (1 - r) := by
        constructor <;> split_ifs at hd1 hd2 <;> linarith
      refine ⟨k, ?_⟩
      rw [he hxr, vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs,
        abs_of_pos]
      split_ifs <;> linarith [hx.1, hx.2]
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi⟩ := h.surjective k
    set ρ := ‖vertProj p‖
    set x : ℝ := if inn i then (ρ - 4 / 5) * 5 / 2 else (6 / 5 - ρ) * 5 / 2 with hxdef
    have hx : x ∈ Icc r (1 - r) := by
      rw [hxdef]
      constructor <;> split_ifs <;> linarith
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hL.pos.le.trans hx.1, by linarith [hx.2, hL.pos]⟩
    refine mem_iUnion.2 ⟨0, polygonAngle m (((i : ℕ) : ℤ) + x), ?_⟩
    rw [hL.apply_eq 0 _ (fract_mem_of_abs ((i : ℕ) : ℤ) hL.pos (by rwa [abs_of_nonneg hx'.1])),
      polygonLoop_polygonAngle, polygonRun_forward _ ((i : ℕ) : ℤ) hx', polygonEdgeAt_val,
      (norm_radial_edge hi hx').1, hk, hxdef]
    congr 1
    split_ifs <;> ring

end Rounding

/-- Turning commutes with scaling. -/
theorem vertices_turn (s : ℝ) (a : Fin 3) {w : Fin (m + 1) → ℤ × ℤ × ℤ} {j i : Fin (m + 1)}
    {b : Bool} (h : w j = if b then turn a (u i) else u i) :
    vertices s w j = sideMap a b (vertices s u i) := by
  cases b
  · ext l
    simp [vertices, sideMap, h]
  · ext l
    simp only [vertices, h, if_true, turn]
    fin_cases a <;> fin_cases l <;> simp [sideMap, axisTurn_apply]

/-- The turned vertices of an integer polygon: those of `u` in the order `π`, the inner ones
turned. -/
def turned (a : Fin 3) (u : Fin (m + 1) → ℤ × ℤ × ℤ) (inn : Fin (m + 1) → Bool)
    (π : Fin (m + 1) → Fin (m + 1)) (j : Fin (m + 1)) : ℤ × ℤ × ℤ :=
  if inn (π j) then turn a (u (π j)) else u (π j)

/-- The order `π` keeps the neighbours of the vertices and the changes of side. -/
abbrev KeepsNeighbours (a : Fin 3) (u : Fin (m + 1) → ℤ × ℤ × ℤ) (inn : Fin (m + 1) → Bool)
    (π : Fin (m + 1) → Fin (m + 1)) : Prop :=
  ∀ j, turned a u inn π (j + 1) = (if inn (π j) then turn a (u (π j + 1)) else u (π j + 1)) ∧
    turned a u inn π (j - 1) = (if inn (π j) then turn a (u (π j - 1)) else u (π j - 1)) ∧
    (inn (π j + 1) ≠ inn (π j) → inn (π (j + 1)) ≠ inn (π j)) ∧
    (inn (π j - 1) ≠ inn (π j) → inn (π (j - 1)) ≠ inn (π j))

/-- **Roundings that differ by a turn.**  An integer polygon in disc position and its turned
polygon, drawing two codes, have roundings that differ by a cylinder turn. -/
theorem exists_turnedRoundings {a : Fin 3} {π : Fin (m + 1) ≃ Fin (m + 1)} {D D' : PD}
    {A B : Fin D.numCrossings → Fin (m + 1)} {ε : Fin D.numCrossings → ℤˣ}
    {A' B' : Fin D'.numCrossings → Fin (m + 1)} {ε' : Fin D'.numCrossings → ℤˣ}
    (h : InDisc u inn) (hπ : KeepsNeighbours a u inn π) (hD : Draws D u A B ε)
    (hD' : Draws D' (turned a u inn π) A' B' ε') :
    ∃ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∃ o, D.IsDiagramOf o L) ∧ (∃ o, D'.IsDiagramOf o L') ∧ L.IsCylinderTurn L' a := by
  have hs := discScale_pos
  have hreg : ∀ p ∈ (univ : Set (Σ _ : Fin 1, Fin (m + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ _ : Fin 1, Fin (m + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (fun _ : Fin 1 => vertices discScale u) p) =
        polygonShadow (polygonPoint (fun _ : Fin 1 => vertices discScale u) q) →
      0 < p.2 ∧ polygonTurn (fun _ : Fin 1 => vertices discScale u) p.1 q.1 ≠ 0 := by
    intro p hp q hq hne he
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hD.exists_passage hs hp.2 hq.2 hne he <;>
      refine ⟨by norm_num [Draws.mid], ?_⟩
    · exact Draws.polygonTurn_eq (u := u) (A c) (B c) ▸
        mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 (hD.crossing c).2.2.1)
    · rw [polygonTurn_swap, neg_ne_zero]
      exact Draws.polygonTurn_eq (u := u) (A c) (B c) ▸
        mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 (hD.crossing c).2.2.1)
  obtain ⟨r, hr, hr0, L, hL, hnear⟩ := exists_isRounding (m := fun _ : Fin 1 => m)
    (hD.injOn_polygonPoint hs) hreg (r₀ := 1 / 8) (ρ := 1) (ε := 1 / 20) (by norm_num)
    one_pos (by norm_num)
  have hnear' : ∀ t, ‖L 0 t - polygonLoop (vertices discScale u) t‖ ≤ 1 / 20 := hnear.1 0
  have hT : TurnsTo a (vertices discScale u) (vertices discScale (turned a u inn π)) inn π :=
    ⟨fun j => vertices_turn _ a rfl, fun j => vertices_turn _ a (hπ j).1,
      fun j => vertices_turn _ a (hπ j).2.1, fun j => (hπ j).2.2.1, fun j => (hπ j).2.2.2⟩
  obtain ⟨L', hL', hturn⟩ := hT.exists_isRounding hL (hasSides h hL hnear')
    (hD'.injOn_polygonPoint hs) (wall h hL hnear')
  refine ⟨L, L', (hD.isDiagramOfPolygons hs).exists_isDiagramOf_of_isRounding hL ?_,
    (hD'.isDiagramOfPolygons hs).exists_isDiagramOf_of_isRounding hL' ?_, hturn⟩
  · intro p hp q hq hne he
    obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hD.exists_passage hs hp.2 hq.2 hne he <;>
      exact ⟨by show 2 * r < 1 / 2; linarith, by show (1 : ℝ) / 2 < 1 - 2 * r; linarith⟩
  · intro p hp q hq hne he
    obtain ⟨c, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hD'.exists_passage hs hp.2 hq.2 hne he <;>
      exact ⟨by show 2 * r < 1 / 2; linarith, by show (1 : ℝ) / 2 < 1 - 2 * r; linarith⟩

end IntPolygon

end Diagram

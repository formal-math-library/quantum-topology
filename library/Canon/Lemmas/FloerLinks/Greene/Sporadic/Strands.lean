/-
Curves between families of strands in the chart of the surface.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Strip
import Mathlib.Tactic.Positivity

/-!
# Curves between strands

A strand runs over one turn of the core from one short interval of meridian angles to another,
interpolated as the segment of a one bridge braid is.  Positions are integers in units of `1 / N`
of a turn, carried to angles by `turnAngle`.  A point avoids a strand when its angle differs from
all of the strand's angles over it; this follows from inequalities between the positions, at a
level of the crossings and along a piece interpolated between two positions.

## Main results

* `FloerLinks.Greene.Sporadic.Scale`: positions and their angles.
* `Scale.IsFree`, `Scale.IsApart`: the inequalities.
* `Scale.avoids_low`, `Scale.avoids_high`, `Scale.avoids_between`: the three criteria.
* `Scale.notMem_braidKnot`: avoiding the strands of the braid keeps off its knot.
-/

open Set Manifold3 Manifold3.TunnelOne

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- Positions in units of `1 / size` of a turn, with the far foot at `foot`. -/
structure Scale where
  /-- The positions in one turn. -/
  size : ℕ
  /-- The position of the far foot. -/
  foot : ℤ
  /-- The foot is within the turn. -/
  foot_pos : 0 < foot
  /-- The foot is before the end of the turn. -/
  foot_lt : foot < size

/-- A strand over one turn of the core. -/
structure Strand where
  /-- The middle at the start. -/
  bottom : ℤ
  /-- The middle at the end. -/
  top : ℤ
  /-- Half the width. -/
  width : ℕ

/-- The interpolation between two crossings after `x` turns. -/
def blendAt (x : ℝ) : ℝ := Real.smoothTransition (3 * Int.fract x - 1)

/-- The blend lies between `0` and `1`. -/
theorem blendAt_mem (x : ℝ) : blendAt x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- In the first third of a turn the blend is `0`. -/
theorem blendAt_low {x : ℝ} {i : ℤ} (h0 : (i : ℝ) ≤ x) (h1 : x ≤ i + 1 / 3) : blendAt x = 0 := by
  have hf : ⌊x⌋ = i := Int.floor_eq_iff.2 ⟨h0, by linarith⟩
  exact Real.smoothTransition.zero_of_nonpos (by rw [Int.fract, hf]; linarith)

/-- In the last third of a turn the blend is `1`. -/
theorem blendAt_high {x : ℝ} {i : ℤ} (h0 : (i : ℝ) + 2 / 3 ≤ x) (h1 : x < i + 1) :
    blendAt x = 1 := by
  have hf : ⌊x⌋ = i := Int.floor_eq_iff.2 ⟨by linarith, h1⟩
  exact Real.smoothTransition.one_of_one_le (by rw [Int.fract, hf]; linarith)

/-- The blend repeats with the turns. -/
theorem blendAt_add_int (x : ℝ) (d : ℤ) : blendAt (x + d) = blendAt x := by
  rw [blendAt, blendAt, Int.fract_add_intCast]

variable (S : Scale)

namespace Scale

/-- A scale has positive size. -/
theorem size_pos : (0 : ℝ) < S.size := by
  have h : (0 : ℤ) < S.size := lt_trans S.foot_pos S.foot_lt
  exact_mod_cast h

/-- The part of a turn before the far foot. -/
def gap : ℝ := (S.foot : ℝ) / S.size

/-- The gap of a scale lies strictly between `0` and `1`. -/
theorem gap_mem : 0 < S.gap ∧ S.gap < 1 :=
  ⟨div_pos (by exact_mod_cast S.foot_pos) S.size_pos,
    (div_lt_one S.size_pos).2 (by exact_mod_cast S.foot_lt)⟩

/-- The angle of a position. -/
def angle (p : ℤ) : ℝ := turnAngle S.gap ((p : ℝ) / S.size)

/-- Angles increase with the positions. -/
theorem strictMono_angle : StrictMono S.angle := fun _ _ h =>
  strictMono_turnAngle S.gap_mem.1
    ((div_lt_div_iff_of_pos_right S.size_pos).2 (by exact_mod_cast h))

/-- A whole size adds a whole turn. -/
theorem angle_add (p k : ℤ) : S.angle (p + k * S.size) = S.angle p + 2 * Real.pi * k := by
  rw [angle, angle, ← turnAngle_add_int]
  congr 1
  have := S.size_pos.ne'
  push_cast
  field_simp

/-- The angle `b` is one of the angles of the strand `s` after `x` turns. -/
def Over (s : Strand) (x b : ℝ) : Prop :=
  b ∈ Icc ((1 - blendAt x) * S.angle (s.bottom - s.width) + blendAt x * S.angle (s.top - s.width))
    ((1 - blendAt x) * S.angle (s.bottom + s.width) + blendAt x * S.angle (s.top + s.width))

/-- The point over the angle `a` after `x` turns is on none of the strands. -/
def Avoids (L : List Strand) (a x : ℝ) : Prop :=
  ∀ s ∈ L, ∀ b, S.Over s x b → ∀ m : ℤ, a ≠ b + 2 * Real.pi * m

/-- No translate of the interval around `u` meets the interval after `p` up to `q`. -/
def IsFree (p q u : ℤ) (r : ℕ) : Prop :=
  let k := (p - u - r) / (S.size : ℤ)
  u + r + k * S.size ≤ p ∧ q < u - r + (k + 1) * S.size

/-- The piece from `p` to `q` keeps strictly between two translates of the strand. -/
def IsApart (p q : ℤ) (s : Strand) : Prop :=
  let k := (p - s.bottom - s.width) / (S.size : ℤ)
  s.bottom + s.width + k * S.size < p ∧ p < s.bottom - s.width + (k + 1) * S.size ∧
    s.top + s.width + k * S.size < q ∧ q < s.top - s.width + (k + 1) * S.size

instance (p q u : ℤ) (r : ℕ) : Decidable (S.IsFree p q u r) := by
  unfold IsFree; infer_instance

instance (p q : ℤ) (s : Strand) : Decidable (S.IsApart p q s) := by
  unfold IsApart; infer_instance

/-- A value strictly between neighbouring translates is no translate. -/
theorem ne_of_between {a b : ℝ} {k : ℤ} (h0 : b + 2 * Real.pi * k < a)
    (h1 : a < b + 2 * Real.pi * (k + 1)) (m : ℤ) : a ≠ b + 2 * Real.pi * m := by
  rintro rfl
  have h2 : ((k : ℤ) : ℝ) < m := lt_of_mul_lt_mul_left (by linarith) Real.two_pi_pos.le
  have h3 : (m : ℝ) < ((k + 1 : ℤ) : ℝ) :=
    lt_of_mul_lt_mul_left (by push_cast; linarith) Real.two_pi_pos.le
  have h2' : k < m := by exact_mod_cast h2
  have h3' : m < k + 1 := by exact_mod_cast h3
  omega

/-- An angle in a free interval is over no translate of the strand. -/
theorem ne_of_isFree {p q u : ℤ} {r : ℕ} (h : S.IsFree p q u r) {a b : ℝ}
    (ha : a ∈ Ioc (S.angle p) (S.angle q)) (hb : b ∈ Icc (S.angle (u - r)) (S.angle (u + r)))
    (m : ℤ) : a ≠ b + 2 * Real.pi * m := by
  set k := (p - u - r) / (S.size : ℤ) with hk
  obtain ⟨h1, h2⟩ := h
  rw [← hk] at h1 h2
  have e1 := S.strictMono_angle.monotone h1
  have e2 := S.strictMono_angle h2
  rw [angle_add] at e1 e2
  push_cast at e2
  exact ne_of_between (k := k) (by linarith [ha.1, hb.2]) (by linarith [ha.2, hb.1]) m

/-- **In the first third of a turn** it is enough to be free of the starts of the strands. -/
theorem avoids_low {L : List Strand} {p q : ℤ}
    (h : ∀ s ∈ L, S.IsFree p q s.bottom s.width) {a x : ℝ} {i : ℤ} (h0 : (i : ℝ) ≤ x)
    (h1 : x ≤ i + 1 / 3) (ha : a ∈ Ioc (S.angle p) (S.angle q)) : S.Avoids L a x :=
  fun s hs b hb m => by
    rw [Over, blendAt_low h0 h1] at hb
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hb
    exact S.ne_of_isFree (h s hs) ha hb m

/-- **In the last third of a turn** it is enough to be free of the ends of the strands. -/
theorem avoids_high {L : List Strand} {p q : ℤ}
    (h : ∀ s ∈ L, S.IsFree p q s.top s.width) {a x : ℝ} {i : ℤ} (h0 : (i : ℝ) + 2 / 3 ≤ x)
    (h1 : x < i + 1) (ha : a ∈ Ioc (S.angle p) (S.angle q)) : S.Avoids L a x :=
  fun s hs b hb m => by
    rw [Over, blendAt_high h0 h1] at hb
    simp only [sub_self, one_mul, zero_mul, zero_add] at hb
    exact S.ne_of_isFree (h s hs) ha hb m

/-- The piece from one position to another. -/
def piece (p q : ℤ) (x : ℝ) : ℝ := (1 - blendAt x) * S.angle p + blendAt x * S.angle q

/-- **An interpolated piece between two translates** avoids the strands. -/
theorem avoids_between {L : List Strand} {p q : ℤ} (h : ∀ s ∈ L, S.IsApart p q s) (x : ℝ) :
    S.Avoids L (S.piece p q x) x := by
  intro s hs b hb m
  obtain ⟨h1, h2, h3, h4⟩ := h s hs
  set k := (p - s.bottom - s.width) / (S.size : ℤ)
  have e1 := S.strictMono_angle h1
  have e2 := S.strictMono_angle h2
  have e3 := S.strictMono_angle h3
  have e4 := S.strictMono_angle h4
  rw [angle_add] at e1 e2 e3 e4
  push_cast at e2 e4
  obtain ⟨b0, b1⟩ := hb
  obtain ⟨t0, t1⟩ := blendAt_mem x
  set t := blendAt x with ht
  have key : ∀ u v u' v' : ℝ, u < v → u' < v' → (1 - t) * u + t * u' < (1 - t) * v + t * v' := by
    intro u v u' v' huv huv'
    rcases t0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := mul_lt_mul_of_pos_left huv' h0
      have := mul_le_mul_of_nonneg_left huv.le (show 0 ≤ 1 - t by linarith)
      linarith
  have l1 := key _ _ _ _ e1 e3
  have l2 := key _ _ _ _ e2 e4
  refine ne_of_between (k := k) ?_ ?_ m
  · show b + 2 * Real.pi * k < (1 - blendAt x) * _ + blendAt x * _
    rw [← ht]; linarith
  · show (1 - blendAt x) * _ + blendAt x * _ < _
    rw [← ht]; linarith

/-! ### The braid -/

/-- The strands of the segment of a braid of `w` turns that advances by `step` positions a
turn. -/
def braidStrands (w : ℕ) (step : ℤ) : List Strand :=
  (List.range w).map fun i : ℕ => ⟨(i : ℤ) * step, ((i : ℤ) + 1) * step, 0⟩

/-- **Avoiding the strands keeps off the knot.** -/
theorem notMem_braidKnot {w : ℕ} {c : ℤ} {n : ℕ} (hw : 0 < w) (hn : 0 < n) {step : ℤ}
    (hs : braidSlope w c n = (step : ℝ) / S.size) (hg : endPlace w c n = S.gap)
    {L : List Strand} (hL : braidStrands w step ⊆ L) {a x : ℝ} (hpos : 0 < holeFn a x)
    (h : S.Avoids L a x) : surfacePoint a x ∉ (braidKnot hw hn c).carrier := by
  refine surfacePoint_notMem_of_pos hw hn hpos fun d m h0 h1 he => ?_
  have hang : ∀ i : ℤ, turnAngle (endPlace w c n) (0 + i * braidSlope w c n) =
      S.angle (i * step) := fun i => by
    rw [angle, hg, hs, zero_add]
    push_cast
    rw [mul_div_assoc]
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 h0)
  have hiw : i < w := by
    have : ⌊x + d⌋ < (w : ℤ) := Int.floor_lt.2 (by exact_mod_cast h1)
    omega
  refine h _ (hL (List.mem_map.2 ⟨i, List.mem_range.2 hiw, rfl⟩)) (braidAngle w c n (x + d)) ?_ m he
  have hb : braidAngle w c n (x + d) = (1 - blendAt x) * S.angle (i * step) +
      blendAt x * S.angle ((i + 1) * step) := by
    rw [braidAngle, parallelAngle, hi, ← blendAt, blendAt_add_int, hang, ← Int.cast_one,
      ← Int.cast_add, hang]
    push_cast
    ring
  rw [hb, Over]
  simp

end Scale

end FloerLinks.Greene.Sporadic

end

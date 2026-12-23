/-
A full twist of the legs of a 1-handle disappears.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetLevels
import Canon.Lemmas.FurtherNotions.KirbySteps.BuiltImage
import Canon.Lemmas.FurtherNotions.KirbySteps.Floor
import Canon.Lemmas.FurtherNotions.KirbySteps.Turn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable

/-!
# Turning a foot

One foot of a standing 1-handle, with the legs on it, is turned by full turns.  The foot is the same
afterwards, and the framed tangle above has got full twists in the bundle of its legs.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_turn`
-/

open Set Function Metric TangleB FurtherNotions.KirbySteps
open FarFloer.HaydenSundberg (hump contDiff_hump hump_eq_one hump_eq_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Places of legs and feet -/

/-- The legs stand over the middle part of a foot. -/
theorem abs_offset_le {n j : ℕ} (hj : j < n) : |offset n j| ≤ 3 / 16 := by
  have h0 : (0 : ℝ) < n + 1 := by positivity
  have h1 : (0 : ℝ) ≤ (j + 1) / (n + 1) := by positivity
  have h2 : ((j : ℝ) + 1) / (n + 1) ≤ 1 := by
    rw [div_le_one h0]
    have : (j : ℝ) < n := by exact_mod_cast hj
    linarith
  rw [offset, abs_le]
  constructor <;> linarith

/-- The legs on the foot `b` of the handle `i` stand over a short interval round the middle of the
foot. -/
theorem exists_of_mem_legs {i n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {p : Space} (hp : p ∈ legs i n ε) :
    0 < p 2 ∧ |p 1| ≤ ε ∧ ∃ b : Bool, |p 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)| ≤ 3 / 16 := by
  obtain ⟨h0, h1, j, hj, h⟩ := hp
  have h2 : |offset n j * spread (p 2)| ≤ 3 / 16 := by
    rw [abs_mul, abs_of_pos (spread_pos h0)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (spread_le_one _)).trans (abs_offset_le hj)
  refine ⟨h0, h1.trans (mul_le_of_le_one_right hε (spread_le_one _)), ?_⟩
  obtain h | h := h
  · refine ⟨false, ?_⟩
    rwa [h, show 2 * (i : ℝ) + 1 / 2 + offset n j * spread (p 2) - ((2 * i + false.toNat : ℕ) +
      1 / 2) = offset n j * spread (p 2) by simp]
  · refine ⟨true, ?_⟩
    rwa [h, show 2 * (i : ℝ) + 3 / 2 + offset n j * spread (p 2) - ((2 * i + true.toNat : ℕ) +
      1 / 2) = offset n j * spread (p 2) by push_cast [Bool.toNat_true]; ring]

/-- The same for all legs up to the height `1`: the feet are numbered from left to right. -/
theorem exists_of_mem_lowerLegs {s m : ℕ} {k : ℕ → ℕ} {ε : ℝ} (hε : 0 ≤ ε) {p : Space}
    (hp : p ∈ lowerLegs s m k ε) : p 2 ≤ 1 ∧ |p 1| ≤ ε ∧
      ∃ N : ℕ, |p 0 - (N + 1 / 2)| ≤ 3 / 16 ∧ (2 * s ≤ N → 1 / 2 < p 2) := by
  obtain ⟨h1, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩ := hp
  · obtain ⟨-, h2, b, hb⟩ := exists_of_mem_legs hε h
    refine ⟨h1, h2, _, hb, fun h => ?_⟩
    cases b <;> simp at h <;> omega
  · obtain ⟨h0, h2, b, hb⟩ := exists_of_mem_legs hε h
    refine ⟨h1, ?_, 2 * (s + i) + b.toNat, ?_, fun _ => ?_⟩
    · simpa [raise] using h2
    · simpa [raise] using hb
    · simp [raise] at h0
      linarith

/-! ### The turn -/

/-- The number of turns at a height: `n` from the height `1 / 4` up to a little above the height
`1`, and none near the floor and above the height `1 + ζ`. -/
def turnHeight (n : ℤ) (ζ z : ℝ) : ℝ :=
  n * (Real.smoothTransition (8 * z - 1) * hump (1 + ζ / 3) (1 + 2 * ζ / 3) z)

/-- The cut-off of the turn, as a function of the squared distance from the axis. -/
def turnRadius : ℝ → ℝ :=
  hump (1 / 16) (9 / 64)

/-- The number of turns is a smooth function of the height. -/
theorem contDiff_turnHeight (n : ℤ) (ζ : ℝ) : ContDiff ℝ ∞ (turnHeight n ζ) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_hump)

/-- Near the floor nothing is turned. -/
theorem turnHeight_of_le (n : ℤ) (ζ : ℝ) {z : ℝ} (hz : z ≤ 1 / 8) : turnHeight n ζ z = 0 := by
  rw [turnHeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]

/-- A little above the height `1` nothing is turned any more. -/
theorem turnHeight_of_ge (n : ℤ) {ζ z : ℝ} (hζ : 0 < ζ) (hz : 1 + 2 * ζ / 3 ≤ z) :
    turnHeight n ζ z = 0 := by
  rw [turnHeight, hump_eq_zero (by linarith) hz, mul_zero, mul_zero]

/-- Between the height `1 / 4` and a little above the height `1` everything is turned `n` times. -/
theorem turnHeight_of_mem (n : ℤ) {ζ z : ℝ} (hζ : 0 < ζ) (h1 : 1 / 4 ≤ z) (h2 : z ≤ 1 + ζ / 3) :
    turnHeight n ζ z = n := by
  rw [turnHeight, Real.smoothTransition.one_of_one_le (by linarith),
    hump_eq_one (by linarith) h2, mul_one, mul_one]

/-- Up to the distance `1 / 4` from the axis the turn is not cut off. -/
theorem turnRadius_of_le {r : ℝ} (h : r ≤ 1 / 16) : turnRadius r = 1 :=
  hump_eq_one (by norm_num) h

/-- At the distance `3 / 8` from the axis in the first direction nothing is turned. -/
theorem turnRadius_of_abs_ge {x y : ℝ} (h : 3 / 8 ≤ |x|) : turnRadius (x ^ 2 + y ^ 2) = 0 := by
  refine hump_eq_zero (by norm_num) ?_
  rw [← sq_abs x]
  nlinarith [sq_nonneg y]

/-- The legs on a foot lie in the part of the cylinder in which the turn is not cut off. -/
theorem turnRadius_of_abs_le {x y : ℝ} (hx : |x| ≤ 3 / 16) (hy : |y| ≤ 1 / 16) :
    turnRadius (x ^ 2 + y ^ 2) = 1 := by
  refine turnRadius_of_le ?_
  rw [← sq_abs x, ← sq_abs y]
  nlinarith [abs_nonneg x, abs_nonneg y]

variable {s t m : ℕ} {h ζ : ℝ} (n : ℤ) (N : ℕ)

/-- Numbers of feet that differ belong to feet at a distance. -/
theorem one_sub_le_abs {M N : ℕ} (hMN : M ≠ N) {x d : ℝ} (hx : |x - (M + 1 / 2)| ≤ d) :
    1 - d ≤ |x - (N + 1 / 2)| := by
  have h1 : (1 : ℝ) ≤ |(M : ℝ) - N| := by
    have : (1 : ℤ) ≤ |(M : ℤ) - N| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hMN))
    exact_mod_cast this
  have h2 := abs_sub_abs_le_abs_sub ((M : ℝ) - N) ((M : ℝ) + 1 / 2 - x)
  have h3 : (M : ℝ) - N - (M + 1 / 2 - x) = x - (N + 1 / 2) := by ring
  rw [h3, abs_sub_comm (M + 1 / 2 : ℝ) x] at h2
  linarith

/-- A standard foot lies within the distance `1 / 4` of its centre, in the first direction and in
the height. -/
theorem abs_standardFoot_sub_le (i : ℕ) (z : ℝ) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) :
    |standardFoot i z b v 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)| ≤ 1 / 4 ∧
      |standardFoot i z b v 2 - z| ≤ 1 / 4 := by
  have h0 := abs_apply_le hv 0
  have h2 := abs_apply_le hv 2
  rw [standardFoot_apply_zero, add_sub_cancel_left]
  constructor
  · cases b <;> simp [abs_div] <;> linarith
  · cases b <;> simp [standardFoot, abs_div] <;> linarith

/-- The turn of a standing foot is an isotopy of the front face. -/
theorem isFaceIsotopy_turnFoot (hζ : 0 < ζ) (hh : ζ + 2 < h) (hs : 2 * s ≤ N) :
    Handlebody.IsFaceIsotopy s t h h (turn (N + 1 / 2) (turnHeight n ζ) turnRadius) := by
  refine isFaceIsotopy_turn (contDiff_turnHeight n ζ) contDiff_hump ?_ ?_
  · rintro p (hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)
    · rw [turnHeight_of_le n ζ (le_trans hp (by norm_num)), zero_mul]
    · have h1 := one_sub_le_abs (N := N) (by cases b <;> simp <;> omega)
        (abs_standardFoot_sub_le i 0 b hv).1
      rw [axisDist, turnRadius_of_abs_ge (by linarith), mul_zero]
  · rintro p (hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)
    · have hp : h ≤ p 2 := hp
      rw [turnHeight_of_ge n hζ (by linarith), zero_mul]
    · have h1 := abs_le.1 (abs_standardFoot_sub_le i h b hv).2
      rw [turnHeight_of_ge n hζ (by linarith), zero_mul]

/-- After full turns of a standing foot all standing feet are the same as before. -/
theorem turn_standardFoot (hζ : 0 < ζ) (i : ℕ) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) :
    turn (N + 1 / 2) (turnHeight n ζ) turnRadius 1 (standardFoot i (1 / 2) b v) =
      standardFoot i (1 / 2) b v := by
  obtain ⟨h0, h2⟩ := abs_standardFoot_sub_le i (1 / 2) b hv
  by_cases hN : 2 * i + b.toNat = N
  · rw [abs_le] at h2
    refine turn_one_of_eq_int (m := n) ?_
    have hr : axisDist (N + 1 / 2) (standardFoot i (1 / 2) b v) = (v 0 ^ 2 + v 1 ^ 2) / 64 := by
      rw [axisDist, standardFoot_apply_zero, hN, add_sub_cancel_left]
      cases b <;> simp [standardFoot] <;> ring
    have hv' := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at hv'
    rw [mem_closedBall_zero_iff] at hv
    rw [turnHeight_of_mem n hζ (by linarith) (by linarith), hr,
      turnRadius_of_le (by nlinarith [norm_nonneg v, sq_nonneg (v 2)]), mul_one]
  · refine turn_of_eq_zero 1 ?_
    rw [axisDist, turnRadius_of_abs_ge (by linarith [one_sub_le_abs hN h0]), mul_zero]

/-- After full turns of a standing foot the legs up to the height `1` are the same as before. -/
theorem turn_of_mem_lowerLegs (hζ : 0 < ζ) (hs : 2 * s ≤ N) {k : ℕ → ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 16) {p : Space} (hp : p ∈ lowerLegs s m k ε) :
    turn (N + 1 / 2) (turnHeight n ζ) turnRadius 1 p = p := by
  obtain ⟨h1, h2, M, hM, hp2⟩ := exists_of_mem_lowerLegs hε0 hp
  by_cases hN : M = N
  · subst hN
    refine turn_one_of_eq_int (m := n) ?_
    rw [turnHeight_of_mem n hζ (by linarith [hp2 hs]) (by linarith), axisDist,
      turnRadius_of_abs_le hM (h2.trans hε), mul_one]
  · refine turn_of_eq_zero 1 ?_
    rw [axisDist, turnRadius_of_abs_ge (by linarith [one_sub_le_abs hN hM]), mul_zero]

/-! ### The turn of the framed tangle -/

/-- The angle by which the tangle is turned, at a height in its box. -/
def boxAngle (n : ℤ) (ζ z : ℝ) : ℝ :=
  hump (ζ / 3) (2 * ζ / 3) z * (n * (2 * Real.pi))

/-- The angle of the turn at a height in the box of the tangle, which stands at the height `1`. -/
theorem two_pi_mul_turnHeight {z : ℝ} (hz : 0 ≤ z) :
    2 * Real.pi * turnHeight n ζ (z + 1) = boxAngle n ζ z := by
  have e : hump (1 + ζ / 3) (1 + 2 * ζ / 3) (z + 1) = hump (ζ / 3) (2 * ζ / 3) z := by
    simp only [hump]
    ring_nf
  rw [turnHeight, e, Real.smoothTransition.one_of_one_le (by linarith), boxAngle]
  ring

/-- The turn in the coordinates of the box of the tangle. -/
theorem turn_raise {p : Space} (hp : 0 ≤ p 2) :
    turn (N + 1 / 2) (turnHeight n ζ) turnRadius 1 (raise 1 p) =
      raise 1 !₂[(turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius (p 0, p 1, p 2)).1,
        (turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius (p 0, p 1, p 2)).2.1,
        (turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius (p 0, p 1, p 2)).2.2] := by
  have h2 : raise 1 p 2 = p 2 + 1 := by simp [raise]
  have hd : axisDist (N + 1 / 2) (raise 1 p) = axisDistBox (N + 1 / 2) (p 0, p 1, p 2) := by
    simp [axisDist, axisDistBox, raise]
  have ha : 2 * Real.pi * 1 * (turnHeight n ζ (raise 1 p 2) *
      turnRadius (axisDist (N + 1 / 2) (raise 1 p))) =
        turnAngle (N + 1 / 2) (boxAngle n ζ) turnRadius (p 0, p 1, p 2) := by
    rw [h2, hd, turnAngle, ← two_pi_mul_turnHeight n hp]
    ring
  rw [turn, ha]
  ext i
  fin_cases i
  · simp [turnBox, rotate, raise]
    ring
  · simp [turnBox, rotate, raise]
  · simp [turnBox, rotate, raise]

/-- The turn maps the box of the tangle to itself. -/
theorem turnBox_mem_box {φ : ℝ → ℝ} {x₀ w g : ℝ} (hx : 3 / 8 < x₀) (hw : x₀ + 3 / 8 < w)
    {p : ℝ × ℝ × ℝ} (hp : 0 < p.1 ∧ p.1 < w ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ g) :
    0 < (turnBox x₀ φ turnRadius p).1 ∧ (turnBox x₀ φ turnRadius p).1 < w ∧
      |(turnBox x₀ φ turnRadius p).2.1| < 1 ∧ 0 ≤ (turnBox x₀ φ turnRadius p).2.2 ∧
      (turnBox x₀ φ turnRadius p).2.2 ≤ g := by
  obtain h | h := le_or_gt ((3 / 8 : ℝ) ^ 2) (axisDistBox x₀ p)
  · rwa [turnBox_eq_of_turnAngle_eq (m := 0)]
    rw [turnAngle, turnRadius, hump_eq_zero (by norm_num) (le_trans (by norm_num) h)]
    simp
  · rw [← axisDistBox_turnBox (φ := φ) (β := turnRadius), axisDistBox] at h
    have h1 := abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h)
      (by norm_num)
    have h2 := abs_lt_of_sq_lt_sq (lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) h)
      (by norm_num)
    rw [abs_lt] at h1
    rw [turnBox_snd_snd]
    exact ⟨by linarith, by linarith, by linarith, hp.2.2.2⟩

/-- The image of a tangle under a map that carries it has the same end points. -/
theorem endsMatch_image {a c : ℕ} {T : TangleB a c}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : T.IsCarriedBy Φ) : T.EndsMatch h.image 1 := by
  have e : h.image.endPoint = T.endPoint := by
    funext ⟨i, b⟩
    cases b
    exacts [h.arc_zero i, h.arc_one i]
  refine ⟨fun e' => ?_, fun _ _ _ h' => ?_⟩
  · rw [IsTopEnd, e]
    rfl
  · rwa [e]

variable {a c : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c}

/-- The lower ends of a placed framed tangle lie over the middle parts of the feet. -/
theorem IsPlaced.abs_le_or_le_abs (hS : IsPlaced s t m k S) {x : ℝ} (hx : (x, 0, 0) ∈ S.carrier) :
    |x - (N + 1 / 2)| ≤ 3 / 16 ∨ 13 / 16 ≤ |x - (N + 1 / 2)| := by
  obtain ⟨-, -, M, hM, -⟩ := exists_of_mem_lowerLegs zero_le_one ((hS.bottom x).1 hx)
  have hM : |x - (M + 1 / 2)| ≤ 3 / 16 := hM
  by_cases hN : M = N
  · exact Or.inl (hN ▸ hM)
  · exact Or.inr (by linarith [one_sub_le_abs hN hM])

/-- **Full turns of a foot.**  Let the framed tangle `S` be placed above standing 1-handles.  For
every foot and every number `n` there is a framed tangle `S'` whose class is the twist `-n` of the
bundle of legs on this foot, followed by the class of `S`, such that the relative 2-handlebodies
built from `S` with thin bands are isotopic to relative 2-handlebodies built from `S'`. -/
theorem exists_turn (hS : IsPlaced s t m k S) (hw : 2 * ((s : ℝ) + m) ≤ S.width) {i : ℕ}
    (hi : i < m) (b : Bool) (n : ℤ) :
    ∃ (S' : FramedTangleB a c) (Lc cable Rc : List (ℝ × Bool)) (ζ ε₀ : ℝ), 0 < ε₀ ∧
      S.IsSpunCollar Lc cable Rc ((2 * (s + i) + b.toNat : ℕ) + 1 / 2) (3 / 8) (fun _ => 0) ζ ∧
      (∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ σ, (x, σ) ∈ Lc ++ cable ++ Rc) ∧
      S.botWord = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) ∧
      (∀ (w : List Bool) (f : FramedHom
          (Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd)) w),
        f.IsClassOf S → (FramedHom.stacking.comp
          (FramedHom.stacking.tensor (FramedHom.strands (Lc.map Prod.snd))
            (FramedHom.stacking.tensor (FramedHom.stacking.real
              (RibbonCat.twistWordAut (cable.map Prod.snd) ^ (-n)).hom)
              (FramedHom.strands (Rc.map Prod.snd)))) f).IsClassOf S') ∧
      ∀ (W : Handlebody s t) (ε : ℝ), W.IsBuiltFrom m k S → IsThin ε S → ε ≤ ε₀ →
        W.trace = (W.region.outside : Set Space) ∩
          (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε) →
        ∃ W', W.IsIsotopic W' ∧ W'.IsBuiltFrom m k S' := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (s + i) + b.toNat := ⟨_, rfl⟩
  rw [← hN]
  have hNs : 2 * s ≤ N := by omega
  have hNm : (N : ℝ) + 1 ≤ 2 * (s + m) := by
    have : N + 1 ≤ 2 * (s + m) := by cases b <;> simp at hN <;> omega
    exact_mod_cast this
  obtain ⟨Lc, cable, Rc, ζ, hζ, hζh, hcol, hmem, hword⟩ := exists_isSpunCollar S
    hS.hasVerticalEnds hS.hasBlackboardEnds (x₀ := N + 1 / 2) (R := 3 / 8) (by norm_num)
    fun x hx => by
      obtain h | h := hS.abs_le_or_le_abs N hx
      · exact (h.trans_lt (by norm_num)).ne
      · exact (lt_of_lt_of_le (by norm_num) h).ne'
  have hx0 : (3 / 8 : ℝ) < N + 1 / 2 := by
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    linarith
  have hxw : (N : ℝ) + 1 / 2 + 3 / 8 < S.width := by linarith
  have hφ : ContDiff ℝ ∞ (boxAngle n ζ) := contDiff_hump.mul contDiff_const
  have hβ : ContDiff ℝ ∞ turnRadius := contDiff_hump
  have hφ0 : ∀ z ≤ ζ / 3, boxAngle n ζ z = n * (2 * Real.pi) := fun z hz => by
    rw [boxAngle, hump_eq_one (by linarith) hz, one_mul]
  have hφ1 : ∀ z, 2 * ζ / 3 ≤ z → boxAngle n ζ z = 0 := fun z hz => by
    rw [boxAngle, hump_eq_zero (by linarith) hz, zero_mul]
  have hβ0 : ∀ r, (3 / 8 : ℝ) ^ 2 ≤ r → turnRadius r = 0 := fun r hr =>
    hump_eq_zero (by norm_num) (le_trans (by norm_num) hr)
  have hcab : ∀ b ∈ cable, |b.1 - (N + 1 / 2)| ≤ 3 / 16 := fun b hb => by
    refine (hS.abs_le_or_le_abs N ((hmem b.1).2 ⟨b.2, ?_⟩)).resolve_right fun h => ?_
    · simp [hb]
    · linarith [hcol.cable_mem b hb]
  have hβ1 : ∀ b ∈ cable, turnRadius ((b.1 - (N + 1 / 2)) ^ 2) = 1 := fun b hb => by
    simpa using turnRadius_of_abs_le (hcab b hb) (y := 0) (by norm_num)
  have hc : S.IsCarriedBy (turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius)
      (turnFrame (N + 1 / 2) (boxAngle n ζ) turnRadius) :=
    isCarriedBy_turnBox hcol (by norm_num) (by norm_num) hx0 hxw (ζ₀ := 2 * ζ / 3) (by linarith)
      hζ hζh hφ hβ (hφ0 0 (by linarith)) hφ1 hβ1 hβ0
  have hv1 := hS.hasVerticalEnds.isVerticalAt (Or.inr rfl)
  have hf1 := hS.hasBlackboardEnds.isFlatAt (Or.inr rfl)
  have hS' : IsPlaced s t m k hc.image := hS.image hc
    (isVerticalAt_image hcol (by norm_num) hζ (ε := ζ / 3) (by linarith) hφ hβ hφ0 hβ1 hβ0 hc)
    (isVerticalAt_height_image (ζ₀ := 2 * ζ / 3) (by linarith) hφ1 hc hv1 hf1)
  obtain ⟨M, hM⟩ := S.isCompact_framing.exists_bound_of_continuousOn
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.2) (by fun_prop)
  have hM0 : 0 < |M| + 1 := by positivity
  refine ⟨hc.image, Lc, cable, Rc, ζ, min (1 / 16) (ζ / (3 * (|M| + 1))),
    lt_min (by norm_num) (by positivity), hcol, hmem, hword, fun w f hf => ?_,
    fun W ε hW hε hε₀ htr => ?_⟩
  · have hf' := FramedHom.isClassOf_mk hc.image
      ⟨(endsMatch_image hc.toTangleB).botWord_eq.symm.trans hf.1.1,
        (endsMatch_image hc.toTangleB).topWord_eq.symm.trans hf.1.2⟩
    rwa [← eq_comp_of_turnBox hcol (by norm_num) (by norm_num) hx0 hxw (ε := ζ / 3) (by linarith)
      (ζ₀ := 2 * ζ / 3) (by linarith) (by linarith) hζh hφ hβ hφ0 hφ1 hβ1 hβ0 hc hv1 hf1 hf hf']
  have hε1 : ε ≤ 1 / 16 := hε₀.trans (min_le_left _ _)
  have hε2 : ε * (|M| + 1) ≤ ζ / 3 := by
    have := hε₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  -- the angle is constant on the segments of the ribbon
  have hang : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε →
      turnAngle (N + 1 / 2) (boxAngle n ζ) turnRadius (q.1 + r • q.2) =
        turnAngle (N + 1 / 2) (boxAngle n ζ) turnRadius q.1 := by
    intro q hq r hr
    obtain hz | hz := le_or_gt q.1.2.2 ζ
    · obtain ⟨v, hv⟩ := (exists_mem_framing_iff S).1 ⟨q.2, hq⟩
      obtain ⟨b, hb, k', -, e⟩ := cases_of_mem_orientedCarrier hcol hv hz
      have e1 : q.1 = (b.1, 0, q.1.2.2) := congrArg Prod.fst e
      have e2 : q.1 + r • q.2 = (b.1, -r, q.1.2.2) := by
        rw [snd_eq_of_mem_framing hcol hq hz, e1]
        simp
      have hr' : |-r| ≤ 1 / 16 := by rw [abs_neg]; exact hr.trans hε1
      rw [e2, e1, turnAngle, turnAngle, axisDistBox, axisDistBox]
      obtain h | h := hS.abs_le_or_le_abs N
        ((hmem b.1).2 ⟨b.2, hb⟩)
      · rw [turnRadius_of_abs_le h hr', turnRadius_of_abs_le h (by norm_num)]
      · rw [turnRadius_of_abs_ge (by linarith), turnRadius_of_abs_ge (by linarith)]
    · have h1 : |r * q.2.2.2| ≤ ζ / 3 := by
        rw [abs_mul]
        have h2 : |q.2.2.2| ≤ |M| + 1 := (hM q hq).trans (by linarith [le_abs_self M])
        exact (mul_le_mul hr h2 (abs_nonneg _) hε.pos.le).trans hε2
      have h2 := (abs_le.1 h1).1
      have h3 : 2 * ζ / 3 ≤ (q.1 + r • q.2).2.2 := by
        show 2 * ζ / 3 ≤ q.1.2.2 + r * q.2.2.2
        linarith
      rw [turnAngle, turnAngle, hφ1 _ h3, hφ1 q.1.2.2 (by linarith), zero_mul, zero_mul]
  have hlin : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε →
      turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius (q.1 + r • q.2) =
        turnBox (N + 1 / 2) (boxAngle n ζ) turnRadius q.1 +
          r • turnFrame (N + 1 / 2) (boxAngle n ζ) turnRadius q :=
    fun q hq r hr => turnBox_add_smul (hang q hq r hr)
  have hthin : IsThin ε hc.image := hε.image hc injective_turnBox (injective_fderiv_turnBox hφ hβ)
    hlin fun p hp => turnBox_mem_box hx0 hxw hp
  have hhW : W.height = S.height + 2 := hW.height_eq
  have hribbon : turn (N + 1 / 2) (turnHeight n ζ) turnRadius 1 '' (raise 1 '' ribbon ε S) =
      raise 1 '' ribbon ε hc.image := by
    ext p
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [turn_raise n N (hε.mem_box p hp).2.2.2.1]
      exact mem_image_of_mem _ ((mem_ribbon_image_iff hc hlin).2 ⟨p, hp, rfl⟩)
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨p', hp', e⟩ := (mem_ribbon_image_iff hc hlin).1 hp
      refine ⟨_, mem_image_of_mem _ hp', ?_⟩
      rw [turn_raise n N (hε.mem_box p' hp').2.2.2.1, ← e]
      congr 1
      ext i
      fin_cases i <;> rfl
  have hup : ∀ p ∈ upperLegs t W.height ε,
      turn (N + 1 / 2) (turnHeight n ζ) turnRadius 1 p = p := fun p hp => by
    refine turn_of_eq_zero 1 ?_
    rw [turnHeight_of_ge n hζ (by linarith [hp.1]), zero_mul]
  obtain ⟨W', h1, h2, -⟩ := hW.exists_isIsotopic htr
    (isFaceIsotopy_turnFoot n N hζ (by linarith) hNs)
    (fun φ hφ b v hv => by
      rw [hW.handles_eq] at hφ
      obtain ⟨j, -, rfl⟩ := hφ
      exact turn_standardFoot n N hζ _ b hv)
    (fun p hp => turn_of_mem_lowerLegs n N hζ hNs hε.pos.le hε1 hp) hup hS' rfl hthin hribbon
  exact ⟨W', h1, h2⟩

end FurtherNotions.RelativeHandlebody

end

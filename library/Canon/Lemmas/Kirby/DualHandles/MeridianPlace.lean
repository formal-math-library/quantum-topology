/-
The nested squares of an end position and the circles they are rounded to.
-/
import Canon.Lemmas.Kirby.DualHandles.MeridianCircle
import Canon.Lemmas.Kirby.DualHandles.RoundConcentric
import Canon.Lemmas.Kirby.DualHandles.StrandPaths

/-!
# The places of the meridians

`squarePlace` carries the inscribed square to a square of the plane `y = 0` around the circle, in
either direction.  It carries the blends and arcs of the rounding to nested curves that meet the
plane `z = 0` away from the dotted circle.  The limit circles are moved to circles over points
outside the unit disc of the chart by circles that stay nested.

## Main definitions

* `Kirby.DualHandles.squarePlace`, `Kirby.DualHandles.IsMeridPlace`,
  `Kirby.DualHandles.crossing`.

## Main results

* `Kirby.DualHandles.map_meridianSquare`, `Knot.Realises.map_component`.
* `Kirby.DualHandles.squarePlace_blendPt_inj`, `Kirby.DualHandles.squarePlace_arcPt_inj`,
  `Kirby.DualHandles.movingCircle_inj`: different places are disjoint.
-/

open PolyLink Real
open scoped InnerProductSpace

noncomputable section

namespace Kirby.DualHandles

/-- Half the side of the `k`-th square. -/
def squareSize (k : ℕ) : ℝ := (600 + 20 * k) / 1000

/-- The sign of the vertical coordinate in a place. -/
def placeSign (rev : Bool) : ℝ := if rev then 1 else -1

/-- The map of the inscribed square onto the `k`-th square around the circle. -/
def squarePlace (k : ℕ) (rev : Bool) (X : R3) : R3 :=
  !₂[6 / 5 + squareSize k * (X 1 - X 0), X 2, placeSign rev * squareSize k * (X 0 + X 1)]

@[simp] theorem squarePlace_zero (k : ℕ) (rev : Bool) (X : R3) :
    squarePlace k rev X 0 = 6 / 5 + squareSize k * (X 1 - X 0) := by simp [squarePlace]

@[simp] theorem squarePlace_one (k : ℕ) (rev : Bool) (X : R3) :
    squarePlace k rev X 1 = X 2 := by simp [squarePlace]

@[simp] theorem squarePlace_two (k : ℕ) (rev : Bool) (X : R3) :
    squarePlace k rev X 2 = placeSign rev * squareSize k * (X 0 + X 1) := by simp [squarePlace]

/-- The inverse of a place. -/
def squareUnplace (k : ℕ) (rev : Bool) (Y : R3) : R3 :=
  !₂[(placeSign rev * Y 2 - (Y 0 - 6 / 5)) / (2 * squareSize k),
    (placeSign rev * Y 2 + (Y 0 - 6 / 5)) / (2 * squareSize k), Y 1]

/-- The size is positive. -/
theorem squareSize_pos (k : ℕ) : 0 < squareSize k := by
  unfold squareSize
  positivity

/-- The sizes of the three levels. -/
theorem squareSize_mem {k : ℕ} (hk : k ≤ 2) : squareSize k ∈ Set.Icc (3 / 5 : ℝ) (16 / 25) := by
  have : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  constructor <;> simp only [squareSize] <;> linarith [Nat.cast_nonneg (α := ℝ) k]

/-- The sign squares to one. -/
theorem placeSign_mul_self (rev : Bool) : placeSign rev * placeSign rev = 1 := by
  cases rev <;> simp [placeSign]

/-- The inverse undoes the place. -/
theorem squareUnplace_squarePlace (k : ℕ) (rev : Bool) (X : R3) :
    squareUnplace k rev (squarePlace k rev X) = X := by
  have hs := (squareSize_pos k).ne'
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp only [squareUnplace, squarePlace_zero, squarePlace_one,
    squarePlace_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    rw [← mul_assoc, ← mul_assoc, placeSign_mul_self, one_mul] <;> field_simp <;> ring

/-- The place undoes the inverse. -/
theorem squarePlace_squareUnplace (k : ℕ) (rev : Bool) (Y : R3) :
    squarePlace k rev (squareUnplace k rev Y) = Y := by
  have hs := (squareSize_pos k).ne'
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp only [squareUnplace, squarePlace_zero, squarePlace_one,
    squarePlace_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (cases rev <;> simp only [placeSign, if_true, if_false, Bool.false_eq_true] <;>
      field_simp <;> ring)

/-- A place is affine. -/
theorem squarePlace_combine (k : ℕ) (rev : Bool) (a : ℝ) (X Y : R3) :
    squarePlace k rev ((1 - a) • X + a • Y) =
      (1 - a) • squarePlace k rev X + a • squarePlace k rev Y := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp <;> ring

/-- The inverse is affine. -/
theorem squareUnplace_add_smul (k : ℕ) (rev : Bool) (c : ℝ) (X Y : R3) :
    squareUnplace k rev (X + c • (Y - X)) =
      squareUnplace k rev X + c • (squareUnplace k rev Y - squareUnplace k rev X) := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [squareUnplace] <;> ring

/-- A place keeps advancing in some direction. -/
theorem locDir_squarePlace {G : ℝ → R3} {δ : ℝ} (h : Knot.LocDir G δ) (k : ℕ) (rev : Bool) :
    Knot.LocDir (fun t => squarePlace k rev (G t)) δ := fun s => by
  obtain ⟨w, m, hm, hmono⟩ := h s
  have hs := (squareSize_pos k).ne'
  refine ⟨!₂[(w 1 - w 0) / (2 * squareSize k), w 2,
    placeSign rev * (w 0 + w 1) / (2 * squareSize k)], m, hm, fun x y hx hxy hy => ?_⟩
  have := hmono x y hx hxy hy
  refine this.trans (le_of_eq ?_)
  cases rev <;>
    simp [PiLp.inner_apply, Fin.sum_univ_three, squarePlace, placeSign] <;> field_simp <;> ring

/-- The square of an end position is a place of the inscribed square. -/
theorem map_meridianSquare (k : ℕ) (rev : Bool) :
    (meridianSquare k rev).map intPoint =
      [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)].map (squarePlace k rev) := by
  have h3c : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, cos_add_pi_div_two]; simp
  have h3s : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, sin_add_pi_div_two]; simp
  cases rev <;> simp only [meridianSquare, if_true, if_false, Bool.false_eq_true,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.cons.injEq, and_true] <;>
  (refine ⟨?_, ?_, ?_, ?_⟩ <;> refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [intPoint, squareSize, placeSign, h3c, h3s] <;> ring)

/-! ### Bounds -/

/-- A point of the plane `y = 0` in the box that meets `z = 0` away from the dotted circle. -/
structure IsMeridPlace (Y : R3) : Prop where
  /-- The point is in the plane. -/
  plane : Y 1 = 0
  /-- The point is in the box. -/
  left : 23 / 50 ≤ Y 0
  /-- The point is in the box. -/
  right : Y 0 ≤ 2
  /-- The point is in the box. -/
  high : |Y 2| ≤ 3 / 4
  /-- The crossings of the plane `z = 0`. -/
  cross : Y 2 = 0 → Y 0 ≤ 3 / 5 ∨ 3 / 2 ≤ Y 0

/-- A planar point with bounded diagonal coordinates goes into a place. -/
theorem isMeridPlace_squarePlace {k : ℕ} (hk : k ≤ 2) (rev : Bool) {X : R3} (hz : X 2 = 0)
    (h1 : |X 0 + X 1| ≤ 142 / 125) (h2 : |X 1 - X 0| ≤ 142 / 125)
    (h3 : X 0 + X 1 = 0 → 1 ≤ |X 1 - X 0|) : IsMeridPlace (squarePlace k rev X) := by
  obtain ⟨hs, hs'⟩ := squareSize_mem hk
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  refine ⟨by simpa using hz, ?_, ?_, ?_, fun h0 => ?_⟩
  · simp only [squarePlace_zero]
    nlinarith
  · simp only [squarePlace_zero]
    nlinarith
  · rw [squarePlace_two, abs_mul, abs_mul, abs_of_pos (squareSize_pos k),
      show |placeSign rev| = 1 by cases rev <;> simp [placeSign], one_mul]
    nlinarith [mul_le_mul hs' h1 (abs_nonneg _) (by norm_num)]
  · have hsum : X 0 + X 1 = 0 := by
      rw [squarePlace_two] at h0
      exact (mul_eq_zero.1 h0).resolve_left
        (mul_ne_zero (by cases rev <;> norm_num [placeSign]) (squareSize_pos k).ne')
    simp only [squarePlace_zero]
    rcases le_abs.1 (h3 hsum) with h | h
    · right; nlinarith
    · left; nlinarith

/-! ### Disjointness -/

/-- Exchanging the coordinates with a change of signs reverses the blend. -/
theorem exists_blendPt_mirror (a φ : ℝ) :
    ∃ ψ, blendPt a ψ 0 = -blendPt a φ 1 ∧ blendPt a ψ 1 = -blendPt a φ 0 := by
  obtain ⟨l, u, hu, rfl⟩ := exists_eq_quarter φ
  have hu' := Set.Ico_subset_Icc_self hu
  refine ⟨((-l - 2 : ℤ) : ℝ) * (π / 2) + (1 - u) * (π / 2), ?_⟩
  rw [blendPt_quarter a l hu', blendPt_quarter a _ ⟨by linarith [hu'.2], by linarith [hu'.1]⟩]
  have e1 : blendFst a (1 - u) = blendSnd a u := by
    simp only [blendFst, blendSnd, show (1 - u) * (π / 2) = π / 2 - u * (π / 2) by ring,
      cos_pi_div_two_sub]
    ring
  have e2 : blendSnd a (1 - u) = blendFst a u := by
    simp only [blendFst, blendSnd, show (1 - u) * (π / 2) = π / 2 - u * (π / 2) by ring,
      sin_pi_div_two_sub]
  rw [e1, e2, show ((-l - 2 : ℤ) : ℝ) * (π / 2) = -((l : ℝ) * (π / 2)) - π by push_cast; ring]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circlePt_zero, circlePt_one,
    cos_add_pi_div_two, sin_add_pi_div_two, cos_sub_pi, sin_sub_pi, cos_neg, sin_neg]
  constructor <;> ring

/-- **Blends in different places are disjoint.** -/
theorem squarePlace_blendPt_inj {k l : ℕ} {rev rev' : Bool} {a φ ψ : ℝ} (ha : a ∈ Set.Icc 0 1)
    (h : squarePlace k rev (blendPt a φ) = squarePlace l rev' (blendPt a ψ)) :
    squareSize k = squareSize l ∧ (rev = rev' → ∃ m : ℤ, φ = ψ + m * (2 * π)) := by
  have hs := squareSize_pos k
  have h0 := congrArg (fun p : R3 => p 0) h
  have h2 := congrArg (fun p : R3 => p 2) h
  simp only [squarePlace_zero, squarePlace_two] at h0 h2
  obtain ⟨χ, hχ0, hχ1, hχ⟩ : ∃ χ,
      squareSize k * (blendPt a φ 1 - blendPt a φ 0) =
        squareSize l * (blendPt a χ 1 - blendPt a χ 0) ∧
      squareSize k * (blendPt a φ 0 + blendPt a φ 1) =
        squareSize l * (blendPt a χ 0 + blendPt a χ 1) ∧ (rev = rev' → χ = ψ) := by
    rcases eq_or_ne rev rev' with rfl | hne
    · refine ⟨ψ, by linarith, ?_, fun _ => rfl⟩
      cases rev <;> simp only [placeSign, if_true, if_false, Bool.false_eq_true] at h2 <;> linarith
    · obtain ⟨χ, e0, e1⟩ := exists_blendPt_mirror a ψ
      refine ⟨χ, by rw [e0, e1]; linear_combination h0, ?_, fun e => absurd e hne⟩
      rw [e0, e1]
      cases rev <;> cases rev' <;>
        simp only [placeSign, if_true, if_false, Bool.false_eq_true, ne_eq, not_true_eq_false,
          Bool.true_eq_false, not_false_eq_true] at h2 hne <;> linarith
  have hz : ∀ t, blendPt a t 2 = 0 := fun t => by simp [blendPt, squarePt, edgePt]
  have e : blendPt a φ = (squareSize l / squareSize k) • blendPt a χ := by
    have f0 : squareSize k * blendPt a φ 0 = squareSize l * blendPt a χ 0 := by linarith
    have f1 : squareSize k * blendPt a φ 1 = squareSize l * blendPt a χ 1 := by linarith
    refine PolyLink.ext3 ?_ ?_ ?_ <;> simp only [PiLp.smul_apply, smul_eq_mul, hz, mul_zero] <;>
      rw [div_mul_eq_mul_div, eq_div_iff hs.ne'] <;> linarith
  obtain ⟨m, rfl⟩ := exists_eq_add_of_blendPt_eq_smul ha (div_pos (squareSize_pos l) hs) e
  refine ⟨?_, fun hr => ⟨m, by rw [hχ hr]⟩⟩
  obtain ⟨j, u, hu, rfl⟩ := exists_eq_quarter χ
  have hper : blendPt a (j * (π / 2) + u * (π / 2) + m * (2 * π)) =
      blendPt a (j * (π / 2) + u * (π / 2)) := by
    rw [show (j : ℝ) * (π / 2) + u * (π / 2) + m * (2 * π) =
        ((j + 4 * m : ℤ) : ℝ) * (π / 2) + u * (π / 2) by push_cast; ring,
      blendPt_quarter a _ (Set.Ico_subset_Icc_self hu),
      blendPt_quarter a _ (Set.Ico_subset_Icc_self hu),
      show ((j + 4 * m : ℤ) : ℝ) * (π / 2) = (j : ℝ) * (π / 2) + m * (2 * π) by push_cast; ring,
      show (j : ℝ) * (π / 2) + m * (2 * π) + π / 2 = j * (π / 2) + π / 2 + m * (2 * π) by ring]
    simp [circlePt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [hper] at e
  have hne : blendPt a (j * (π / 2) + u * (π / 2)) ≠ 0 := fun h' => by
    obtain ⟨p, hp⟩ := exists_eq_add_of_blendPt_eq_smul ha (φ := j * (π / 2) + u * (π / 2) + π)
      (ψ := j * (π / 2) + u * (π / 2)) one_pos (by
        rw [h', smul_zero, show (j : ℝ) * (π / 2) + u * (π / 2) + π =
          ((j + 2 : ℤ) : ℝ) * (π / 2) + u * (π / 2) by push_cast; ring,
          blendPt_quarter a _ (Set.Ico_subset_Icc_self hu)]
        rw [blendPt_quarter a _ (Set.Ico_subset_Icc_self hu)] at h'
        rw [show ((j + 2 : ℤ) : ℝ) * (π / 2) = (j : ℝ) * (π / 2) + π by push_cast; ring,
          show (j : ℝ) * (π / 2) + π + π / 2 = j * (π / 2) + π / 2 + π by ring,
          show ∀ t, circlePt (t + π) = -circlePt t from fun t => PolyLink.ext3 (by simp) (by simp)
            (by simp), show ∀ t, circlePt (t + π) = -circlePt t from fun t =>
              PolyLink.ext3 (by simp) (by simp) (by simp), smul_neg, smul_neg, ← neg_add, h',
          neg_zero])
    have : (2 * (p : ℝ) - 1) * π = 0 := by linear_combination -hp
    have : ((2 * p - 1 : ℤ) : ℝ) = 0 := by
      push_cast
      exact (mul_eq_zero.1 this).resolve_right pi_ne_zero
    have := Int.cast_eq_zero.1 this
    omega
  have := smul_left_injective ℝ hne (e.symm.trans (one_smul ℝ _).symm)
  field_simp at this
  exact this.symm

/-- **Arcs in different places are disjoint.** -/
theorem squarePlace_arcPt_inj {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2) {rev rev' : Bool}
    {a φ φ' ψ ψ' : ℝ} (ha : a ∈ Set.Icc 0 1) (hφ : |φ' - φ| ≤ 1 / 40) (hψ : |ψ' - ψ| ≤ 1 / 40)
    (h : squarePlace k rev (arcPt a φ φ') = squarePlace l rev' (arcPt a ψ ψ')) : k = l := by
  obtain ⟨p1, p2⟩ := sq_arcPt_mem ha hφ
  obtain ⟨r1, r2⟩ := sq_arcPt_mem ha hψ
  have h0 := congrArg (fun p : R3 => p 0) h
  have h2 := congrArg (fun p : R3 => p 2) h
  simp only [squarePlace_zero, squarePlace_two] at h0 h2
  have h0' : squareSize k * (arcPt a φ φ' 1 - arcPt a φ φ' 0) =
      squareSize l * (arcPt a ψ ψ' 1 - arcPt a ψ ψ' 0) := by linarith
  have e : squareSize k ^ 2 * (arcPt a φ φ' 0 ^ 2 + arcPt a φ φ' 1 ^ 2) =
      squareSize l ^ 2 * (arcPt a ψ ψ' 0 ^ 2 + arcPt a ψ ψ' 1 ^ 2) := by
    have e0 := congrArg (fun x : ℝ => x * x) h0'
    have e2 := congrArg (fun x : ℝ => x * x) h2
    simp only at e0 e2
    have s1 := placeSign_mul_self rev
    have s2 := placeSign_mul_self rev'
    linear_combination e0 / 2 + e2 / 2 -
      (squareSize k ^ 2 * (arcPt a φ φ' 0 + arcPt a φ φ' 1) ^ 2 / 2) * s1 +
      (squareSize l ^ 2 * (arcPt a ψ ψ' 0 + arcPt a ψ ψ' 1) ^ 2 / 2) * s2
  have m1 := mul_le_mul_of_nonneg_left p1 (sq_nonneg (squareSize k))
  have m2 := mul_le_mul_of_nonneg_left p2 (sq_nonneg (squareSize k))
  have m3 := mul_le_mul_of_nonneg_left r1 (sq_nonneg (squareSize l))
  have m4 := mul_le_mul_of_nonneg_left r2 (sq_nonneg (squareSize l))
  simp only [squareSize] at e m1 m2 m3 m4
  interval_cases k <;> interval_cases l <;> norm_num at e m1 m2 m3 m4 ⊢ <;> linarith

/-- The crossing inside of the circle that replaces the `k`-th square. -/
def crossing (k : ℕ) : ℝ := 14 / 25 - k / 100

/-- The radius of the rounded `k`-th square. -/
def placeRadius (k : ℕ) : ℝ := 4 / 5 * √2 * squareSize k

/-- The centre during the move, by the weight `u`. -/
def movingCentre (k : ℕ) (u : ℝ) : ℝ :=
  (1 - u) * (6 / 5) + u * ((1 + crossing k ^ 2) / (2 * crossing k))

/-- The radius during the move, by the weight `u`. -/
def movingRadius (k : ℕ) (u : ℝ) : ℝ :=
  (1 - u) * placeRadius k + u * ((1 - crossing k ^ 2) / (2 * crossing k))

/-- The Möbius parameter of the final circle. -/
def crossingShift (k : ℕ) : ℝ := (1 - crossing k ^ 2) / (1 + crossing k ^ 2)

/-- Bounds for the rounded radii. -/
theorem placeRadius_mem (k : ℕ) :
    placeRadius k ∈ Set.Icc (4 / 5 * (141 / 100) * squareSize k)
      (4 / 5 * (283 / 200) * squareSize k) := by
  have h1 : (141 / 100 : ℝ) ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h2 : √2 ≤ (283 / 200 : ℝ) := (sqrt_le_left (by norm_num)).2 (by norm_num)
  have := (squareSize_pos k).le
  constructor <;> simp only [placeRadius] <;> gcongr

/-- The circles during the move are in their places. -/
theorem isMeridPlace_moving {k : ℕ} (hk : k ≤ 2) {u : ℝ} (hu : u ∈ Set.Icc 0 1) {r : ℝ}
    (hr : |r| < 1) (s : ℝ) :
    0 < movingRadius k u ∧ IsMeridPlace (meridPt (movingCentre k u) (movingRadius k u) r s) := by
  obtain ⟨hρ1, hρ2⟩ := placeRadius_mem k
  have a1 := mul_le_mul_of_nonneg_left hρ1 (sub_nonneg.2 hu.2)
  have a2 := mul_le_mul_of_nonneg_left hρ2 (sub_nonneg.2 hu.2)
  simp only [squareSize] at a1 a2
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ :
      0 < movingRadius k u ∧ 23 / 50 ≤ movingCentre k u - movingRadius k u ∧
        movingCentre k u + movingRadius k u ≤ 2 ∧ movingRadius k u ≤ 3 / 4 ∧
        movingCentre k u - movingRadius k u ≤ 3 / 5 ∧
        3 / 2 ≤ movingCentre k u + movingRadius k u := by
    simp only [movingRadius, movingCentre, crossing] at *
    interval_cases k <;> norm_num at a1 a2 ⊢ <;>
      exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2], by linarith [hu.1, hu.2],
        by linarith [hu.1, hu.2], by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  refine ⟨hc1, ?_⟩
  have e := sq_meridPt (c := movingCentre k u) (R := movingRadius k u) hr s
  set x := meridPt (movingCentre k u) (movingRadius k u) r s 0
  set z := meridPt (movingCentre k u) (movingRadius k u) r s 2
  have hx : |x - movingCentre k u| ≤ movingRadius k u := by
    refine abs_le_of_sq_le_sq ?_ hc1.le
    linarith [sq_nonneg z]
  have hz : |z| ≤ movingRadius k u := by
    refine abs_le_of_sq_le_sq ?_ hc1.le
    linarith [sq_nonneg (x - movingCentre k u)]
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  refine ⟨meridPt_one _ _ _ _, by linarith, by linarith, by linarith, fun h0 => ?_⟩
  rw [show z = 0 from h0, zero_pow two_ne_zero, add_zero] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with h | h
  · right; linarith
  · left; linarith

/-- **The circles during the move are disjoint.** -/
theorem movingCircle_inj {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    {r r' s s' : ℝ} (hr : |r| < 1) (hr' : |r'| < 1)
    (h : meridPt (movingCentre k u) (movingRadius k u) r s =
      meridPt (movingCentre l u) (movingRadius l u) r' s') : k = l := by
  have e := sq_meridPt (c := movingCentre k u) (R := movingRadius k u) hr s
  have e' := sq_meridPt (c := movingCentre l u) (R := movingRadius l u) hr' s'
  rw [← h] at e'
  set x := meridPt (movingCentre k u) (movingRadius k u) r s 0
  set z := meridPt (movingCentre k u) (movingRadius k u) r s 2
  obtain ⟨hR, -⟩ := isMeridPlace_moving hk hu hr s
  obtain ⟨hR', -⟩ := isMeridPlace_moving hl hu hr' s'
  by_contra hne
  -- the centres are closer than the radii
  have hd : |movingCentre k u - movingCentre l u| < |movingRadius k u - movingRadius l u| := by
    have g1 : (141 / 100 : ℝ) ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    have g2 := mul_le_mul_of_nonneg_left g1 (sub_nonneg.2 hu.2)
    simp only [movingCentre, movingRadius, placeRadius, squareSize, crossing]
    rw [lt_abs]
    interval_cases k <;> interval_cases l <;>
      first
        | exact absurd rfl hne
        | (left; norm_num; rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
        | (right; norm_num; rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hx : |x - movingCentre k u| ≤ movingRadius k u := by
    refine abs_le_of_sq_le_sq ?_ hR.le
    linarith [sq_nonneg z]
  have hx' : |x - movingCentre l u| ≤ movingRadius l u := by
    refine abs_le_of_sq_le_sq ?_ hR'.le
    linarith [sq_nonneg z]
  set D := |movingCentre k u - movingCentre l u|
  have key : |(movingRadius k u) ^ 2 - (movingRadius l u) ^ 2| ≤
      D * (movingRadius k u + movingRadius l u) := by
    rw [show movingRadius k u ^ 2 - movingRadius l u ^ 2 =
      (movingCentre l u - movingCentre k u) *
        ((x - movingCentre k u) + (x - movingCentre l u)) by linear_combination e' - e, abs_mul,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hx')) (abs_nonneg _)
  rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hR hR'), mul_comm] at key
  exact (le_of_mul_le_mul_right key (add_pos hR hR')).not_gt hd

end Kirby.DualHandles

namespace Knot.Realises

/-- An affine change of one component alone is realised by the changed path. -/
theorem map_component {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}
    (h : Realises P B γ q) (i : Fin n) {S : R3 → R3} (hS : Function.Injective S)
    (haff : ∀ (c : ℝ) X Y, S (X + c • (Y - X)) = S X + c • (S Y - S X)) :
    Realises (fun _ : Fin 1 => (P i).map S) (fun _ => B i) γ (fun _ t => S (q i t)) where
  lt_pi := h.lt_pi
  breaks _ := h.breaks i
  pl _ := ⟨(h.pl i).1, fun a b hab hfree x hx => by
    simp only [(h.pl i).2 a b hab hfree x hx, haff]⟩
  periodic _ t := congrArg S (h.periodic i t)
  edge_mem _ e he := by
    rw [edgeList, ← List.map_rotate, List.zip_map, List.mem_map] at he
    obtain ⟨f, hf, rfl⟩ := he
    obtain ⟨a, b, hg, ha, hb⟩ := h.edge_mem i f hf
    exact ⟨a, b, hg, by rw [ha]; rfl, by rw [hb]; rfl⟩
  mem_edge _ a b hg := by
    rw [edgeList, ← List.map_rotate, List.zip_map, List.mem_map]
    exact ⟨_, h.mem_edge i a b hg, rfl⟩
  inj_breaks _ a b ha hb e := h.inj_breaks i a b ha hb (hS e)

end Knot.Realises

end

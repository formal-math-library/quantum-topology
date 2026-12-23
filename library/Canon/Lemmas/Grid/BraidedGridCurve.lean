/-
Grid links that wind around a vertical axis.
-/
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.NearGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Grid links winding around an axis

The link of a planar grid diagram is made of horizontal and vertical segments and is vertical
above the centres of the decorated squares.  If every segment of a component runs
counterclockwise around a point `(a, b)` of the plane, a small turn of the component about the
vertical axis through this point, by an angle that oscillates along the curve, makes it wind
around the axis with positive angular velocity, and keeps it near grid position.

## Main definitions and results

* `Grid.Diagram.turned`: a curve whose point at the time `t` is turned by the angle `δ t`
  about a vertical axis.
* `Grid.Diagram.exists_isNearGridCurve_braided`: a curve in grid position whose segments run
  counterclockwise around an axis can be moved to a curve near grid position with positive
  angular velocity around the axis.
-/

open scoped Manifold ContDiff
open Real

namespace Grid

namespace Diagram

/-! ### Small turns of a point of the plane -/

/-- A bound `C * ε < R` holds for all small positive `ε`. -/
theorem exists_pos_forall_mul_lt {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → C * ε < R := by
  refine ⟨R / (C + 1), by positivity, fun ε _ hle => ?_⟩
  have h1 : C * ε ≤ C * (R / (C + 1)) := mul_le_mul_of_nonneg_left hle hC
  have h2 : C * (R / (C + 1)) < R := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Turning a point of the plane by a small angle `δ` moves each of its coordinates by at most
`2 B |δ|`, if both coordinates are at most `B` in absolute value. -/
theorem abs_turn_sub_le {X Y B δ : ℝ} (hX : |X| ≤ B) (hY : |Y| ≤ B) (hδ : |δ| ≤ 1) :
    |X * cos δ - Y * sin δ - X| ≤ 2 * B * |δ| ∧ |X * sin δ + Y * cos δ - Y| ≤ 2 * B * |δ| := by
  have hs : |sin δ| ≤ |δ| := Real.abs_sin_le_abs
  have hB : 0 ≤ B := (abs_nonneg X).trans hX
  have hc : |cos δ - 1| ≤ |δ| / 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h2 := Real.cos_le_one δ
    have h3 : δ ^ 2 ≤ |δ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg δ]
    rw [abs_le]
    constructor <;> linarith
  constructor
  · calc |X * cos δ - Y * sin δ - X| = |X * (cos δ - 1) - Y * sin δ| := by ring_nf
      _ ≤ |X * (cos δ - 1)| + |Y * sin δ| := abs_sub _ _
      _ = |X| * |cos δ - 1| + |Y| * |sin δ| := by rw [abs_mul, abs_mul]
      _ ≤ B * (|δ| / 2) + B * |δ| := by gcongr
      _ ≤ 2 * B * |δ| := by nlinarith [abs_nonneg δ]
  · calc |X * sin δ + Y * cos δ - Y| = |Y * (cos δ - 1) - (-X) * sin δ| := by ring_nf
      _ ≤ |Y * (cos δ - 1)| + |(-X) * sin δ| := abs_sub _ _
      _ = |Y| * |cos δ - 1| + |X| * |sin δ| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ B * (|δ| / 2) + B * |δ| := by gcongr
      _ ≤ 2 * B * |δ| := by nlinarith [abs_nonneg δ]

/-- The cosine of an angle of absolute value at most `1` is at least `1 / 2`. -/
theorem half_le_cos_of_abs_le_one {δ : ℝ} (hδ : |δ| ≤ 1) : 1 / 2 ≤ cos δ := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
  have h3 : δ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg δ]
  linarith

/-- The velocity along a segment of a curve turned about an axis: if the point `(X, Y)` relative
to the axis moves along a line at the distance `|X|` from the axis, in the direction that turns
counterclockwise (`s X > 0` and `s y' > 0`), and is turned by a small angle `δ` with the angular
velocity `δ'`, then it still moves in the direction of the segment, provided that `δ' ≥ 0` or
that the speed `|y'|` is at least `μ`. -/
theorem turned_deriv_pos {X Y y' s δ δ' B d μ D : ℝ} (hX : |X| ≤ B) (hY : |Y| ≤ B)
    (hδ1 : |δ| ≤ 1) (hη : 2 * B * |δ| ≤ d / 2) (hη1 : 2 * B * |δ| ≤ 1) (hXd : d ≤ |X|)
    (hd : 0 < d) (hsX : 0 < s * X) (hsy : 0 < s * y') (hδ' : -D ≤ δ')
    (hcase : 0 ≤ δ' ∨ μ ≤ |y'|) (hE2 : D * (B + 1) < μ / 2) :
    0 < s * (y' * cos δ + δ' * (X * cos δ - Y * sin δ)) := by
  have hcos := half_le_cos_of_abs_le_one hδ1
  obtain ⟨hη0, -⟩ := abs_turn_sub_le hX hY hδ1
  set η := X * cos δ - Y * sin δ - X with hηdef
  have hXη : X * cos δ - Y * sin δ = X + η := by rw [hηdef]; ring
  rw [hXη]
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hsX
  have hsabs : 0 < |s| := abs_pos.2 hs0
  have h1 : s * X = |s| * |X| := by rw [← abs_mul, abs_of_pos hsX]
  have h4 : s * y' = |s| * |y'| := by rw [← abs_mul, abs_of_pos hsy]
  have hηle : |η| ≤ |X| / 2 := by linarith
  have h2 : |s * η| ≤ |s| * (|X| / 2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hηle hsabs.le
  have h3 : |s| * (|X| / 2) ≤ s * (X + η) := by
    have := neg_abs_le (s * η)
    nlinarith
  have h3' : 0 < s * (X + η) :=
    lt_of_lt_of_le (mul_pos hsabs (by linarith)) h3
  have h5 : s * (X + η) ≤ |s| * (B + 1) := by
    have h6 := le_abs_self (s * η)
    have h7 : |s * η| ≤ |s| * 1 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) hsabs.le
    nlinarith
  have hexp : s * (y' * cos δ + δ' * (X + η)) = s * y' * cos δ + δ' * (s * (X + η)) := by ring
  rw [hexp]
  rcases le_or_gt 0 δ' with h | h
  · have := mul_pos hsy (lt_of_lt_of_le (by norm_num) hcos)
    have := mul_nonneg h h3'.le
    linarith
  · have hμ : μ ≤ |y'| := by
      rcases hcase with h' | h'
      · exact absurd h' (not_le.2 h)
      · exact h'
    have hD : 0 < D := by linarith
    have h8 : |s| * (μ / 2) ≤ s * y' * cos δ := by
      rw [h4]
      have : |s| * μ ≤ |s| * |y'| := mul_le_mul_of_nonneg_left hμ hsabs.le
      nlinarith [abs_nonneg y', mul_nonneg hsabs.le (abs_nonneg y')]
    have h9 : -(D * (|s| * (B + 1))) ≤ δ' * (s * (X + η)) := by
      have : -D * (s * (X + η)) ≤ δ' * (s * (X + η)) :=
        mul_le_mul_of_nonneg_right hδ' h3'.le
      nlinarith
    nlinarith

/-- The angular velocity of a curve turned about an axis, along a segment as in
`Grid.Diagram.turned_deriv_pos`, is positive. -/
theorem turned_angVel_pos {X Y y' s δ' B d μ D : ℝ} (hX : |X| ≤ B) (hY : |Y| ≤ B)
    (hXd : d ≤ |X|) (hd : 0 < d) (hsX : 0 < s * X) (hsy : 0 < s * y') (hδ' : -D ≤ δ')
    (hcase : 0 ≤ δ' ∨ μ ≤ |y'|) (hE3 : D * (2 * B ^ 2) < d * μ) :
    0 < X * y' + δ' * (X ^ 2 + Y ^ 2) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hsX
  have hXy : 0 < X * y' := by
    have h1 : 0 < s ^ 2 * (X * y') := by
      have := mul_pos hsX hsy
      nlinarith
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  have hXy' : X * y' = |X| * |y'| := by rw [← abs_mul, abs_of_pos hXy]
  have hr : X ^ 2 + Y ^ 2 ≤ 2 * B ^ 2 := by
    have h1 : X ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hX).1 (abs_le.1 hX).2
    have h2 : Y ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
    linarith
  rcases le_or_gt 0 δ' with h | h
  · have := mul_nonneg h (by positivity : 0 ≤ X ^ 2 + Y ^ 2)
    linarith
  · have hμ : μ ≤ |y'| := by
      rcases hcase with h' | h'
      · exact absurd h' (not_le.2 h)
      · exact h'
    have hD : 0 < D := by linarith
    have h1 : d * μ ≤ |X| * |y'| := by
      have hμ0 : 0 ≤ μ := by
        by_contra hneg
        have : d * μ < 0 := mul_neg_of_pos_of_neg hd (not_le.1 hneg)
        nlinarith [sq_nonneg B]
      exact mul_le_mul hXd hμ hμ0 (abs_nonneg X)
    have h2 : -(D * (2 * B ^ 2)) ≤ δ' * (X ^ 2 + Y ^ 2) := by
      have : -D * (X ^ 2 + Y ^ 2) ≤ δ' * (X ^ 2 + Y ^ 2) :=
        mul_le_mul_of_nonneg_right hδ' (by positivity)
      nlinarith
    linarith

/-! ### Turning a curve about a vertical axis -/

/-- The curve `c` with its point at the time `t` turned by the angle `δ t` about the vertical axis
through the point `(a, b)` of the plane of the first two coordinates. -/
noncomputable def turned (a b : ℝ) (δ : ℝ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[a + (c t 0 - a) * cos (δ t) - (c t 1 - b) * sin (δ t),
    b + (c t 0 - a) * sin (δ t) + (c t 1 - b) * cos (δ t), c t 2]

variable {a b : ℝ} {δ : ℝ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The first coordinate of a turned curve. -/
theorem turned_apply_zero (a b : ℝ) (δ : ℝ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    turned a b δ c t 0 = a + (c t 0 - a) * cos (δ t) - (c t 1 - b) * sin (δ t) := rfl

/-- The second coordinate of a turned curve. -/
theorem turned_apply_one (a b : ℝ) (δ : ℝ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    turned a b δ c t 1 = b + (c t 0 - a) * sin (δ t) + (c t 1 - b) * cos (δ t) := rfl

/-- A smooth curve turned by a smooth angle is smooth. -/
theorem contDiff_turned (hc : ContDiff ℝ ∞ c) (hδ : ContDiff ℝ ∞ δ) :
    ContDiff ℝ ∞ (turned a b δ c) := by
  have hx : ContDiff ℝ ∞ fun t => c t 0 := contDiff_euclidean.1 hc 0
  have hy : ContDiff ℝ ∞ fun t => c t 1 := contDiff_euclidean.1 hc 1
  have hz : ContDiff ℝ ∞ fun t => c t 2 := contDiff_euclidean.1 hc 2
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (contDiff_const.add ((hx.sub contDiff_const).mul (Real.contDiff_cos.comp hδ))).sub
      ((hy.sub contDiff_const).mul (Real.contDiff_sin.comp hδ))
  · exact (contDiff_const.add ((hx.sub contDiff_const).mul (Real.contDiff_sin.comp hδ))).add
      ((hy.sub contDiff_const).mul (Real.contDiff_cos.comp hδ))
  · exact hz

/-- A closed curve turned by a periodic angle is closed. -/
theorem periodic_turned {T : ℝ} (hc : Function.Periodic c T) (hδ : Function.Periodic δ T) :
    Function.Periodic (turned a b δ c) T := by
  intro t
  simp only [turned, hc t, hδ t]

/-- The velocity of the first coordinate of a turned curve. -/
theorem hasDerivAt_turned_zero {x' y' δ' t : ℝ} (hx : HasDerivAt (fun t => c t 0) x' t)
    (hy : HasDerivAt (fun t => c t 1) y' t) (hδ : HasDerivAt δ δ' t) :
    HasDerivAt (fun t => turned a b δ c t 0)
      (x' * cos (δ t) - y' * sin (δ t) - δ' * (turned a b δ c t 1 - b)) t := by
  have h := ((((hx.sub_const a).mul hδ.cos).const_add a).sub ((hy.sub_const b).mul hδ.sin))
  refine h.congr_deriv ?_
  simp only [turned_apply_one]
  ring

/-- The velocity of the second coordinate of a turned curve. -/
theorem hasDerivAt_turned_one {x' y' δ' t : ℝ} (hx : HasDerivAt (fun t => c t 0) x' t)
    (hy : HasDerivAt (fun t => c t 1) y' t) (hδ : HasDerivAt δ δ' t) :
    HasDerivAt (fun t => turned a b δ c t 1)
      (x' * sin (δ t) + y' * cos (δ t) + δ' * (turned a b δ c t 0 - a)) t := by
  have h := ((((hx.sub_const a).mul hδ.sin).const_add b).add ((hy.sub_const b).mul hδ.cos))
  refine h.congr_deriv ?_
  simp only [turned_apply_zero]
  ring

/-! ### Grid curves winding around an axis -/

/-- At a corner, where a differentiable curve in grid position turns from a horizontal segment
into a vertical one or back, its first two coordinates are stationary. -/
theorem IsGridCurve.deriv_corner {n : ℕ} {G : Diagram n} {i : Fin n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (h : G.IsGridCurve i c) (m : ℤ)
    (hd : DifferentiableAt ℝ c (m * (π / Function.minimalPeriod G.next i))) :
    deriv (fun t => c t 0) (m * (π / Function.minimalPeriod G.next i)) = 0 ∧
      deriv (fun t => c t 1) (m * (π / Function.minimalPeriod G.next i)) = 0 := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
  · have h2 : ((2 * q : ℤ) : ℝ) * e = 2 * q * e := by
      push_cast
      ring
    rw [h2] at hd ⊢
    constructor
    · exact deriv_eq_zero_of_const_right (b := (2 * q + 1) * e) (by nlinarith)
        (differentiableAt_coord hd 0) (h q).1
    · have h1 := (h (q - 1)).2.2.1
      have h3 : (2 * ((q - 1 : ℤ) : ℝ) + 2) * e = 2 * q * e := by
        push_cast
        ring
      rw [h3] at h1
      exact deriv_eq_zero_of_const_left (a := (2 * ((q - 1 : ℤ) : ℝ) + 1) * e)
        (by push_cast; nlinarith) (differentiableAt_coord hd 1) h1
  · have h2 : ((2 * q + 1 : ℤ) : ℝ) * e = (2 * q + 1) * e := by
      push_cast
      ring
    rw [h2] at hd ⊢
    constructor
    · exact deriv_eq_zero_of_const_left (a := 2 * q * e) (by nlinarith)
        (differentiableAt_coord hd 0) (h q).1
    · exact deriv_eq_zero_of_const_right (b := (2 * q + 2) * e) (by nlinarith)
        (differentiableAt_coord hd 1) (h q).2.2.1


/-- **Grid curves can be made to wind around an axis.**  Let `c` be a smooth closed curve in grid
position along a component of the grid diagram `G`, with nowhere vanishing velocity, and let
`(a, b)` be a point of the plane around which every segment of the picture of `G` runs
counterclockwise: the vertical segment of the column `j` goes up if it lies to the right of the
point and down if it lies to the left, and the horizontal segment from the `O` of the column `j`
goes to the right if it lies below the point and to the left if it lies above.  Then there is a
smooth closed curve `N` near grid position along the same component whose angular velocity
around the vertical axis through `(a, b)` is positive, and the height of `N` has nonzero
derivative at the corners. -/
theorem exists_isNearGridCurve_braided {n : ℕ} {G : Diagram n} {i : Fin n}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * π)) (hg : G.IsGridCurve i c) (hne : ∀ s, deriv c s ≠ 0)
    (a b : ℝ)
    (hV : ∀ j : Fin n, 0 < (((G.O j : ℕ) : ℝ) - (G.X j : ℕ)) * ((j : ℕ) + 1 / 2 - a))
    (hH : ∀ j : Fin n, 0 < (((G.next j : ℕ) : ℝ) - (j : ℕ)) * (b - ((G.O j : ℕ) + 1 / 2))) :
    ∃ N : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ N ∧ Function.Periodic N (2 * π) ∧
      G.IsNearGridCurve i N ∧
      (∀ m : ℤ, deriv (fun t => N t 2) (m * (π / Function.minimalPeriod G.next i)) ≠ 0) ∧
      ∀ t, 0 < (N t 0 - a) * deriv (fun t => N t 1) t -
        (N t 1 - b) * deriv (fun t => N t 0) t := by
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  have hcc : Continuous c := hc.continuous
  have hp : 0 < Function.minimalPeriod G.next i := minimalPeriod_pos G.next i
  have he := partLength_pos G i
  set p : ℕ := Function.minimalPeriod G.next i with hpdef
  set e : ℝ := π / (p : ℝ) with hedef
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hx : ContDiff ℝ ∞ fun t => c t 0 := contDiff_euclidean.1 hc 0
  have hy : ContDiff ℝ ∞ fun t => c t 1 := contDiff_euclidean.1 hc 1
  have hxd : ∀ t, HasDerivAt (fun t => c t 0) (deriv (fun t => c t 0) t) t := fun t =>
    (hx.differentiable (by simp) t).hasDerivAt
  have hyd : ∀ t, HasDerivAt (fun t => c t 1) (deriv (fun t => c t 1) t) t := fun t =>
    (hy.differentiable (by simp) t).hasDerivAt
  have hx'c : Continuous (deriv fun t => c t 0) := (contDiff_infty_iff_deriv.1 hx).2.continuous
  have hy'c : Continuous (deriv fun t => c t 1) := (contDiff_infty_iff_deriv.1 hy).2.continuous
  have hcorner : ∀ m : ℤ, 2 * (p : ℝ) * (m * e) = m * (2 * π) := fun m => by
    rw [hedef]
    field_simp
  -- a bound for the curve
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ t, |c t 0 - a| ≤ B ∧ |c t 1 - b| ≤ B := by
    have h0 : Bornology.IsBounded (Set.range fun t => c t 0 - a) :=
      Function.Periodic.isBounded_of_continuous (c := 2 * π)
        (fun t => by
          show c (t + 2 * π) 0 - a = c t 0 - a
          rw [hper t])
        (by positivity) ((continuous_coord hcc 0).sub continuous_const)
    have h1 : Bornology.IsBounded (Set.range fun t => c t 1 - b) :=
      Function.Periodic.isBounded_of_continuous (c := 2 * π)
        (fun t => by
          show c (t + 2 * π) 1 - b = c t 1 - b
          rw [hper t])
        (by positivity) ((continuous_coord hcc 1).sub continuous_const)
    obtain ⟨R0, hR0⟩ := h0.exists_norm_le
    obtain ⟨R1, hR1⟩ := h1.exists_norm_le
    exact ⟨max R0 R1, fun t => ⟨(hR0 _ ⟨t, rfl⟩).trans (le_max_left _ _),
      (hR1 _ ⟨t, rfl⟩).trans (le_max_right _ _)⟩⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  -- the distance of the lines of the segments from the axis
  obtain ⟨d, hd0, hdV, hdH⟩ : ∃ d : ℝ, 0 < d ∧
      (∀ j : Fin n, d ≤ |((j : ℕ) : ℝ) + 1 / 2 - a|) ∧
      ∀ j : Fin n, d ≤ |b - (((G.O j : ℕ) : ℝ) + 1 / 2)| := by
    have : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨j0, hj0⟩ := Finite.exists_min fun j : Fin n => |((j : ℕ) : ℝ) + 1 / 2 - a|
    obtain ⟨j1, hj1⟩ := Finite.exists_min fun j : Fin n => |b - (((G.O j : ℕ) : ℝ) + 1 / 2)|
    have h0 : 0 < |((j0 : ℕ) : ℝ) + 1 / 2 - a| := abs_pos.2 fun h => by
      have := hV j0
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    have h1 : 0 < |b - (((G.O j1 : ℕ) : ℝ) + 1 / 2)| := abs_pos.2 fun h => by
      have := hH j1
      rw [h, mul_zero] at this
      exact lt_irrefl _ this
    exact ⟨min _ _, lt_min h0 h1, fun j => (min_le_left _ _).trans (hj0 j),
      fun j => (min_le_right _ _).trans (hj1 j)⟩
  -- a lower bound for the speed away from the corners
  set Ψ : ℝ → ℝ := fun t => deriv (fun t => c t 0) t ^ 2 + deriv (fun t => c t 1) t ^ 2 +
    max 0 (cos (2 * p * t)) ^ 2 with hΨdef
  have hΨc : Continuous Ψ :=
    ((hx'c.pow 2).add (hy'c.pow 2)).add
      ((continuous_const.max
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).pow 2)
  have hΨper : Function.Periodic Ψ (2 * π) := by
    intro t
    have h0 : deriv (fun t => c t 0) (t + 2 * π) = deriv (fun t => c t 0) t := by
      have h : (fun s => (fun t => c t 0) (s + 2 * π)) = fun t => c t 0 :=
        funext fun s => by simp only [hper s]
      have h2 := deriv_comp_add_const (f := fun t => c t 0) (a := 2 * π) (x := t)
      rw [h] at h2
      exact h2.symm
    have h1 : deriv (fun t => c t 1) (t + 2 * π) = deriv (fun t => c t 1) t := by
      have h : (fun s => (fun t => c t 1) (s + 2 * π)) = fun t => c t 1 :=
        funext fun s => by simp only [hper s]
      have h2 := deriv_comp_add_const (f := fun t => c t 1) (a := 2 * π) (x := t)
      rw [h] at h2
      exact h2.symm
    have h2 : cos (2 * p * (t + 2 * π)) = cos (2 * p * t) := by
      rw [show 2 * (p : ℝ) * (t + 2 * π) = 2 * p * t + ((2 * p : ℕ) : ℝ) * (2 * π) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi]
    simp only [hΨdef, h0, h1, h2]
  have hΨpos : ∀ t, 0 < Ψ t := by
    intro t
    have hmax : 0 ≤ max 0 (cos (2 * p * t)) ^ 2 := by positivity
    obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part he t
    · have h1 : cos (2 * p * (2 * q * e)) = 1 := by
        rw [show (2 : ℝ) * q * e = ((2 * q : ℤ) : ℝ) * e by push_cast; ring, hcorner,
          Real.cos_int_mul_two_pi]
      have h2 : max 0 (cos (2 * p * (2 * q * e))) ^ 2 = 1 := by rw [h1]; norm_num
      simp only [hΨdef, h2]
      positivity
    · have h1 := ((hg q).2.1 t hq).1
      have h2 : deriv (fun t => c t 1) t ≠ 0 := fun h => by
        rw [h, mul_zero] at h1
        exact lt_irrefl _ h1
      have h3 : 0 < deriv (fun t => c t 1) t ^ 2 := by positivity
      simp only [hΨdef]
      positivity
    · have h1 : cos (2 * p * ((2 * q + 1) * e)) = 1 := by
        rw [show ((2 : ℝ) * q + 1) * e = ((2 * q + 1 : ℤ) : ℝ) * e by push_cast; ring, hcorner,
          Real.cos_int_mul_two_pi]
      have h2 : max 0 (cos (2 * p * ((2 * q + 1) * e))) ^ 2 = 1 := by rw [h1]; norm_num
      simp only [hΨdef, h2]
      positivity
    · have h1 := ((hg q).2.2.2 t hq).1
      have h2 : deriv (fun t => c t 0) t ≠ 0 := fun h => by
        rw [h, mul_zero] at h1
        exact lt_irrefl _ h1
      have h3 : 0 < deriv (fun t => c t 0) t ^ 2 := by positivity
      simp only [hΨdef]
      positivity
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ Ψ t := by
    have hcomp := hΨper.compact_of_continuous (by positivity) hΨc
    obtain ⟨_, ⟨t₀, rfl⟩, hle⟩ := hcomp.exists_isLeast (Set.range_nonempty Ψ)
    exact ⟨Ψ t₀, hΨpos t₀, fun t => hle ⟨t, rfl⟩⟩
  set μ : ℝ := Real.sqrt m with hμdef
  have hμ0 : 0 < μ := Real.sqrt_pos.2 hm0
  have hspeedV : ∀ t, cos (2 * p * t) < 0 → deriv (fun t => c t 0) t = 0 →
      μ ≤ |deriv (fun t => c t 1) t| := by
    intro t hcos hx0
    have h1 := hm t
    simp only [hΨdef, hx0, max_eq_left hcos.le] at h1
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hspeedH : ∀ t, cos (2 * p * t) < 0 → deriv (fun t => c t 1) t = 0 →
      μ ≤ |deriv (fun t => c t 0) t| := by
    intro t hcos hy0
    have h1 := hm t
    simp only [hΨdef, hy0, max_eq_left hcos.le] at h1
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- the size of the turn
  obtain ⟨ε1, hε1, h1⟩ := exists_pos_forall_mul_lt (C := 2 * B) (R := min (1 / 2) (d / 2))
    (by positivity) (by positivity)
  obtain ⟨ε2, hε2, h2⟩ := exists_pos_forall_mul_lt (C := 2 * p * (B + 1)) (R := μ / 2)
    (by positivity) (by positivity)
  obtain ⟨ε3, hε3, h3⟩ := exists_pos_forall_mul_lt (C := 2 * p * (2 * B ^ 2)) (R := d * μ)
    (by positivity) (by positivity)
  set ε : ℝ := min 1 (min ε1 (min ε2 ε3)) with hεdef
  have hε : 0 < ε := lt_min one_pos (lt_min hε1 (lt_min hε2 hε3))
  have hεle1 : ε ≤ 1 := min_le_left _ _
  have hE1 := h1 ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hE2 := h2 ε hε (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hE3 := h3 ε hε (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  rw [lt_min_iff] at hE1
  -- the turned curve
  set δ : ℝ → ℝ := fun t => ε * sin (2 * p * t) with hδdef
  have hδs : ContDiff ℝ ∞ δ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hδd : ∀ t, HasDerivAt δ (ε * (cos (2 * p * t) * (2 * p))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * (p : ℝ) * t) (2 * p) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (p : ℝ))
    exact h1.sin.const_mul ε
  have hδper : Function.Periodic δ (2 * π) := fun t => by
    simp only [hδdef]
    rw [show 2 * (p : ℝ) * (t + 2 * π) = 2 * p * t + ((2 * p : ℕ) : ℝ) * (2 * π) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi]
  have hδabs : ∀ t, |δ t| ≤ ε := fun t => by
    simp only [hδdef]
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_sin_le_one _)
  have hδ1 : ∀ t, |δ t| ≤ 1 := fun t => (hδabs t).trans hεle1
  have hη : ∀ t, 2 * B * |δ t| ≤ d / 2 ∧ 2 * B * |δ t| < 1 / 2 := fun t => by
    have : 2 * B * |δ t| ≤ 2 * B * ε := mul_le_mul_of_nonneg_left (hδabs t) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hδ0 : ∀ m : ℤ, δ (m * e) = 0 := fun m => by
    simp only [hδdef]
    rw [hcorner, Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩, mul_zero]
  have hδ'lo : ∀ t, -(ε * (2 * p)) ≤ ε * (cos (2 * p * t) * (2 * p)) := fun t => by
    have := Real.neg_one_le_cos (2 * p * t)
    have h : 0 ≤ ε * (2 * (p : ℝ)) := by positivity
    nlinarith
  have hDE2 : ε * (2 * p) * (B + 1) < μ / 2 := by linarith
  have hDE3 : ε * (2 * p) * (2 * B ^ 2) < d * μ := by linarith
  set N : ℝ → EuclideanSpace ℝ (Fin 3) := turned a b δ c with hNdef
  have hN0 : ∀ t, HasDerivAt (fun t => N t 0)
      (deriv (fun t => c t 0) t * cos (δ t) - deriv (fun t => c t 1) t * sin (δ t) -
        ε * (cos (2 * p * t) * (2 * p)) * (N t 1 - b)) t := fun t =>
    hasDerivAt_turned_zero (hxd t) (hyd t) (hδd t)
  have hN1 : ∀ t, HasDerivAt (fun t => N t 1)
      (deriv (fun t => c t 0) t * sin (δ t) + deriv (fun t => c t 1) t * cos (δ t) +
        ε * (cos (2 * p * t) * (2 * p)) * (N t 0 - a)) t := fun t =>
    hasDerivAt_turned_one (hxd t) (hyd t) (hδd t)
  have hNcorner : ∀ m : ℤ, N (m * e) = c (m * e) := fun m => by
    ext j
    fin_cases j
    · simp [hNdef, turned, hδ0 m]
    · simp [hNdef, turned, hδ0 m]
    · rfl
  -- the velocity of the first coordinate vanishes along the vertical segments
  have hx'V : ∀ (q : ℤ) (t : ℝ), t ∈ Set.Ioo (2 * q * e) ((2 * q + 1) * e) →
      deriv (fun t => c t 0) t = 0 := by
    intro q t ht
    have h : (fun t => c t 0) =ᶠ[nhds t] fun _ => (((G.next ^ q) i : ℕ) : ℝ) + 1 / 2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using (hg q).1 u ⟨hu.1.le, hu.2.le⟩
    rw [h.deriv_eq, deriv_const]
  have hy'H : ∀ (q : ℤ) (t : ℝ), t ∈ Set.Ioo ((2 * q + 1) * e) ((2 * q + 2) * e) →
      deriv (fun t => c t 1) t = 0 := by
    intro q t ht
    have h : (fun t => c t 1) =ᶠ[nhds t]
        fun _ => ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using (hg q).2.2.1 u ⟨hu.1.le, hu.2.le⟩
    rw [h.deriv_eq, deriv_const]
  have hcaseV : ∀ (q : ℤ) (t : ℝ), t ∈ Set.Ioo (2 * q * e) ((2 * q + 1) * e) →
      0 ≤ ε * (cos (2 * p * t) * (2 * p)) ∨ μ ≤ |deriv (fun t => c t 1) t| := by
    intro q t ht
    rcases le_or_gt 0 (cos (2 * p * t)) with h | h
    · exact Or.inl (by positivity)
    · exact Or.inr (hspeedV t h (hx'V q t ht))
  have hcaseH : ∀ (q : ℤ) (t : ℝ), t ∈ Set.Ioo ((2 * q + 1) * e) ((2 * q + 2) * e) →
      0 ≤ ε * (cos (2 * p * t) * (2 * p)) ∨ μ ≤ |deriv (fun t => c t 0) t| := by
    intro q t ht
    rcases le_or_gt 0 (cos (2 * p * t)) with h | h
    · exact Or.inl (by positivity)
    · exact Or.inr (hspeedH t h (hy'H q t ht))
  refine ⟨N, contDiff_turned hc hδs, periodic_turned hper hδper, ?_, ?_, ?_⟩
  · -- near grid position
    intro q
    have h2q : (2 : ℝ) * q * e = ((2 * q : ℤ) : ℝ) * e := by push_cast; ring
    have h2q1 : ((2 : ℝ) * q + 1) * e = ((2 * q + 1 : ℤ) : ℝ) * e := by push_cast; ring
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [h2q, hNcorner, ← h2q]
      exact (hg.apply_even q).1
    · rw [h2q, hNcorner, ← h2q]
      exact (hg.apply_even q).2
    · rw [h2q, hNcorner, ← h2q]
      exact hg.apply_two_even hcc q
    · rw [h2q1, hNcorner, ← h2q1]
      exact (hg.apply_odd q).1
    · rw [h2q1, hNcorner, ← h2q1]
      exact (hg.apply_odd q).2
    · rw [h2q1, hNcorner, ← h2q1]
      exact hg.apply_two_odd hcc q
    · intro t ht
      have hxt : c t 0 = (((G.next ^ q) i : ℕ) : ℝ) + 1 / 2 := (hg q).1 t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨hsy, hz⟩ := (hg q).2.1 t ht
      have hsX := hV ((G.next ^ q) i)
      have hXd := hdV ((G.next ^ q) i)
      rw [← hxt] at hsX hXd
      have hN0a : N t 0 - a = (c t 0 - a) * cos (δ t) - (c t 1 - b) * sin (δ t) := by
        rw [hNdef, turned_apply_zero]
        ring
      refine ⟨?_, ?_, hz⟩
      · have h := (abs_turn_sub_le (hB t).1 (hB t).2 (hδ1 t)).1
        have h' : N t 0 - ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2) =
            (c t 0 - a) * cos (δ t) - (c t 1 - b) * sin (δ t) - (c t 0 - a) := by
          rw [← hxt, hNdef, turned_apply_zero]
          ring
        rw [h']
        exact lt_of_le_of_lt h (hη t).2
      · rw [(hN1 t).deriv, hx'V q t ht, zero_mul, zero_add, hN0a]
        exact turned_deriv_pos (hB t).1 (hB t).2 (hδ1 t) (hη t).1 (by linarith [(hη t).2])
          hXd hd0 hsX hsy (hδ'lo t) (hcaseV q t ht) hDE2
    · intro t ht
      have hyt : c t 1 = ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2 :=
        (hg q).2.2.1 t ⟨ht.1.le, ht.2.le⟩
      obtain ⟨hsx, hz⟩ := (hg q).2.2.2 t ht
      have hsX : 0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
          -(c t 1 - b) := by
        rw [neg_sub, hyt, next_zpow_add_one]
        exact hH ((G.next ^ q) i)
      have hXd : d ≤ |-(c t 1 - b)| := by
        rw [neg_sub, hyt]
        exact hdH ((G.next ^ q) i)
      have hX : |-(c t 1 - b)| ≤ B := by
        rw [abs_neg]
        exact (hB t).2
      have hN1b : N t 1 - b = (c t 0 - a) * sin (δ t) + (c t 1 - b) * cos (δ t) := by
        rw [hNdef, turned_apply_one]
        ring
      refine ⟨?_, ?_, hz⟩
      · have h := (abs_turn_sub_le (hB t).1 (hB t).2 (hδ1 t)).2
        have h' : N t 1 - ((G.O ((G.next ^ q) i) : ℕ) + 1 / 2) =
            (c t 0 - a) * sin (δ t) + (c t 1 - b) * cos (δ t) - (c t 1 - b) := by
          rw [← hyt, hNdef, turned_apply_one]
          ring
        rw [h']
        exact lt_of_le_of_lt h (hη t).2
      · rw [(hN0 t).deriv, hy'H q t ht, zero_mul, sub_zero, hN1b]
        have h := turned_deriv_pos hX (hB t).1 (hδ1 t)
          (by rw [abs_neg] at hXd; exact (hη t).1) (by linarith [(hη t).2])
          hXd hd0 hsX hsx (hδ'lo t) (hcaseH q t ht) hDE2
        refine lt_of_lt_of_eq h ?_
        ring
  · -- the height at the corners
    intro m
    have hN2 : (fun t => N t 2) = fun t => c t 2 := rfl
    rw [hN2]
    obtain ⟨hx0, hy0⟩ := hg.deriv_corner m (hd _)
    intro hz0
    apply hne (m * e)
    ext j
    rw [deriv_euclidean_apply (hd _) j]
    fin_cases j
    · exact hx0
    · exact hy0
    · exact hz0
  · -- the angular velocity
    intro t
    have hN0a : N t 0 - a = (c t 0 - a) * cos (δ t) - (c t 1 - b) * sin (δ t) := by
      rw [hNdef, turned_apply_zero]
      ring
    have hN1b : N t 1 - b = (c t 0 - a) * sin (δ t) + (c t 1 - b) * cos (δ t) := by
      rw [hNdef, turned_apply_one]
      ring
    have hA : (N t 0 - a) * deriv (fun t => N t 1) t - (N t 1 - b) * deriv (fun t => N t 0) t =
        (c t 0 - a) * deriv (fun t => c t 1) t - (c t 1 - b) * deriv (fun t => c t 0) t +
          ε * (cos (2 * p * t) * (2 * p)) * ((c t 0 - a) ^ 2 + (c t 1 - b) ^ 2) := by
      rw [(hN0 t).deriv, (hN1 t).deriv, hN0a, hN1b]
      linear_combination ((c t 0 - a) * deriv (fun t => c t 1) t -
        (c t 1 - b) * deriv (fun t => c t 0) t +
          ε * (cos (2 * p * t) * (2 * p)) * ((c t 0 - a) ^ 2 + (c t 1 - b) ^ 2)) *
        sin_sq_add_cos_sq (δ t)
    rw [hA]
    have hcornerpos : ∀ m : ℤ, (∃ j : Fin n, c (m * e) 0 = ((j : ℕ) : ℝ) + 1 / 2) →
        0 < (c (m * e) 0 - a) * deriv (fun t => c t 1) (m * e) -
          (c (m * e) 1 - b) * deriv (fun t => c t 0) (m * e) +
          ε * (cos (2 * p * (m * e)) * (2 * p)) *
            ((c (m * e) 0 - a) ^ 2 + (c (m * e) 1 - b) ^ 2) := by
      rintro m ⟨j, hj⟩
      obtain ⟨hx0, hy0⟩ := hg.deriv_corner m (hd _)
      have h1 : cos (2 * p * (m * e)) = 1 := by rw [hcorner, Real.cos_int_mul_two_pi]
      have h2 : 0 < (c (m * e) 0 - a) ^ 2 := by
        have h3 := hdV j
        rw [← hj] at h3
        have h4 : c (m * e) 0 - a ≠ 0 := fun h0 => by
          rw [h0, abs_zero] at h3
          linarith
        positivity
      rw [hx0, hy0, h1]
      have h5 : 0 < ε * (1 * (2 * (p : ℝ))) := by positivity
      have h6 : 0 ≤ (c (m * e) 1 - b) ^ 2 := sq_nonneg _
      nlinarith
    obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part he t
    · have h := hcornerpos (2 * q) ⟨_, by push_cast; exact (hg.apply_even q).1⟩
      push_cast at h
      exact h
    · have hxt : c t 0 = (((G.next ^ q) i : ℕ) : ℝ) + 1 / 2 := (hg q).1 t ⟨hq.1.le, hq.2.le⟩
      obtain ⟨hsy, -⟩ := (hg q).2.1 t hq
      have hsX := hV ((G.next ^ q) i)
      have hXd := hdV ((G.next ^ q) i)
      rw [← hxt] at hsX hXd
      rw [hx'V q t hq, mul_zero, sub_zero]
      exact turned_angVel_pos (hB t).1 (hB t).2 hXd hd0 hsX hsy (hδ'lo t) (hcaseV q t hq) hDE3
    · have h := hcornerpos (2 * q + 1) ⟨_, by push_cast; exact (hg.apply_odd q).1⟩
      push_cast at h
      exact h
    · have hyt : c t 1 = ((G.O ((G.next ^ q) i) : ℕ) : ℝ) + 1 / 2 :=
        (hg q).2.2.1 t ⟨hq.1.le, hq.2.le⟩
      obtain ⟨hsx, -⟩ := (hg q).2.2.2 t hq
      have hsX : 0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) *
          -(c t 1 - b) := by
        rw [neg_sub, hyt, next_zpow_add_one]
        exact hH ((G.next ^ q) i)
      have hXd : d ≤ |-(c t 1 - b)| := by
        rw [neg_sub, hyt]
        exact hdH ((G.next ^ q) i)
      have hX : |-(c t 1 - b)| ≤ B := by
        rw [abs_neg]
        exact (hB t).2
      rw [hy'H q t hq, mul_zero, zero_sub]
      have h := turned_angVel_pos hX (hB t).1 hXd hd0 hsX hsx (hδ'lo t) (hcaseH q t hq) hDE3
      refine lt_of_lt_of_eq h ?_
      ring

end Diagram

end Grid

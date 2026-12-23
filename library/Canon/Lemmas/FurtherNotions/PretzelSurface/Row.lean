import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.FurtherNotions.PretzelSurface.Flat
import Canon.Lemmas.FurtherNotions.PretzelSurface.Gap

/-!
# A disc with a row of holes

The disc has the radius `m / 2 + 1 / 4` and `m` round holes of radius `1 / 4`, with centres at
distance `1` on its diameter.

## Main results

* `FurtherNotions.PlanarSurface.isOfType_row`
-/

open scoped Manifold ContDiff Topology
open Knot

noncomputable section

namespace FurtherNotions.PlanarSurface

variable (m : ℕ)

/-- The centres of the outer circle and of the holes. -/
def rowCentre : Fin (m + 1) → ℝ := Fin.cons ((m + 1) / 2) fun i : Fin m => i + 1

/-- The radii of the outer circle and of the holes. -/
def rowRadius : Fin (m + 1) → ℝ := Fin.cons (m / 2 + 1 / 4) fun _ => 1 / 4

/-- The sides of the outer circle and of the holes on which the disc lies. -/
def rowSide : Fin (m + 1) → ℝ := Fin.cons 1 fun _ => -1

variable {m}

/-- The radii are positive. -/
theorem rowRadius_pos (i : Fin (m + 1)) : 0 < rowRadius m i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · show (0 : ℝ) < m / 2 + 1 / 4
    positivity
  · show (0 : ℝ) < 1 / 4
    norm_num

/-- The sides are signs. -/
theorem rowSide_eq (i : Fin (m + 1)) : rowSide m i = 1 ∨ rowSide m i = -1 :=
  Fin.cases (Or.inl rfl) (fun _ => Or.inr rfl) i

/-- Distance of a point from the centre of a circle, in terms of that from another centre. -/
theorem sq_add_sq_bounds {X Y ρ d : ℝ} (hρ : 0 ≤ ρ) (h : X ^ 2 + Y ^ 2 = ρ ^ 2) :
    (ρ - |d|) ^ 2 ≤ (X + d) ^ 2 + Y ^ 2 ∧ (X + d) ^ 2 + Y ^ 2 ≤ (ρ + |d|) ^ 2 := by
  have h1 : |X * d| ≤ ρ * |d| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) hρ)
      (abs_nonneg d)
  have h2 := abs_le.1 h1
  have h3 := sq_abs d
  constructor <;> nlinarith

/-- The centre of a hole lies near the centre of the disc. -/
theorem abs_centre_sub_le (i : Fin m) : |((i : ℝ) + 1) - (m + 1) / 2| ≤ (m - 1) / 2 := by
  have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Different holes have centres at distance at least one. -/
theorem one_le_abs_centre_sub {i j : Fin m} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  have h1 : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e))
  exact_mod_cast Int.one_le_abs h1

/-- The functions of the outer circle and of the holes. -/
theorem edge_zero (x : EuclideanSpace ℝ (Fin 3)) :
    edge (rowCentre m) (rowRadius m) (rowSide m) 0 x =
      (m / 2 + 1 / 4) ^ 2 - ((x 0 - (m + 1) / 2) ^ 2 + x 1 ^ 2) := one_mul _

theorem edge_succ (i : Fin m) (x : EuclideanSpace ℝ (Fin 3)) :
    edge (rowCentre m) (rowRadius m) (rowSide m) i.succ x =
      (x 0 - (i + 1)) ^ 2 + x 1 ^ 2 - (1 / 4) ^ 2 := by
  show -1 * ((1 / 4) ^ 2 - ((x 0 - (i + 1)) ^ 2 + x 1 ^ 2)) = _
  ring

/-- The circles are disjoint and bound a region. -/
theorem edge_row_pos (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin 3)) (hij : i ≠ j)
    (h : edge (rowCentre m) (rowRadius m) (rowSide m) i x = 0) :
    0 < edge (rowCentre m) (rowRadius m) (rowSide m) j x := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j =>
      rw [edge_zero, sub_eq_zero] at h
      have h1 := (sq_add_sq_bounds (d := (m + 1) / 2 - (j + 1)) (by positivity) h.symm).1
      have h2 := abs_centre_sub_le j
      rw [abs_sub_comm] at h2
      rw [edge_succ]
      rw [sub_add_sub_cancel] at h1
      nlinarith
  | succ i =>
    rw [edge_succ, sub_eq_zero] at h
    induction j using Fin.cases with
    | zero =>
      have h1 := (sq_add_sq_bounds (d := (i + 1) - (m + 1) / 2) (by norm_num) h).2
      have h2 := abs_centre_sub_le i
      have h3 := abs_nonneg (((i : ℝ) + 1) - (m + 1) / 2)
      rw [edge_zero]
      rw [sub_add_sub_cancel] at h1
      nlinarith
    | succ j =>
      have h1 := (sq_add_sq_bounds (d := (i + 1) - (j + 1)) (by norm_num) h).1
      have h2 := one_le_abs_centre_sub fun e => hij (congrArg Fin.succ e)
      rw [edge_succ]
      rw [sub_add_sub_cancel, add_sub_add_right_eq_sub] at h1
      nlinarith

variable (m) in
/-- The disc with a row of holes is a disc with holes. -/
theorem isOfType_row :
    Surface.IsOfType (flat (rowCentre m) (rowRadius m) (rowSide m)) 0 (m + 1) 0 := by
  let q : ℂ := ((m + 1) / 2 : ℝ)
  let c : Fin m → ℂ := fun i => ((i + 1 : ℝ) : ℂ)
  let A : Set ℂ := Metric.closedBall q (m / 2 + 1 / 4) \ ⋃ i, Metric.ball (c i) (1 / 4)
  let j : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z.re, z.im, 0]
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hj : Continuous j := by fun_prop
  have hi : Function.Injective j := fun z w h => Complex.ext
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)
  have hd : ∀ (z : ℂ) (a : ℝ), dist z a ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := fun z a => by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hreal : ∀ a b : ℝ, dist (a : ℂ) b = |a - b| := fun a b => by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmem : ∀ z : ℂ, z ∈ A ↔ (z.re - (m + 1) / 2) ^ 2 + z.im ^ 2 ≤ (m / 2 + 1 / 4) ^ 2 ∧
      ∀ i : Fin m, (1 / 4) ^ 2 ≤ (z.re - (i + 1)) ^ 2 + z.im ^ 2 := fun z => by
    simp only [A, Set.mem_sdiff, Metric.mem_closedBall, Set.mem_iUnion, Metric.mem_ball, not_exists,
      not_lt, q, c, ← hd]
    rw [pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero]
    exact and_congr_right fun _ => forall_congr' fun i =>
      (pow_le_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero).symm
  have hflat : flat (rowCentre m) (rowRadius m) (rowSide m) = j '' A := by
    ext x
    simp only [flat, Set.mem_ofPred_eq, Fin.forall_fin_succ, edge_zero, edge_succ, sub_nonneg]
    constructor
    · rintro ⟨h2, h⟩
      refine ⟨⟨x 0, x 1⟩, (hmem _).2 h, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact h2.symm
    · rintro ⟨z, hz, rfl⟩
      exact ⟨rfl, (hmem z).1 hz⟩
  rw [hflat]
  refine BordismPresentation.Markings.isOfType_planeImage hA hj.continuousOn hi.injOn
    (BordismPresentation.Markings.isOfType_holedPlane (by positivity) _ _ (fun _ => by norm_num)
      (fun i => ?_) fun i j hij => ?_)
  · rw [show dist (c i) q = _ from hreal _ _]
    linarith [abs_centre_sub_le i]
  · have h := one_le_abs_centre_sub hij
    rw [show dist (c i) (c j) = _ from hreal _ _, add_sub_add_right_eq_sub]
    linarith

/-- The circle of radius `1/2` around a hole lies in the disc. -/
theorem holeCurve_mem_row (i : Fin m) (t : ℝ) :
    holeCurve (i + 1) t ∈ flat (rowCentre m) (rowRadius m) (rowSide m) := by
  have hx : ∀ a : ℝ, (holeCurve (i + 1) t 0 - a) ^ 2 + holeCurve (i + 1) t 1 ^ 2 =
      (1 / 2 * Real.sin t + (i + 1 - a)) ^ 2 + (1 / 2 * Real.cos t) ^ 2 := fun a => by
    show (i + 1 + 1 / 2 * Real.sin t - a) ^ 2 + (-(1 / 2 * Real.cos t)) ^ 2 = _
    ring
  have h1 : (1 / 2 * Real.sin t) ^ 2 + (1 / 2 * Real.cos t) ^ 2 = (1 / 2) ^ 2 := by
    linear_combination 1 / 4 * Real.sin_sq_add_cos_sq t
  refine ⟨rfl, Fin.forall_fin_succ.2 ⟨?_, fun j => ?_⟩⟩
  · have h2 := (sq_add_sq_bounds (d := i + 1 - (m + 1) / 2) (by norm_num) h1).2
    have h3 := abs_centre_sub_le i
    have h4 := abs_nonneg ((i : ℝ) + 1 - (m + 1) / 2)
    rw [edge_zero, hx]
    nlinarith
  · have h2 := (sq_add_sq_bounds (d := i + 1 - (j + 1)) (by norm_num) h1).1
    rw [edge_succ, hx]
    by_cases hij : i = j
    · rw [hij, sub_self, abs_zero, sub_zero] at h2
      rw [hij, sub_self]
      linarith
    · have h3 := one_le_abs_centre_sub hij
      rw [add_sub_add_right_eq_sub] at h2 ⊢
      nlinarith

/-- The circles around the gaps miss the disc. -/
theorem gapKnot_notMem_row (k : Fin (m + 1)) (t : ℝ) :
    gapKnot k 0 t ∉ flat (rowCentre m) (rowRadius m) (rowSide m) := by
  rintro ⟨h2, h⟩
  rw [gapKnot_apply] at h2 h
  have hs : Real.sin t = 0 := (mul_eq_zero.1 (show 9 / 4 * Real.sin t = 0 from h2)).resolve_left
    (by norm_num)
  have hx : ∀ a : ℝ, ((!₂[(k : ℝ) + 1 / 2 + 3 / 8 * Real.cos t, 0, 9 / 4 * Real.sin t] :
      EuclideanSpace ℝ (Fin 3)) 0 - a) ^ 2 + (!₂[(k : ℝ) + 1 / 2 + 3 / 8 * Real.cos t, 0,
        9 / 4 * Real.sin t] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
      (k + 1 / 2 + 3 / 8 * Real.cos t - a) ^ 2 := fun a => by
    show (k + 1 / 2 + 3 / 8 * Real.cos t - a) ^ 2 + 0 ^ 2 = _
    ring
  obtain ⟨h0, h1⟩ := Fin.forall_fin_succ.1 h
  rw [edge_zero, hx] at h0
  simp only [edge_succ, hx] at h1
  have hc : Real.cos t = 1 ∨ Real.cos t = -1 := by
    have := Real.sin_sq_add_cos_sq t
    rw [hs] at this
    exact sq_eq_one_iff.1 (by linarith)
  rcases hc with hc | hc <;> rw [hc] at h0 h1
  · induction k using Fin.lastCases with
    | last =>
      rw [Fin.val_last] at h0
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    | cast k =>
      have h3 := h1 k
      rw [Fin.val_castSucc] at h3
      nlinarith
  · induction k using Fin.cases with
    | zero =>
      rw [Fin.val_zero, Nat.cast_zero] at h0
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    | succ k =>
      have h3 := h1 k
      rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h3
      nlinarith

end FurtherNotions.PlanarSurface

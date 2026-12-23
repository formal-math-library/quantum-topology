/-
Closed polygons run at equal time per edge.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Closed polygons

The closed polygon through `v 0, …, v (m - 1)` runs along each edge in the time `2π / m`.  It is
continuous and periodic, subdividing all edges into equally many pieces does not change it, and a
closed curve is close to the polygons through points near its samples.

## Main definitions and results

* `LinkHomotopy.closedPoly m v`: the closed polygon.
* `LinkHomotopy.closedPoly_refine`: subdivision.
* `LinkHomotopy.dist_closedPoly_le_of_near`: approximation of a closed curve.
-/

open Set AffineMap Real

noncomputable section

namespace LinkHomotopy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The closed polygon of period `2π` through the first `m` values of `v`, each edge taking an
equal share of the period. -/
def closedPoly (m : ℕ) (v : ℕ → E) (θ : ℝ) : E :=
  lineMap (v (⌊Int.fract (θ / (2 * π)) * m⌋₊ % m)) (v ((⌊Int.fract (θ / (2 * π)) * m⌋₊ + 1) % m))
    (Int.fract (Int.fract (θ / (2 * π)) * m))

/-- The polygonal line through `v 0, v 1, …, v m` as one formula in the parameter `y ∈ [0, m]`. -/
def polyLine (m : ℕ) (v : ℕ → E) (y : ℝ) : E :=
  v 0 + ∑ k ∈ Finset.range m, min 1 (max 0 (y - k)) • (v (k + 1) - v k)

/-- The polygonal line is continuous. -/
theorem continuous_polyLine (m : ℕ) (v : ℕ → E) : Continuous (polyLine m v) := by
  unfold polyLine; fun_prop

/-- On the `j`-th interval the polygonal line is the `j`-th edge. -/
theorem polyLine_eq {m : ℕ} (v : ℕ → E) {y : ℝ} {j : ℕ} (hj : j < m) (h₁ : (j : ℝ) ≤ y)
    (h₂ : y ≤ j + 1) : polyLine m v y = lineMap (v j) (v (j + 1)) (y - j) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
  rw [polyLine, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_eq_zero (s := Finset.range d) fun k _ => by
      rw [max_eq_left (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
        min_eq_right zero_le_one, zero_smul],
    Finset.sum_congr rfl fun k hk => show _ = v (k + 1) - v k by
      have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hk
      rw [max_eq_right (by linarith), min_eq_left (by linarith), one_smul],
    Finset.sum_range_sub, max_eq_right (by linarith), min_eq_right (by linarith),
    lineMap_apply_module']
  abel

variable {m : ℕ} (v : ℕ → E)

/-- On the period the closed polygon is the polygonal line that returns to its first vertex. -/
theorem closedPoly_mul_two_pi (hm : m ≠ 0) {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    closedPoly m v (x * (2 * π)) = polyLine m (fun k => v (k % m)) (x * m) := by
  rcases h₁.lt_or_eq with h | rfl
  · have hy : 0 ≤ x * m := by positivity
    have hlt : ⌊x * m⌋₊ < m := (Nat.floor_lt hy).2 <| by
      have : (0 : ℝ) < m := by positivity
      nlinarith
    rw [closedPoly, mul_div_cancel_right₀ _ (by positivity), Int.fract_eq_self.2 ⟨h₀, h⟩,
      polyLine_eq _ hlt (Nat.floor_le hy) (Nat.lt_floor_add_one _).le, Int.fract,
      natCast_floor_eq_intCast_floor hy]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm
    rw [closedPoly, mul_div_cancel_right₀ _ (by positivity), Int.fract_one, zero_mul,
      polyLine_eq _ k.lt_succ_self (by push_cast; linarith) (by push_cast; linarith)]
    simp

/-- Every parameter is, up to a period, a time in `[0, 1)` times the period. -/
theorem closedPoly_eq_fract (θ : ℝ) :
    closedPoly m v θ = closedPoly m v (Int.fract (θ / (2 * π)) * (2 * π)) := by
  simp only [closedPoly]
  rw [mul_div_cancel_right₀ _ (by positivity), Int.fract_fract]

/-- The closed polygon is periodic. -/
theorem closedPoly_add_two_pi (θ : ℝ) : closedPoly m v (θ + 2 * π) = closedPoly m v θ := by
  simp only [closedPoly]
  rw [add_div, div_self (by positivity), Int.fract_add_one]

/-- The closed polygon at the parameter `2πk/m` is the `k`-th vertex. -/
theorem closedPoly_vertex (hm : m ≠ 0) {k : ℕ} (hk : k ≤ m) :
    closedPoly m v (k / m * (2 * π)) = v (k % m) := by
  have hm' : (0 : ℝ) < m := by positivity
  rw [closedPoly_mul_two_pi v hm (by positivity) ((div_le_one hm').2 (by exact_mod_cast hk)),
    div_mul_cancel₀ _ hm'.ne']
  rcases hk.lt_or_eq with h | rfl
  · rw [polyLine_eq _ h le_rfl (by linarith)]
    simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [polyLine_eq _ j.lt_succ_self (by push_cast; linarith) (by push_cast; linarith)]
    simp

/-- The closed polygon is continuous. -/
theorem continuous_closedPoly : Continuous (closedPoly m v) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have e : closedPoly 0 v = fun _ => lineMap (v 0) (v 1) (0 : ℝ) := funext fun θ => by
      simp [closedPoly]
    rw [e]
    exact continuous_const
  have h := closedPoly_eq_fract v (m := m)
  have e : closedPoly m v = (fun x => polyLine m (fun k => v (k % m)) (x * m)) ∘ Int.fract ∘
      fun θ => θ / (2 * π) := funext fun θ => by
    rw [h, closedPoly_mul_two_pi v hm (Int.fract_nonneg _) (Int.fract_lt_one _).le]
    rfl
  rw [e, ← Function.comp_assoc]
  refine (ContinuousOn.comp_fract'' (Continuous.continuousOn ?_) ?_).comp (by fun_prop)
  · exact (continuous_polyLine m _).comp (by fun_prop)
  · have h0 := closedPoly_mul_two_pi v hm le_rfl zero_le_one
    have h1 := closedPoly_mul_two_pi v hm zero_le_one le_rfl
    rw [← h0, ← h1]
    simpa using (closedPoly_add_two_pi v 0).symm

/-- Every point of the closed polygon lies on an edge. -/
theorem exists_closedPoly_eq (hm : m ≠ 0) (θ : ℝ) :
    ∃ k < m, ∃ t ∈ Icc (0 : ℝ) 1, closedPoly m v θ = lineMap (v k) (v ((k + 1) % m)) t := by
  have hm' : (0 : ℝ) < m := by positivity
  have hlt : ⌊Int.fract (θ / (2 * π)) * m⌋₊ < m :=
    (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hm'.le)).2
      (by nlinarith [Int.fract_lt_one (θ / (2 * π))])
  exact ⟨_, hlt, _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
    rw [closedPoly, Nat.mod_eq_of_lt hlt]⟩

/-- A closed polygon lies in every convex set with all its vertices. -/
theorem closedPoly_mem {S : Set E} (hS : Convex ℝ S) (hm : m ≠ 0) (hv : ∀ k < m, v k ∈ S)
    (θ : ℝ) : closedPoly m v θ ∈ S := by
  obtain ⟨k, hk, t, ht, e⟩ := exists_closedPoly_eq v hm θ
  rw [e]
  exact hS.lineMap_mem (hv k hk) (hv _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))) ht

/-- The closed polygon only sees the first `m` values. -/
theorem closedPoly_congr {w : ℕ → E} (hm : m ≠ 0) (h : ∀ k < m, v k = w k) (θ : ℝ) :
    closedPoly m v θ = closedPoly m w θ := by
  have hlt := fun k => Nat.mod_lt k (Nat.pos_of_ne_zero hm)
  simp only [closedPoly, h _ (hlt _)]

/-- Affine maps carry closed polygons to closed polygons. -/
theorem closedPoly_map (f : E →ᵃ[ℝ] F) (θ : ℝ) :
    closedPoly m (fun k => f (v k)) θ = f (closedPoly m v θ) := by
  simp only [closedPoly, apply_lineMap]

/-- Subdividing every edge into `q` equal pieces does not change the closed polygon. -/
theorem closedPoly_refine (hm : m ≠ 0) {q : ℕ} (hq : q ≠ 0) (θ : ℝ) :
    closedPoly (m * q)
      (fun r => lineMap (v (r / q % m)) (v ((r / q + 1) % m)) (((r % q : ℕ) : ℝ) / q)) θ =
    closedPoly m v θ := by
  have hm' : (0 : ℝ) < m := by positivity
  have hq' : (0 : ℝ) < q := by positivity
  rw [closedPoly_eq_fract, closedPoly_eq_fract v θ]
  set x := Int.fract (θ / (2 * π))
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  set r := ⌊x * (m * q : ℕ)⌋₊ with hr
  have hy : 0 ≤ x * (m * q : ℕ) := by positivity
  have hr₁ : (r : ℝ) ≤ x * (m * q : ℕ) := Nat.floor_le hy
  have hr₂ : x * (m * q : ℕ) < r + 1 := Nat.lt_floor_add_one _
  have hrlt : r < m * q := (Nat.floor_lt hy).2 <| by
    have : (0 : ℝ) < (m * q : ℕ) := by positivity
    nlinarith
  have hk : r / q < m := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq)).2 hrlt
  have hdiv : (r : ℝ) = q * (r / q : ℕ) + (r % q : ℕ) := by exact_mod_cast (Nat.div_add_mod r q).symm
  have hmod : ((r % q : ℕ) : ℝ) + 1 ≤ q := by
    exact_mod_cast Nat.mod_lt r (Nat.pos_of_ne_zero hq)
  -- both sides lie on the edge `r / q` of the coarse polygon
  have hfine : ∀ s : ℕ, (s : ℝ) = r ∨ (s : ℝ) = r + 1 → s ≤ m * q →
      (fun i => lineMap (v (i / q % m)) (v ((i / q + 1) % m)) (((i % q : ℕ) : ℝ) / q))
          (s % (m * q)) = lineMap (v (r / q % m)) (v ((r / q + 1) % m))
          ((s : ℝ) / q - (r / q : ℕ)) := by
    intro s hs hsm
    have key : ∀ i : ℕ, i < m * q →
        lineMap (v (i / q % m)) (v ((i / q + 1) % m)) (((i % q : ℕ) : ℝ) / q) =
          polyLine m (fun k => v (k % m)) ((i : ℝ) / q) := fun i hi => by
      have hi' : (i : ℝ) / q = (i / q : ℕ) + ((i % q : ℕ) : ℝ) / q := by
        field_simp; exact_mod_cast (Nat.div_add_mod i q).symm
      have : ((i % q : ℕ) : ℝ) / q ≤ 1 := (div_le_one hq').2 (by
        exact_mod_cast (Nat.mod_lt i (Nat.pos_of_ne_zero hq)).le)
      rw [hi', polyLine_eq _ ((Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq)).2 hi)
        (le_add_of_nonneg_right (by positivity)) (by linarith), add_sub_cancel_left]
    have hline : polyLine m (fun k => v (k % m)) ((s : ℝ) / q) =
        lineMap (v (r / q % m)) (v ((r / q + 1) % m)) ((s : ℝ) / q - (r / q : ℕ)) := by
      refine polyLine_eq _ hk ?_ ?_ <;> rcases hs with e | e <;> rw [e]
      all_goals first
        | (rw [le_div_iff₀ hq']; nlinarith [(Nat.cast_nonneg (r % q) : (0 : ℝ) ≤ _)])
        | (rw [div_le_iff₀ hq']; nlinarith)
    rcases hsm.lt_or_eq with h | h
    · simpa [Nat.mod_eq_of_lt h] using (key s h).trans hline
    · rw [← hline, h, Nat.mod_self, Nat.cast_mul, mul_div_cancel_right₀ _ hq'.ne']
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [polyLine_eq _ j.lt_succ_self (by push_cast; linarith) (by push_cast; linarith)]
      simp
  beta_reduce at hfine
  rw [closedPoly_mul_two_pi _ (mul_ne_zero hm hq) hx0 hx1.le,
    closedPoly_mul_two_pi v hm hx0 hx1.le, polyLine_eq _ hrlt hr₁ hr₂.le,
    polyLine_eq (fun k => v (k % m)) hk (by
      rw [Nat.cast_mul] at hr₁ hr₂; nlinarith [(Nat.cast_nonneg (r % q) : (0 : ℝ) ≤ _)])
      (by rw [Nat.cast_mul] at hr₁ hr₂; nlinarith),
    hfine r (Or.inl rfl) hrlt.le, hfine (r + 1) (Or.inr (by push_cast; rfl)) hrlt]
  simp only [lineMap_apply_module]
  push_cast
  match_scalars <;> field_simp <;> ring

/-- A closed curve that moves little in the time of one edge is near the polygon through points
near its samples. -/
theorem dist_closedPoly_le_of_near (hm : m ≠ 0) {g : ℝ → E}
    (hper : Function.Periodic g (2 * π)) {ε ε' : ℝ}
    (hg : ∀ s t, |s - t| ≤ 2 * π / m → dist (g s) (g t) ≤ ε)
    (hv : ∀ k < m, dist (v k) (g (k / m * (2 * π))) ≤ ε') (θ : ℝ) :
    dist (closedPoly m v θ) (g θ) ≤ ε + ε' := by
  have hm' : (0 : ℝ) < m := by positivity
  have hv' : ∀ k ≤ m, dist (v (k % m)) (g (k / m * (2 * π))) ≤ ε' := fun k hk => by
    rcases hk.lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]; exact hv k h
    · subst h
      rw [Nat.mod_self, div_self hm'.ne', one_mul, ← zero_add (2 * π), hper]
      simpa using hv 0 (Nat.pos_of_ne_zero hm)
  set x := Int.fract (θ / (2 * π)) with hx
  have hgθ : g θ = g (x * (2 * π)) := by
    conv_lhs => rw [show θ = x * (2 * π) + ⌊θ / (2 * π)⌋ * (2 * π) by
      rw [hx, ← add_mul, Int.fract_add_floor, div_mul_cancel₀ _ (by positivity)]]
    exact hper.int_mul _ _
  rw [closedPoly_eq_fract, hgθ, ← hx, closedPoly_mul_two_pi v hm (Int.fract_nonneg _)
    (Int.fract_lt_one _).le]
  have hy : 0 ≤ x * m := mul_nonneg (Int.fract_nonneg _) hm'.le
  have hk : ⌊x * m⌋₊ < m := (Nat.floor_lt hy).2 (by nlinarith [Int.fract_lt_one (θ / (2 * π))])
  have h₁ := Nat.floor_le hy
  have h₂ := (Nat.lt_floor_add_one (x * m)).le
  rw [polyLine_eq _ hk h₁ h₂]
  have hnear : ∀ s : ℕ, |(s : ℝ) - x * m| ≤ 1 → s ≤ m →
      v (s % m) ∈ Metric.closedBall (g (x * (2 * π))) (ε + ε') := fun s hs hsm => by
    rw [Metric.mem_closedBall, add_comm]
    refine (dist_triangle _ (g (s / m * (2 * π))) _).trans (add_le_add (hv' s hsm) (hg _ _ ?_))
    rw [show (s : ℝ) / m * (2 * π) - x * (2 * π) = (s - x * m) * (2 * π / m) by field_simp,
      abs_mul, abs_of_pos (show 0 < 2 * π / m by positivity)]
    exact mul_le_of_le_one_left (by positivity) hs
  refine (convex_closedBall _ _).lineMap_mem (hnear _ ?_ hk.le) (hnear (⌊x * m⌋₊ + 1) ?_ hk)
    ⟨by linarith, by linarith⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

end LinkHomotopy

end

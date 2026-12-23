/-
Lemmas only: the smoothed indicators of the cubes near a vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Sector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The partition of unity of the cubes

A smooth step of width a half splits the line into the cells of the lattice, so the products of
three cell weights are a partition of unity subordinate to slightly thickened cubes.  Within
three quarters of a vertex only the weights of its eight octants are not zero, and there they
are products of the step and its complement.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The three planes. -/
def planes : Finset Plane := {.xy, .xz, .yz}

/-- Each plane is among the three. -/
@[simp] theorem mem_planes (q : Plane) : q ∈ planes := by
  cases q <;> simp [planes]

/-- The coordinate of a point along the normal of a plane. -/
def pointCoord : Plane → ℝ × ℝ × ℝ → ℝ
  | .xy, p => p.2.2
  | .xz, p => p.2.1
  | .yz, p => p.1

/-- Coordinates are smooth. -/
theorem contDiff_pointCoord (q : Plane) : ContDiff ℝ ∞ (pointCoord q) := by
  cases q
  exacts [contDiff_snd.comp contDiff_snd, contDiff_fst.comp contDiff_snd, contDiff_fst]

/-- The closed cube in space. -/
def closedCube (c : Vertex) : Set (ℝ × ℝ × ℝ) :=
  {p | ∀ q, (normalCoord q c : ℝ) ≤ pointCoord q p ∧ pointCoord q p ≤ normalCoord q c + 1}

/-- The smooth step: zero up to `-1/4`, one from `1/4`. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (2 * t + 1 / 2)

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

/-- The step is not negative. -/
theorem step_nonneg (t : ℝ) : 0 ≤ step t := Real.smoothTransition.nonneg _

/-- The step is at most one. -/
theorem step_le_one (t : ℝ) : step t ≤ 1 := Real.smoothTransition.le_one _

/-- The step is monotone. -/
theorem monotone_step : Monotone step := fun s t h =>
  Real.smoothTransition.monotone (by linarith)

/-- The step vanishes up to `-1/4`. -/
theorem step_of_le {t : ℝ} (h : t ≤ -1 / 4) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is one from `1/4`. -/
theorem step_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is symmetric. -/
theorem step_neg (t : ℝ) : step (-t) = 1 - step t := by
  have key : ∀ x : ℝ, Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := fun x => by
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
      add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, add_comm, div_eq_one_iff_eq]
    exact (Real.smoothTransition.pos_denom x).ne'
  rw [step, step, ← key]
  ring_nf

/-- The step is at least a half at the right of zero. -/
theorem half_le_step {t : ℝ} (h : 0 ≤ t) : 1 / 2 ≤ step t := by
  have h₀ := step_neg 0
  rw [neg_zero] at h₀
  linarith [monotone_step h]

/-- The step is at most a half at the left of zero. -/
theorem step_le_half {t : ℝ} (h : t ≤ 0) : step t ≤ 1 / 2 := by
  have h₀ := step_neg 0
  rw [neg_zero] at h₀
  linarith [monotone_step h]

/-- The smoothed indicator of the cell from `i` to `i + 1`. -/
def cellWeight (i : ℤ) (x : ℝ) : ℝ := step (x - i) - step (x - i - 1)

/-- Cell weights are not negative. -/
theorem cellWeight_nonneg (i : ℤ) (x : ℝ) : 0 ≤ cellWeight i x :=
  sub_nonneg.2 (monotone_step (by linarith))

/-- The weight of a cell is at least a half on it. -/
theorem half_le_cellWeight {i : ℤ} {x : ℝ} (h₁ : (i : ℝ) ≤ x) (h₂ : x ≤ i + 1) :
    1 / 2 ≤ cellWeight i x := by
  rcases le_total (x - i) (1 / 2) with h | h
  · rw [cellWeight, step_of_le (t := x - i - 1) (by linarith)]
    linarith [half_le_step (t := x - i) (by linarith)]
  · rw [cellWeight, step_of_ge (t := x - i) (by linarith)]
    linarith [step_le_half (t := x - i - 1) (by linarith)]

/-- The smoothed indicator of a cube. -/
def cubeWeight (c : Vertex) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∏ q ∈ planes, cellWeight (normalCoord q c) (pointCoord q p)

/-- Cube weights are smooth. -/
theorem contDiff_cubeWeight (c : Vertex) : ContDiff ℝ ∞ (cubeWeight c) :=
  contDiff_prod fun q _ => ((contDiff_step.comp (contDiff_id.sub contDiff_const)).sub
    (contDiff_step.comp ((contDiff_id.sub contDiff_const).sub contDiff_const))).comp
    (contDiff_pointCoord q)

/-- Cube weights are not negative. -/
theorem cubeWeight_nonneg (c : Vertex) (p : ℝ × ℝ × ℝ) : 0 ≤ cubeWeight c p :=
  prod_nonneg fun _ _ => cellWeight_nonneg _ _

/-- The weight of a cube is at least an eighth on it. -/
theorem eighth_le_cubeWeight {c : Vertex} {p : ℝ × ℝ × ℝ} (h : p ∈ closedCube c) :
    1 / 8 ≤ cubeWeight c p := by
  refine le_trans ?_ (prod_le_prod (f := fun _ : Plane => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    fun q _ => half_le_cellWeight (h q).1 (h q).2)
  simp [planes]
  norm_num

/-- A point within three quarters of a vertex. -/
def IsNear (v : Vertex) (p : ℝ × ℝ × ℝ) : Prop :=
  ∀ q, |pointCoord q p - normalCoord q v| < 3 / 4

/-- Being near a vertex is open. -/
theorem eventually_isNear {v : Vertex} {p : ℝ × ℝ × ℝ} (h : IsNear v p) :
    ∀ᶠ p' in nhds p, IsNear v p' := by
  have hq : ∀ q, ∀ᶠ p' in nhds p, |pointCoord q p' - normalCoord q v| < 3 / 4 := fun q =>
    (((contDiff_pointCoord q).continuous.sub continuous_const).abs).continuousAt.eventually_lt
      continuousAt_const (h q)
  filter_upwards [hq .xy, hq .xz, hq .yz] with p' h₁ h₂ h₃ q
  cases q
  exacts [h₁, h₂, h₃]

/-- The vertex nearest to a point. -/
def nearestVertex (p : ℝ × ℝ × ℝ) : Vertex :=
  ⟨⌊p.1 + 1 / 2⌋, ⌊p.2.1 + 1 / 2⌋, ⌊p.2.2 + 1 / 2⌋⟩

/-- A point is within a half of its nearest vertex. -/
theorem abs_sub_nearestVertex (p : ℝ × ℝ × ℝ) (q : Plane) :
    |pointCoord q p - normalCoord q (nearestVertex p)| ≤ 1 / 2 := by
  have key : ∀ t : ℝ, |t - ⌊t + 1 / 2⌋| ≤ 1 / 2 := fun t => by
    have h₁ := Int.floor_le (t + 1 / 2)
    have h₂ := Int.lt_floor_add_one (t + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  cases q <;> exact key _

/-- A point is near its nearest vertex. -/
theorem isNear_nearestVertex (p : ℝ × ℝ × ℝ) : IsNear (nearestVertex p) p := fun q =>
  (abs_sub_nearestVertex p q).trans_lt (by norm_num)

/-- The weight of a side on one axis. -/
def sideWeight (up : Bool) (t : ℝ) : ℝ := if up then step t else 1 - step t

/-- Side weights are not negative. -/
theorem sideWeight_nonneg (up : Bool) (t : ℝ) : 0 ≤ sideWeight up t := by
  cases up <;> simp [sideWeight, step_nonneg, step_le_one]

/-- The two sides share one. -/
theorem sideWeight_add (up : Bool) (t : ℝ) : sideWeight up t + sideWeight (!up) t = 1 := by
  cases up <;> simp [sideWeight]

/-- Near a lattice point only the two cells beside it have a weight. -/
theorem cellWeight_eq_zero_or {i n : ℤ} {x : ℝ} (h : |x - n| < 3 / 4) :
    cellWeight i x = 0 ∨ i = n ∨ i = n - 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  by_contra! hne
  obtain ⟨h0, hn, hn'⟩ := hne
  refine h0 ?_
  rcases lt_or_gt_of_ne hn with h' | h'
  · have hi : (i : ℝ) + 2 ≤ n := by exact_mod_cast (show i + 2 ≤ n by omega)
    rw [cellWeight, step_of_ge (by linarith), step_of_ge (by linarith), sub_self]
  · have hi : (n : ℝ) + 1 ≤ i := by exact_mod_cast (show n + 1 ≤ i by omega)
    rw [cellWeight, step_of_le (by linarith), step_of_le (by linarith), sub_self]

/-- Near a lattice point the weight of each of the two cells is the weight of its side. -/
theorem cellWeight_eq_sideWeight {n : ℤ} {x : ℝ} (h : |x - n| < 3 / 4) (up : Bool) :
    cellWeight (n - if up then 0 else 1) x = sideWeight up (x - n) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  cases up
  · simp only [Bool.false_eq_true, if_false, sideWeight, cellWeight, Int.cast_sub, Int.cast_one]
    rw [step_of_ge (by linarith)]
    ring_nf
  · simp only [if_true, sub_zero, sideWeight, cellWeight]
    rw [step_of_le (t := x - n - 1) (by linarith), sub_zero]

/-- The weight of an octant at a vertex. -/
def octantWeight (v : Vertex) (o : Octant) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∏ q ∈ planes, sideWeight (o.side q) (pointCoord q p - normalCoord q v)

/-- Octant weights are not negative. -/
theorem octantWeight_nonneg (v : Vertex) (o : Octant) (p : ℝ × ℝ × ℝ) :
    0 ≤ octantWeight v o p :=
  prod_nonneg fun _ _ => sideWeight_nonneg _ _

/-- Octant weights are smooth. -/
theorem contDiff_octantWeight (v : Vertex) (o : Octant) : ContDiff ℝ ∞ (octantWeight v o) :=
  contDiff_prod fun q _ => by
    have h : ContDiff ℝ ∞ (sideWeight (o.side q)) := by
      cases o.side q
      exacts [contDiff_const.sub contDiff_step, contDiff_step]
    exact h.comp ((contDiff_pointCoord q).sub contDiff_const)

/-- The eight octant weights share one. -/
theorem sum_octantWeight (v : Vertex) (p : ℝ × ℝ × ℝ) : ∑ o, octantWeight v o p = 1 := by
  simp [octantWeight, planes, Fintype.sum_prod_type, Octant.side, sideWeight]
  ring

/-- Near a vertex the weight of a cube there is the weight of its octant. -/
theorem cubeWeight_octantCube {v : Vertex} {p : ℝ × ℝ × ℝ} (h : IsNear v p) (o : Octant) :
    cubeWeight (octantCube v o) p = octantWeight v o p := by
  refine prod_congr rfl fun q _ => ?_
  rw [normalCoord_octantCube]
  exact cellWeight_eq_sideWeight (h q) _

/-- Near a vertex only the cubes of its octants have a weight. -/
theorem exists_eq_octantCube_of_cubeWeight_ne_zero {v c : Vertex} {p : ℝ × ℝ × ℝ}
    (h : IsNear v p) (hc : cubeWeight c p ≠ 0) : ∃ o, c = octantCube v o :=
  exists_eq_octantCube fun q =>
    (cellWeight_eq_zero_or (h q)).resolve_left (prod_ne_zero_iff.1 hc q (mem_planes q))

end FloerLinks.Lattice

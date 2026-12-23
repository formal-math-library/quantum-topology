import Canon.Lemmas.FurtherNotions.PlaneDrawing.Grid
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Approximating subsets of the plane by the grid

`FurtherNotions.gridNear r C` is the set of vertices of the grid that are less than one unit away, in
both coordinates, from the set `C` of complex numbers scaled by `r`.

* `FurtherNotions.reflTransGen_gridNear`: for a connected set `C` in the closed first quadrant, these
  vertices are connected among themselves by edges of the grid.
* `FurtherNotions.eventually_disjoint_gridNear`: disjoint compact sets have disjoint approximations once
  the scale is large.
* `FurtherNotions.finite_gridNear`: the approximation of a bounded set is finite.
-/

namespace FurtherNotions

open Filter Relation Topology

/-- The vertices of the grid at distance less than one, in both coordinates, from the set `C`
scaled by `r`. -/
def gridNear (r : ℝ) (C : Set ℂ) : Set (ℕ × ℕ) :=
  {v | ∃ x ∈ C, |r * x.re - v.1| < 1 ∧ |r * x.im - v.2| < 1}

/-- Two vertices of the set `S` that are joined by an edge of the grid. -/
def GridStep (S : Set (ℕ × ℕ)) (a b : ℕ × ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ d, gridBase d = a ∧ gridBase (gridFlip d) = b

/-- A step of the grid can be made backwards. -/
theorem GridStep.symm {S : Set (ℕ × ℕ)} {a b : ℕ × ℕ} (h : GridStep S a b) : GridStep S b a := by
  obtain ⟨ha, hb, d, rfl, rfl⟩ := h
  exact ⟨hb, ha, gridFlip d, rfl, by rw [involutive_gridFlip]⟩

/-- A step in a set of vertices is a step in every larger set. -/
theorem GridStep.mono {S S' : Set (ℕ × ℕ)} (hS : S ⊆ S') {a b : ℕ × ℕ} (h : GridStep S a b) :
    GridStep S' a b :=
  ⟨hS h.1, hS h.2.1, h.2.2⟩

/-- Walks in a set of vertices of the grid are walks in every larger set. -/
theorem reflTransGen_gridStep_mono {S S' : Set (ℕ × ℕ)} (hS : S ⊆ S') {a b : ℕ × ℕ}
    (h : ReflTransGen (GridStep S) a b) : ReflTransGen (GridStep S') a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (hbc.mono hS)

/-- Walks in a set of vertices of the grid can be reversed. -/
theorem reflTransGen_gridStep_symm {S : Set (ℕ × ℕ)} {a b : ℕ × ℕ}
    (h : ReflTransGen (GridStep S) a b) : ReflTransGen (GridStep S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head hbc.symm ih

/-- Numbers of the grid at distance less than one from a real number are equal or neighbours. -/
theorem eq_or_eq_succ_of_abs_sub_lt {t : ℝ} {a b : ℕ} (ha : |t - a| < 1) (hb : |t - b| < 1) :
    a = b ∨ a = b + 1 ∨ b = a + 1 := by
  rw [abs_sub_lt_iff] at ha hb
  have h1 : (a : ℝ) < b + 2 := by linarith
  have h2 : (b : ℝ) < a + 2 := by linarith
  have h3 : a < b + 2 := by exact_mod_cast h1
  have h4 : b < a + 2 := by exact_mod_cast h2
  omega

/-- The vertices of the grid close to one point are connected among themselves. -/
theorem reflTransGen_of_near {S : Set (ℕ × ℕ)} {s t : ℝ}
    (hS : ∀ v : ℕ × ℕ, |s - v.1| < 1 → |t - v.2| < 1 → v ∈ S) {v w : ℕ × ℕ}
    (hv1 : |s - v.1| < 1) (hv2 : |t - v.2| < 1) (hw1 : |s - w.1| < 1) (hw2 : |t - w.2| < 1) :
    ReflTransGen (GridStep S) v w := by
  obtain ⟨a, b⟩ := v
  obtain ⟨a', b'⟩ := w
  have h1 : ReflTransGen (GridStep S) (a, b) (a', b) := by
    rcases eq_or_eq_succ_of_abs_sub_lt hv1 hw1 with h | h | h
    · simp only at h
      rw [h]
    · simp only at h
      subst h
      exact .single ⟨hS _ hv1 hv2, hS (a', b) hw1 hv2, (((a', b), false), true), rfl, rfl⟩
    · simp only at h
      subst h
      exact .single ⟨hS _ hv1 hv2, hS (a + 1, b) hw1 hv2, (((a, b), false), false), rfl, rfl⟩
  refine h1.trans ?_
  rcases eq_or_eq_succ_of_abs_sub_lt hv2 hw2 with h | h | h
  · simp only at h
    rw [h]
  · simp only at h
    subst h
    exact .single ⟨hS (a', b' + 1) hw1 hv2, hS _ hw1 hw2, (((a', b'), true), true), rfl, rfl⟩
  · simp only at h
    subst h
    exact .single ⟨hS (a', b) hw1 hv2, hS _ hw1 hw2, (((a', b), true), false), rfl, rfl⟩

/-- The vertex of the grid to the lower left of a scaled point. -/
noncomputable def gridFloor (r : ℝ) (x : ℂ) : ℕ × ℕ := (⌊r * x.re⌋₊, ⌊r * x.im⌋₊)

/-- A non-negative number is less than one away from its integral part. -/
theorem abs_sub_natFloor_lt {t : ℝ} (ht : 0 ≤ t) : |t - ⌊t⌋₊| < 1 := by
  have h1 := Nat.floor_le ht
  have h2 := Nat.lt_floor_add_one t
  rw [abs_lt]
  constructor <;> linarith

/-- The vertex to the lower left of a point of a set approximates the set. -/
theorem gridFloor_mem_gridNear {r : ℝ} (hr : 0 ≤ r) {C : Set ℂ} {x : ℂ} (hx : x ∈ C)
    (h0 : 0 ≤ x.re ∧ 0 ≤ x.im) : gridFloor r x ∈ gridNear r C :=
  ⟨x, hx, abs_sub_natFloor_lt (mul_nonneg hr h0.1), abs_sub_natFloor_lt (mul_nonneg hr h0.2)⟩

/-- **Connected sets have connected approximations.** -/
theorem reflTransGen_gridNear {r : ℝ} (hr : 0 ≤ r) {C : Set ℂ} (hC : IsPreconnected C)
    (h0 : ∀ x ∈ C, 0 ≤ x.re ∧ 0 ≤ x.im) {v w : ℕ × ℕ} (hv : v ∈ gridNear r C)
    (hw : w ∈ gridNear r C) : ReflTransGen (GridStep (gridNear r C)) v w := by
  have near : ∀ x ∈ C, ∀ v : ℕ × ℕ, |r * x.re - v.1| < 1 → |r * x.im - v.2| < 1 →
      ReflTransGen (GridStep (gridNear r C)) v (gridFloor r x) := fun x hx v h1 h2 =>
    reflTransGen_of_near (S := gridNear r C) (fun v h3 h4 => ⟨x, hx, h3, h4⟩) h1 h2
      (abs_sub_natFloor_lt (mul_nonneg hr (h0 x hx).1))
      (abs_sub_natFloor_lt (mul_nonneg hr (h0 x hx).2))
  obtain ⟨x, hx, hv1, hv2⟩ := hv
  obtain ⟨y, hy, hw1, hw2⟩ := hw
  refine (near x hx v hv1 hv2).trans (.trans ?_ (reflTransGen_gridStep_symm (near y hy w hw1 hw2)))
  refine hC.induction₂ (fun x y => ReflTransGen (GridStep (gridNear r C)) (gridFloor r x)
    (gridFloor r y)) (fun x hx => ?_) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    (fun _ _ _ _ h => reflTransGen_gridStep_symm h) hx hy
  have c1 : ContinuousAt (fun y : ℂ => |r * y.re - (gridFloor r x).1|) x := by fun_prop
  have c2 : ContinuousAt (fun y : ℂ => |r * y.im - (gridFloor r x).2|) x := by fun_prop
  have e1 := c1.eventually_lt continuousAt_const (abs_sub_natFloor_lt (mul_nonneg hr (h0 x hx).1))
  have e2 := c2.eventually_lt continuousAt_const (abs_sub_natFloor_lt (mul_nonneg hr (h0 x hx).2))
  filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2,
    self_mem_nhdsWithin] with y h1 h2 hy
  exact near y hy _ h1 h2

/-- **Disjoint compact sets have disjoint approximations** once the scale is large. -/
theorem eventually_disjoint_gridNear {C C' : Set ℂ} (hC : IsCompact C) (hC' : IsCompact C')
    (h : Disjoint C C') : ∀ᶠ r : ℝ in atTop, Disjoint (gridNear r C) (gridNear r C') := by
  obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist hC hC'.isClosed h
  have hδ' : (0 : ℝ) < δ := hδ
  filter_upwards [eventually_gt_atTop (4 / (δ : ℝ)), eventually_gt_atTop (0 : ℝ)] with r hr hr0
  rw [Set.disjoint_left]
  rintro v ⟨x, hx, hx1, hx2⟩ ⟨y, hy, hy1, hy2⟩
  have h1 := hd x hx y hy
  rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal,
    dist_eq_norm] at h1
  have h2 : ‖x - y‖ ≤ |x.re - y.re| + |x.im - y.im| := by
    have := Complex.norm_le_abs_re_add_abs_im (x - y)
    simpa using this
  rw [abs_sub_lt_iff] at hx1 hx2 hy1 hy2
  have h3 : r * |x.re - y.re| < 2 := by
    rw [← abs_of_pos hr0, ← abs_mul, mul_sub, abs_lt]
    constructor <;> linarith
  have h4 : r * |x.im - y.im| < 2 := by
    rw [← abs_of_pos hr0, ← abs_mul, mul_sub, abs_lt]
    constructor <;> linarith
  have h5 : 4 < r * δ := by rwa [div_lt_iff₀ hδ'] at hr
  have h6 : r * δ < r * (|x.re - y.re| + |x.im - y.im|) :=
    mul_lt_mul_of_pos_left (h1.trans_le h2) hr0
  rw [mul_add] at h6
  linarith

/-- The approximation of a bounded set is finite. -/
theorem finite_gridNear {r : ℝ} (hr : 0 ≤ r) {C : Set ℂ} (hC : Bornology.IsBounded C) :
    (gridNear r C).Finite := by
  obtain ⟨R, hR⟩ := hC.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (r * R + 1)
  refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨a, b⟩ ⟨x, hx, h1, h2⟩
  rw [abs_sub_lt_iff] at h1 h2
  have h3 : r * x.re ≤ r * R :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm x).trans (hR x hx)) hr
  have h4 : r * x.im ≤ r * R :=
    mul_le_mul_of_nonneg_left ((Complex.im_le_norm x).trans (hR x hx)) hr
  have h5 : (a : ℝ) ≤ N := by simp only at h1; linarith
  have h6 : (b : ℝ) ≤ N := by simp only at h2; linarith
  exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩

end FurtherNotions

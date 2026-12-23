/-
A finite test for the disjointness of interpolated polygons with natural coordinates.
-/
import Canon.Lemmas.LinkHomotopy.Decide.ClosedPolygon
import Canon.Knot.LinkHomotopy

/-!
# The grid test

Polygons with natural coordinates are coded by lists of vertices.  Two families with equally
many vertices in each component are interpolated straight, vertex by vertex.  The test
`LinkHomotopy.StepOK` compares two different components at finitely many grid times and grid
parameters with a margin: it implies that the interpolation is a link homotopy, and it holds for a
fine grid as soon as the interpolation keeps different components disjoint.

## Main results

* `LinkHomotopy.StepOK.linkHomotopic`: soundness.
* `LinkHomotopy.exists_stepOK`: completeness.
-/

open Set AffineMap Real

noncomputable section

namespace LinkHomotopy

/-- A vertex with natural coordinates. -/
abbrev Vertex : Type := ℕ × ℕ × ℕ

/-- The point of `ℝ³` of a vertex. -/
def vec (v : Vertex) : ℝ × ℝ × ℝ := ((v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ))

/-- The closed polygon of a list of vertices. -/
def gridCurve (c : List Vertex) : ℝ → ℝ × ℝ × ℝ :=
  closedPoly c.length fun k => vec (c.getD k 0)

/-- The components of a list of polygons. -/
def gridComponents (n : ℕ) (C : List (List Vertex)) (i : Fin n) : ℝ → ℝ × ℝ × ℝ :=
  gridCurve (C.getD i [])

/-- `N²` times the coordinate of the bilinear interpolation at the grid point `(a/N, b/N)`. -/
def bil (N a b v₀ v₁ w₀ w₁ : ℕ) : ℕ :=
  (N - a) * ((N - b) * v₀ + b * v₁) + a * ((N - b) * w₀ + b * w₁)

/-- The natural numbers differ by more than `d`. -/
def Far (d x y : ℕ) : Prop := x + d < y ∨ y + d < x

/-- The two bilinear interpolations, at the grid points `(a/N, b/N)` and `(a/N, b'/N)`, of the
edges `v₀v₁ → w₀w₁` and `x₀x₁ → y₀y₁` differ in a coordinate by more than the margin. -/
def FarVertex (N M a b b' : ℕ) (v₀ v₁ w₀ w₁ x₀ x₁ y₀ y₁ : Vertex) : Prop :=
  Far (4 * M * N) (bil N a b v₀.1 v₁.1 w₀.1 w₁.1) (bil N a b' x₀.1 x₁.1 y₀.1 y₁.1) ∨
  Far (4 * M * N) (bil N a b v₀.2.1 v₁.2.1 w₀.2.1 w₁.2.1)
    (bil N a b' x₀.2.1 x₁.2.1 y₀.2.1 y₁.2.1) ∨
  Far (4 * M * N) (bil N a b v₀.2.2 v₁.2.2 w₀.2.2 w₁.2.2)
    (bil N a b' x₀.2.2 x₁.2.2 y₀.2.2 y₁.2.2)

/-- All coordinates of the vertex are at most `M`. -/
def Bounded (M : ℕ) (v : Vertex) : Prop := v.1 ≤ M ∧ v.2.1 ≤ M ∧ v.2.2 ≤ M

/-- The grid test for the straight interpolation from the polygons `C` to the polygons `C'`. -/
def StepOK (N M : ℕ) (C C' : List (List Vertex)) : Prop :=
  N ≠ 0 ∧ C.length = C'.length ∧
  (∀ i < C.length, (C.getD i []).length = (C'.getD i []).length ∧
    ∀ k < (C.getD i []).length,
      Bounded M ((C.getD i []).getD k 0) ∧ Bounded M ((C'.getD i []).getD k 0)) ∧
  ∀ i < C.length, ∀ j < C.length, i ≠ j →
    ∀ k < (C.getD i []).length, ∀ l < (C.getD j []).length,
    ∀ a < N + 1, ∀ b < N + 1, ∀ b' < N + 1,
      FarVertex N M a b b'
        ((C.getD i []).getD k 0) ((C.getD i []).getD ((k + 1) % (C.getD i []).length) 0)
        ((C'.getD i []).getD k 0) ((C'.getD i []).getD ((k + 1) % (C.getD i []).length) 0)
        ((C.getD j []).getD l 0) ((C.getD j []).getD ((l + 1) % (C.getD j []).length) 0)
        ((C'.getD j []).getD l 0) ((C'.getD j []).getD ((l + 1) % (C.getD j []).length) 0)

/-- The bilinear interpolation of four numbers. -/
def bilReal (u t v₀ v₁ w₀ w₁ : ℝ) : ℝ :=
  (1 - u) * ((1 - t) * v₀ + t * v₁) + u * ((1 - t) * w₀ + t * w₁)

/-- The grid value is `N²` times the bilinear interpolation at the grid point. -/
theorem cast_bil {N a b : ℕ} (hN : N ≠ 0) (ha : a ≤ N) (hb : b ≤ N) (v₀ v₁ w₀ w₁ : ℕ) :
    (bil N a b v₀ v₁ w₀ w₁ : ℝ) = bilReal (a / N) (b / N) v₀ v₁ w₀ w₁ * (N : ℝ) ^ 2 := by
  rw [bil, bilReal]
  push_cast [Nat.cast_sub ha, Nat.cast_sub hb]
  field_simp

/-- Bilinear interpolation of numbers in `[0, M]` is `M`-Lipschitz in each parameter. -/
theorem abs_bilReal_sub_le {u t u' t' M v₀ v₁ w₀ w₁ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hv₀ : v₀ ∈ Icc 0 M) (hv₁ : v₁ ∈ Icc 0 M) (hw₀ : w₀ ∈ Icc 0 M)
    (hw₁ : w₁ ∈ Icc 0 M) :
    |bilReal u t v₀ v₁ w₀ w₁ - bilReal u' t' v₀ v₁ w₀ w₁| ≤ M * |u - u'| + M * |t - t'| := by
  have hc : ∀ x y z : ℝ, z ∈ Icc (0 : ℝ) 1 → x ∈ Icc 0 M → y ∈ Icc 0 M →
      (1 - z) * x + z * y ∈ Icc 0 M := fun x y z hz hx hy =>
    ⟨add_nonneg (mul_nonneg (by linarith [hz.2]) hx.1) (mul_nonneg hz.1 hy.1),
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 1 - z by linarith [hz.2]),
        mul_le_mul_of_nonneg_left hy.2 hz.1]⟩
  have e : bilReal u t v₀ v₁ w₀ w₁ - bilReal u' t' v₀ v₁ w₀ w₁ =
      (((1 - t') * w₀ + t' * w₁) - ((1 - t') * v₀ + t' * v₁)) * (u - u') +
        ((1 - u) * (v₁ - v₀) + u * (w₁ - w₀)) * (t - t') := by
    simp only [bilReal]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  · have h1 := hc _ _ _ ht' hw₀ hw₁
    have h2 := hc _ _ _ ht' hv₀ hv₁
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  · refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show -M ≤ v₁ - v₀ by linarith [hv₁.1, hv₀.2])
        (show 0 ≤ 1 - u by linarith [hu.2]),
        mul_le_mul_of_nonneg_left (show -M ≤ w₁ - w₀ by linarith [hw₁.1, hw₀.2]) hu.1]
    · nlinarith [mul_le_mul_of_nonneg_left (show v₁ - v₀ ≤ M by linarith [hv₁.2, hv₀.1])
        (show 0 ≤ 1 - u by linarith [hu.2]),
        mul_le_mul_of_nonneg_left (show w₁ - w₀ ≤ M by linarith [hw₁.2, hw₀.1]) hu.1]

/-- A grid value far from another keeps the interpolations apart nearby. -/
theorem bilReal_ne_of_far {N M a b b' : ℕ} (hN : N ≠ 0) (ha : a ≤ N) (hb : b ≤ N) (hb' : b' ≤ N)
    {v₀ v₁ w₀ w₁ x₀ x₁ y₀ y₁ : ℕ} (hv : v₀ ≤ M ∧ v₁ ≤ M ∧ w₀ ≤ M ∧ w₁ ≤ M)
    (hx : x₀ ≤ M ∧ x₁ ≤ M ∧ y₀ ≤ M ∧ y₁ ≤ M)
    (h : Far (4 * M * N) (bil N a b v₀ v₁ w₀ w₁) (bil N a b' x₀ x₁ y₀ y₁)) {u t t' : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hua : |u - a / N| ≤ 1 / N) (htb : |t - b / N| ≤ 1 / N)
    (htb' : |t' - b' / N| ≤ 1 / N) :
    bilReal u t v₀ v₁ w₀ w₁ ≠ bilReal u t' x₀ x₁ y₀ y₁ := by
  intro e
  have hN' : (0 : ℝ) < N := by positivity
  have mem : ∀ {v : ℕ}, v ≤ M → (v : ℝ) ∈ Icc (0 : ℝ) M := fun hv =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hv⟩
  have unit : ∀ {c : ℕ}, c ≤ N → (c : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun hc =>
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hc)⟩
  have h1 := abs_bilReal_sub_le (t := t) (u' := a / N) hu (unit hb) (mem hv.1) (mem hv.2.1)
    (mem hv.2.2.1) (mem hv.2.2.2)
  have h2 := abs_bilReal_sub_le (t := t') (u' := a / N) hu (unit hb') (mem hx.1) (mem hx.2.1)
    (mem hx.2.2.1) (mem hx.2.2.2)
  rw [e] at h1
  have key : |bilReal (a / N) (b / N) v₀ v₁ w₀ w₁ - bilReal (a / N) (b' / N) x₀ x₁ y₀ y₁| ≤
      4 * M / N := by
    have hb1 : (M : ℝ) * |u - a / N| ≤ M / N := (mul_le_mul_of_nonneg_left hua (by positivity)).trans_eq (mul_one_div _ _)
    have hb2 : (M : ℝ) * |t - b / N| ≤ M / N := (mul_le_mul_of_nonneg_left htb (by positivity)).trans_eq (mul_one_div _ _)
    have hb3 : (M : ℝ) * |t' - b' / N| ≤ M / N := (mul_le_mul_of_nonneg_left htb' (by positivity)).trans_eq (mul_one_div _ _)
    have hM : 4 * (M : ℝ) / N = M / N + M / N + (M / N + M / N) := by ring
    refine (abs_sub_le _ (bilReal u t' x₀ x₁ y₀ y₁) _).trans ?_
    rw [abs_sub_comm]
    linarith
  have hkey : |(bil N a b v₀ v₁ w₀ w₁ : ℝ) - bil N a b' x₀ x₁ y₀ y₁| ≤ 4 * M * N := by
    rw [cast_bil hN ha hb, cast_bil hN ha hb', ← sub_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < (N : ℝ) ^ 2 by positivity)]
    refine (mul_le_mul_of_nonneg_right key (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨h3, h4⟩ := abs_le.1 hkey
  rcases h with h | h
  · have h' : ((bil N a b v₀ v₁ w₀ w₁ + 4 * M * N : ℕ) : ℝ) < bil N a b' x₀ x₁ y₀ y₁ := by
      exact_mod_cast h
    push_cast at h'; linarith
  · have h' : ((bil N a b' x₀ x₁ y₀ y₁ + 4 * M * N : ℕ) : ℝ) < bil N a b v₀ v₁ w₀ w₁ := by
      exact_mod_cast h
    push_cast at h'; linarith

/-- The edges of two polygons at equal times, interpolated. -/
theorem lineMap_lineMap_vec (u t : ℝ) (v₀ v₁ w₀ w₁ : Vertex) :
    lineMap (lineMap (vec v₀) (vec v₁) t) (lineMap (vec w₀) (vec w₁) t) u =
      (bilReal u t v₀.1 v₁.1 w₀.1 w₁.1, bilReal u t v₀.2.1 v₁.2.1 w₀.2.1 w₁.2.1,
        bilReal u t v₀.2.2 v₁.2.2 w₀.2.2 w₁.2.2) := by
  simp [vec, lineMap_apply_module, bilReal]

/-- A point of the straight interpolation of two polygons with equally many vertices. -/
theorem exists_gridCurve_eq {c c' : List Vertex} (h : c.length = c'.length) (hc : c.length ≠ 0)
    (θ : ℝ) : ∃ k < c.length, ∃ t ∈ Icc (0 : ℝ) 1, ∀ u : ℝ,
      lineMap (gridCurve c θ) (gridCurve c' θ) u =
        lineMap (lineMap (vec (c.getD k 0)) (vec (c.getD ((k + 1) % c.length) 0)) t)
          (lineMap (vec (c'.getD k 0)) (vec (c'.getD ((k + 1) % c.length) 0)) t) u := by
  refine ⟨_, Nat.mod_lt ⌊Int.fract (θ / (2 * π)) * c.length⌋₊ (Nat.pos_of_ne_zero hc),
    Int.fract (Int.fract (θ / (2 * π)) * c.length),
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun u => ?_⟩
  rw [gridCurve, gridCurve, closedPoly, closedPoly, ← h, Nat.mod_add_mod]

/-- The straight interpolation of a family passing the grid test keeps components disjoint. -/
theorem StepOK.disjoint {N M : ℕ} {C C' : List (List Vertex)} (h : StepOK N M C C')
    {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (hij : i ≠ j)
    (hi0 : (C.getD i []).length ≠ 0) (hj0 : (C.getD j []).length ≠ 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (s s' : ℝ) :
    lineMap (gridCurve (C.getD i []) s) (gridCurve (C'.getD i []) s) u ≠
      lineMap (gridCurve (C.getD j []) s') (gridCurve (C'.getD j []) s') u := by
  obtain ⟨hN, -, hlen, hfar⟩ := h
  have hN' : (0 : ℝ) < N := by positivity
  obtain ⟨k, hk, t, ht, e⟩ := exists_gridCurve_eq (hlen i hi).1 hi0 s
  obtain ⟨l, hl, t', ht', e'⟩ := exists_gridCurve_eq (hlen j hj).1 hj0 s'
  rw [e, e', lineMap_lineMap_vec, lineMap_lineMap_vec]
  have near : ∀ x ∈ Icc (0 : ℝ) 1, ⌊x * N⌋₊ < N + 1 ∧ |x - (⌊x * N⌋₊ : ℝ) / N| ≤ 1 / N :=
    fun x hx => by
      have h1 := Nat.floor_le (show 0 ≤ x * N from mul_nonneg hx.1 hN'.le)
      have h2 := Nat.lt_floor_add_one (x * N)
      refine ⟨Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_left hN'.le hx.2)), ?_⟩
      rw [show x - (⌊x * N⌋₊ : ℝ) / N = (x * N - ⌊x * N⌋₊) / N by field_simp, abs_div,
        abs_of_pos hN', div_le_div_iff_of_pos_right hN', abs_le]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨ha, hua⟩ := near u hu
  obtain ⟨hb, htb⟩ := near t ht
  obtain ⟨hb', htb'⟩ := near t' ht'
  have hk' : (k + 1) % (C.getD i []).length < (C.getD i []).length := Nat.mod_lt _ (by omega)
  have hl' : (l + 1) % (C.getD j []).length < (C.getD j []).length := Nat.mod_lt _ (by omega)
  obtain ⟨⟨a1, a2, a3⟩, ⟨c1, c2, c3⟩⟩ := (hlen i hi).2 k hk
  obtain ⟨⟨b1, b2, b3⟩, ⟨d1, d2, d3⟩⟩ := (hlen i hi).2 _ hk'
  obtain ⟨⟨p1, p2, p3⟩, ⟨r1, r2, r3⟩⟩ := (hlen j hj).2 l hl
  obtain ⟨⟨q1, q2, q3⟩, ⟨s1, s2, s3⟩⟩ := (hlen j hj).2 _ hl'
  intro heq
  obtain ⟨e1, e23⟩ := Prod.mk.inj heq
  obtain ⟨e2, e3⟩ := Prod.mk.inj e23
  rcases hfar i hi j hj hij k hk l hl _ ha _ hb _ hb' with f | f | f
  · exact bilReal_ne_of_far hN (by omega) (by omega) (by omega) ⟨a1, b1, c1, d1⟩
      ⟨p1, q1, r1, s1⟩ f hu hua htb htb' e1
  · exact bilReal_ne_of_far hN (by omega) (by omega) (by omega) ⟨a2, b2, c2, d2⟩
      ⟨p2, q2, r2, s2⟩ f hu hua htb htb' e2
  · exact bilReal_ne_of_far hN (by omega) (by omega) (by omega) ⟨a3, b3, c3, d3⟩
      ⟨p3, q3, r3, s3⟩ f hu hua htb htb' e3

/-- **Soundness of the grid test.** -/
theorem StepOK.linkHomotopic {N M n : ℕ} {C C' : List (List Vertex)} (h : StepOK N M C C')
    (hn : C.length = n) (h0 : ∀ i < n, (C.getD i []).length ≠ 0) :
    Knot.LinkHomotopic (gridComponents n C) (gridComponents n C') := by
  refine ⟨fun i w => lineMap (gridComponents n C i w.2) (gridComponents n C' i w.2) w.1,
    fun i => ?_, fun i u t => ?_, fun i t => lineMap_apply_zero _ _,
    fun i t => lineMap_apply_one _ _, fun u hu i j hij s t => ?_⟩
  · simp only [lineMap_apply_module, gridComponents, gridCurve]
    have := continuous_closedPoly (m := (C.getD i []).length)
      fun k => vec ((C.getD i []).getD k 0)
    have := continuous_closedPoly (m := (C'.getD i []).length)
      fun k => vec ((C'.getD i []).getD k 0)
    fun_prop
  · simp [gridComponents, gridCurve, closedPoly_add_two_pi]
  · exact h.disjoint (hn ▸ i.2) (hn ▸ j.2) (Fin.val_ne_of_ne hij) (h0 i i.2) (h0 j j.2) hu s t

/-- Two continuous families of closed curves that stay disjoint keep a positive distance. -/
theorem exists_pos_forall_le_dist {X : Type*} [MetricSpace X] {f g : ℝ → ℝ → X}
    (hf : Continuous fun w : ℝ × ℝ => f w.1 w.2) (hg : Continuous fun w : ℝ × ℝ => g w.1 w.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, f u s ≠ g u t) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (2 * π), ∀ t ∈ Icc (0 : ℝ) (2 * π),
      δ ≤ dist (f u s) (g u t) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous fun w : ℝ × ℝ × ℝ => dist (f w.1 w.2.1) (g w.1 w.2.2) :=
    (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
      (hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨δ, hδ, hle⟩ :=
    hK.exists_forall_le' hc.continuousOn fun w hw => dist_pos.2 (h w.1 hw.1 w.2.1 w.2.2)
  exact ⟨δ, hδ, fun u hu s hs t ht => hle (u, s, t) ⟨hu, hs, ht⟩⟩

/-- **Completeness of the grid test.**  If the straight interpolation keeps different components
disjoint, some grid shows it. -/
theorem exists_stepOK {C C' : List (List Vertex)} (hCC : C.length = C'.length)
    (hlen : ∀ i < C.length, (C.getD i []).length = (C'.getD i []).length)
    (h : ∀ i < C.length, ∀ j < C.length, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      lineMap (gridCurve (C.getD i []) s) (gridCurve (C'.getD i []) s) u ≠
        lineMap (gridCurve (C.getD j []) t) (gridCurve (C'.getD j []) t) u) :
    ∃ N M, StepOK N M C C' := by
  classical
  let size : Vertex → ℕ := fun v => v.1 + v.2.1 + v.2.2
  let M : ℕ := ∑ i ∈ Finset.range C.length, ∑ k ∈ Finset.range (C.getD i []).length,
    (size ((C.getD i []).getD k 0) + size ((C'.getD i []).getD k 0))
  have hM : ∀ i < C.length, ∀ k < (C.getD i []).length,
      Bounded M ((C.getD i []).getD k 0) ∧ Bounded M ((C'.getD i []).getD k 0) := fun i hi k hk => by
    have h1 := Finset.single_le_sum
      (f := fun k => size ((C.getD i []).getD k 0) + size ((C'.getD i []).getD k 0))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
    have h2 := Finset.single_le_sum
      (f := fun i => ∑ k ∈ Finset.range (C.getD i []).length,
        (size ((C.getD i []).getD k 0) + size ((C'.getD i []).getD k 0)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [size, M] at h1 h2 ⊢ <;> omega
  -- the straight interpolation as a function of time and parameter
  let G : ℕ → ℝ → ℝ → ℝ × ℝ × ℝ := fun i u s =>
    lineMap (gridCurve (C.getD i []) s) (gridCurve (C'.getD i []) s) u
  have hG : ∀ i, Continuous fun w : ℝ × ℝ => G i w.1 w.2 := fun i => by
    simp only [G, lineMap_apply_module, gridCurve]
    have := continuous_closedPoly (m := (C.getD i []).length)
      fun k => vec ((C.getD i []).getD k 0)
    have := continuous_closedPoly (m := (C'.getD i []).length)
      fun k => vec ((C'.getD i []).getD k 0)
    fun_prop
  have hδ : ∀ i j, ∃ δ > 0, i < C.length → j < C.length → i ≠ j →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) (2 * π), ∀ t ∈ Icc (0 : ℝ) (2 * π),
        δ ≤ ‖G i u s - G j u t‖ := fun i j => by
    by_cases hij : i < C.length ∧ j < C.length ∧ i ≠ j
    · obtain ⟨δ, hδ, hle⟩ := exists_pos_forall_le_dist (hG i) (hG j)
        fun u hu s t => h i hij.1 j hij.2.1 hij.2.2 u hu s t
      exact ⟨δ, hδ, fun _ _ _ u hu s hs t ht => dist_eq_norm (G i u s) _ ▸ hle u hu s hs t ht⟩
    · exact ⟨1, one_pos, fun a b c => absurd ⟨a, b, c⟩ hij⟩
  choose δ hδpos hδle using hδ
  obtain ⟨N, hN⟩ := exists_nat_gt
    (∑ i ∈ Finset.range C.length, ∑ j ∈ Finset.range C.length, 4 * (M : ℝ) / δ i j)
  refine ⟨N + 1, M, Nat.succ_ne_zero _, hCC, fun i hi => ⟨hlen i hi, hM i hi⟩,
    fun i hi j hj hij k hk l hl a ha b hb b' hb' => ?_⟩
  have hbound : 4 * (M : ℝ) / δ i j < (N + 1 : ℕ) := by
    have hnn : ∀ i j, (0 : ℝ) ≤ 4 * M / δ i j := fun i j => div_nonneg (by positivity) (hδpos i j).le
    have h1 := Finset.single_le_sum (f := fun j => 4 * (M : ℝ) / δ i j) (fun j _ => hnn i j)
      (Finset.mem_range.2 hj)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range C.length,
      4 * (M : ℝ) / δ i j) (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_range.2 hi)
    push_cast; linarith
  have hN1 : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hgrid : ∀ {i' : ℕ}, i' < C.length → ∀ {k'}, k' < (C.getD i' []).length → ∀ {c}, c < N + 2 →
      ∃ s ∈ Icc (0 : ℝ) (2 * π), ∀ u : ℝ, G i' u s =
        lineMap (lineMap (vec ((C.getD i' []).getD k' 0))
            (vec ((C.getD i' []).getD ((k' + 1) % (C.getD i' []).length) 0)) ((c : ℝ) / (N + 1 : ℕ)))
          (lineMap (vec ((C'.getD i' []).getD k' 0))
            (vec ((C'.getD i' []).getD ((k' + 1) % (C.getD i' []).length) 0))
              ((c : ℝ) / (N + 1 : ℕ))) u := by
    intro i' hi' k' hk' c hc
    set m := (C.getD i' []).length with hm
    have hm' : (0 : ℝ) < m := by have : 0 < m := by omega
                                 positivity
    have hm0 : m ≠ 0 := by omega
    have hc1 : (c : ℝ) / (N + 1 : ℕ) ≤ 1 :=
      (div_le_one hN1).2 (by exact_mod_cast Nat.lt_succ_iff.1 hc)
    have hk1 : (k' : ℝ) + 1 ≤ m := by exact_mod_cast hk'
    set t : ℝ := (c : ℝ) / (N + 1 : ℕ) with ht
    have ht0 : 0 ≤ t := by positivity
    refine ⟨(k' + t) / m * (2 * π), ⟨by positivity, ?_⟩, fun u => ?_⟩
    · refine mul_le_of_le_one_left (by positivity) ((div_le_one hm').2 (by linarith))
    · have hx0 : 0 ≤ ((k' : ℝ) + t) / m := by positivity
      have hx1 : ((k' : ℝ) + t) / m ≤ 1 := (div_le_one hm').2 (by linarith)
      simp only [G, gridCurve, ← hlen i' hi', ← hm]
      rw [closedPoly_mul_two_pi _ hm0 hx0 hx1, closedPoly_mul_two_pi _ hm0 hx0 hx1,
        div_mul_cancel₀ _ hm'.ne', polyLine_eq _ hk' (by linarith) (by linarith),
        polyLine_eq _ hk' (by linarith) (by linarith), add_sub_cancel_left, Nat.mod_eq_of_lt hk']
  obtain ⟨s, hs, es⟩ := hgrid hi hk hb
  obtain ⟨t, ht, et⟩ := hgrid hj hl hb'
  have hu : (a : ℝ) / (N + 1 : ℕ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN1).2 (by exact_mod_cast Nat.lt_succ_iff.1 ha)⟩
  have key := hδle i j hi hj hij _ hu s hs t ht
  rw [es, et, lineMap_lineMap_vec, lineMap_lineMap_vec] at key
  have hmargin : 4 * (M : ℝ) * (N + 1 : ℕ) < δ i j * ((N + 1 : ℕ) : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (hδpos i j)] at hbound
    nlinarith
  -- the largest coordinate of the difference exceeds the margin
  by_contra hno
  simp only [FarVertex, Far, not_or, not_lt] at hno
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, z1, z2⟩ := hno
  have conv : ∀ (v₀ v₁ w₀ w₁ x₀ x₁ y₀ y₁ : ℕ),
      bil (N + 1) a b' x₀ x₁ y₀ y₁ ≤ bil (N + 1) a b v₀ v₁ w₀ w₁ + 4 * M * (N + 1) →
      bil (N + 1) a b v₀ v₁ w₀ w₁ ≤ bil (N + 1) a b' x₀ x₁ y₀ y₁ + 4 * M * (N + 1) →
      |bilReal ((a : ℝ) / (N + 1 : ℕ)) ((b : ℝ) / (N + 1 : ℕ)) v₀ v₁ w₀ w₁ -
        bilReal ((a : ℝ) / (N + 1 : ℕ)) ((b' : ℝ) / (N + 1 : ℕ)) x₀ x₁ y₀ y₁| < δ i j := by
    intro v₀ v₁ w₀ w₁ x₀ x₁ y₀ y₁ h1 h2
    have h1' : ((bil (N + 1) a b' x₀ x₁ y₀ y₁ : ℕ) : ℝ) ≤
        ((bil (N + 1) a b v₀ v₁ w₀ w₁ + 4 * M * (N + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h2' : ((bil (N + 1) a b v₀ v₁ w₀ w₁ : ℕ) : ℝ) ≤
        ((bil (N + 1) a b' x₀ x₁ y₀ y₁ + 4 * M * (N + 1) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_add, Nat.cast_mul (4 * M), Nat.cast_mul, Nat.cast_ofNat,
      cast_bil (Nat.succ_ne_zero N) (by omega) (by omega),
      cast_bil (Nat.succ_ne_zero N) (by omega) (by omega)] at h1' h2'
    rw [abs_lt]
    constructor <;>
      refine lt_of_mul_lt_mul_right ?_ (sq_nonneg ((N + 1 : ℕ) : ℝ)) <;> nlinarith
  refine absurd key (not_le.2 ?_)
  rw [Prod.norm_def, Prod.norm_def, max_lt_iff, max_lt_iff]
  exact ⟨by simpa [Real.norm_eq_abs] using conv _ _ _ _ _ _ _ _ x1 x2,
    by simpa [Real.norm_eq_abs] using conv _ _ _ _ _ _ _ _ y1 y2,
    by simpa [Real.norm_eq_abs] using conv _ _ _ _ _ _ _ _ z1 z2⟩

end LinkHomotopy

end

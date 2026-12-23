/-
The suspended tetrahedral graph as a closed simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.LinearCharts
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Frame
import Canon.Lemmas.Topology.PiecewiseLinear.SkeletonModel
import Canon.Topology.PiecewiseLinear.Shadow.Embedding

/-!
# The suspended tetrahedral graph in `ℝ⁶`

On the basis vectors `e₀, …, e₅` of `ℝ⁶` the graph is that of the edges between `e₁, …, e₄`, its
suspension has the apexes `e₀` and `e₅`.  A point is given by its height between the apexes and by
the four other coordinates, at most two of them positive.

## Main definitions

* `FurtherTheory.SuspendedTetrahedron.suspendedGraph`: the triangulated polyhedron.
* `FurtherTheory.SuspendedTetrahedron.pt`: the points by their heights.

## Main results

* `FurtherTheory.SuspendedTetrahedron.mem_space`: the points of the polyhedron.
* `FurtherTheory.SuspendedTetrahedron.isClosedPLSimplePolyhedron_suspendedGraph`: it is a closed
  simple polyhedron, with the kinds of its points in `kind_disc`, `kind_tripleLine` and
  `kind_vertexCone`.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineModel SpineModels
  Geometry.SimplicialComplex.ShadowModels

namespace FurtherTheory.SuspendedTetrahedron

/-- The triangles from the apexes `0` and `5` over the edges of a tetrahedron. -/
def cells : PreAbstractSimplicialComplex (Fin 6) where
  faces := {u | u.Nonempty ∧ ∃ t ∈ suspensionTriangles, u ⊆ t}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, hts.trans h.2⟩⟩⟩

/-- The suspended tetrahedral graph on the basis vectors of `ℝ⁶`. -/
def suspendedGraph : SimplicialComplex ℝ (Fin 6 → ℝ) :=
  realise cells

theorem isListed_suspendedGraph :
    ShadowFrames.IsListed suspendedGraph suspensionTriangles corner :=
  ⟨corner_injective, fun _ => mem_faces_realise_iff⟩

/-- The point at the height `t` over the point `y` of the cone on the graph. -/
def pt (t : ℝ) (y : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![(|t| + t) / 2, y 0, y 1, y 2, y 3, (|t| - t) / 2]

theorem pt_ring (t : ℝ) (y : Fin 4 → ℝ) (l : Fin 4) : pt t y (ring l) = y l := by
  fin_cases l <;> rfl

theorem sum_pt (t : ℝ) (y : Fin 4 → ℝ) : ∑ m, pt t y m = |t| + ∑ l, y l := by
  rw [Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [pt, Matrix.cons_val]
  ring

/-- The labels are the two apexes and the four corners. -/
theorem forall_label {P : Fin 6 → Prop} : (∀ m, P m) ↔ P 0 ∧ P 5 ∧ ∀ l, P (ring l) :=
  ⟨fun h => ⟨h _, h _, fun _ => h _⟩, fun ⟨h0, h5, h⟩ m => by
    fin_cases m
    exacts [h0, h 0, h 1, h 2, h 3, h5]⟩

/-- A point with nonnegative coordinates, the first or the last one `0`. -/
theorem pt_eq {x : Fin 6 → ℝ} (h0 : ∀ m, 0 ≤ x m) (h : x 0 = 0 ∨ x 5 = 0) :
    pt (x 0 - x 5) (fun l => x (ring l)) = x := by
  have h1 := abs_of_nonneg (h0 0)
  have h2 := abs_of_nonneg (h0 5)
  refine funext (forall_label.2 ⟨?_, ?_, pt_ring _ _⟩) <;> rcases h with h | h <;>
    simp [pt, h, h1, h2]

/-- The faces, by the labels that they miss. -/
theorem mem_cells {u : Finset (Fin 6)} (hu : u.Nonempty) : u ∈ cells.faces ↔
    (0 ∉ u ∨ 5 ∉ u) ∧ ∃ i j : Fin 4, i ≠ j ∧ ∀ l, l ≠ i → l ≠ j → ring l ∉ u := by
  have key : ∀ u : Finset (Fin 6), (∃ t ∈ suspensionTriangles, u ⊆ t) ↔
      (0 ∉ u ∨ 5 ∉ u) ∧ ∃ i j : Fin 4, i ≠ j ∧ ∀ l, l ≠ i → l ≠ j → ring l ∉ u := by
    decide +kernel
  exact (and_iff_right hu).trans (key u)

theorem sum_single (i j : Fin 4) (a b : ℝ) :
    ∑ l, (Pi.single i a + Pi.single j b : Fin 4 → ℝ) l = a + b := by
  simp [Finset.sum_add_distrib]

/-- **The points of the suspended graph.** -/
theorem mem_space {x : Fin 6 → ℝ} : x ∈ suspendedGraph.space ↔
    ∃ (t : ℝ) (i j : Fin 4) (a b : ℝ), i ≠ j ∧ 0 ≤ a ∧ 0 ≤ b ∧ |t| + a + b = 1 ∧
      pt t (Pi.single i a + Pi.single j b) = x := by
  rw [suspendedGraph, mem_space_realise_iff]
  constructor
  · rintro ⟨h0, h1, hs⟩
    obtain ⟨h, i, j, hij, hl⟩ := (mem_cells hs.1).1 hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h hl
    have e : (fun l => x (ring l)) = Pi.single i (x (ring i)) + Pi.single j (x (ring j)) := by
      ext l
      by_cases hi : l = i
      · simp [hi, hij]
      · by_cases hj : l = j
        · simp [hj, hij.symm]
        · simp [hi, hj, hl l hi hj]
    have hx := pt_eq h0 h
    rw [e] at hx
    refine ⟨_, i, j, _, _, hij, h0 _, h0 _, ?_, hx⟩
    rw [← hx, sum_pt, sum_single] at h1
    rw [add_assoc, h1]
  · rintro ⟨t, i, j, a, b, hij, ha, hb, h1, rfl⟩
    have hy : ∀ l, 0 ≤ (Pi.single i a + Pi.single j b : Fin 4 → ℝ) l := fun l =>
      add_nonneg (by rw [Pi.single_apply]; split_ifs <;> simp [ha])
        (by rw [Pi.single_apply]; split_ifs <;> simp [hb])
    have hs : ∑ m, pt t (Pi.single i a + Pi.single j b) m = 1 := by
      rw [sum_pt, sum_single, ← add_assoc, h1]
    refine ⟨forall_label.2 ⟨?_, ?_, fun l => ?_⟩, hs, (mem_cells ?_).2 ⟨?_, i, j, hij, ?_⟩⟩
    · show 0 ≤ (|t| + t) / 2
      linarith [neg_abs_le t]
    · show 0 ≤ (|t| - t) / 2
      linarith [le_abs_self t]
    · exact (hy l).trans_eq (pt_ring _ _ l).symm
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun m hm => not_not.1 (h hm)] at hs
      exact zero_ne_one hs
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      rcases le_total 0 t with h | h
      · exact .inr (by simp [pt, abs_of_nonneg h])
      · exact .inl (by simp [pt, abs_of_nonpos h])
    · intro l hi hj
      simp [pt_ring, hi, hj]

/-- The points over an edge of the tetrahedron. -/
theorem exists_eq_pt {x : Fin 6 → ℝ} (hx : x ∈ suspendedGraph.space) {i j : Fin 4} (hij : i ≠ j)
    (hi : 0 < x (ring i)) (hj : 0 < x (ring j)) :
    ∃ t a b, |t| + a + b = 1 ∧ pt t (Pi.single i a + Pi.single j b) = x := by
  obtain ⟨t, i', j', a, b, hij', -, -, h1, rfl⟩ := mem_space.1 hx
  rw [pt_ring] at hi hj
  have mem : ∀ l, 0 < (Pi.single i' a + Pi.single j' b : Fin 4 → ℝ) l → l = i' ∨ l = j' :=
    fun l hl => by
      by_contra! h
      simp [h.1, h.2] at hl
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by
    rcases mem i hi with rfl | rfl <;> rcases mem j hj with rfl | rfl <;> simp_all
  · exact ⟨t, a, b, h1, rfl⟩
  · exact ⟨t, b, a, by rw [← h1]; ring, by rw [add_comm]⟩

/-- A coordinate. -/
abbrev coord (m : Fin 6) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj m

/-- The height over the graph. -/
def height : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  coord 0 - coord 5

/-- The sum of the coordinates. -/
def total : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  ∑ m, coord m

theorem height_pt (t : ℝ) (y : Fin 4 → ℝ) : height (pt t y) = t := by
  simp [height, pt]
  ring

theorem total_pt (t : ℝ) (i j : Fin 4) (a b : ℝ) :
    total (pt t (Pi.single i a + Pi.single j b)) = |t| + a + b := by
  rw [add_assoc, ← sum_single i j a b, ← sum_pt]
  simp [total]

theorem total_eq_one {x : Fin 6 → ℝ} (hx : x ∈ suspendedGraph.space) : total x = 1 := by
  obtain ⟨t, i, j, a, b, -, -, -, h1, rfl⟩ := mem_space.1 hx
  rw [total_pt, h1]

theorem abs_height_add {x : Fin 6 → ℝ} (hx : x ∈ suspendedGraph.space) :
    |height x| + ∑ l, x (ring l) = 1 := by
  obtain ⟨t, i, j, a, b, -, -, -, h1, rfl⟩ := mem_space.1 hx
  simp only [height_pt, pt_ring, sum_single, ← add_assoc, h1]

/-- **A point over an edge of the tetrahedron** has a disc neighbourhood. -/
theorem kind_disc {c a b : ℝ} {i j : Fin 4} (hij : i ≠ j) (ha : 0 < a) (hb : 0 < b)
    (h1 : |c| + a + b = 1) :
    IsPLPointOfKind suspendedGraph.space disc (pt c (Pi.single i a + Pi.single j b)) := by
  set δ := min a b / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδa : 2 * δ ≤ a := by linarith [min_le_left a b]
  have hδb : 2 * δ ≤ b := by linarith [min_le_right a b]
  let T := height - c • total
  let D := coord (ring i) - coord (ring j) - (a - b) • total
  let L := [δ • total - T, δ • total + T, δ • total - D, δ • total + D,
    coord (ring i) - δ • total, coord (ring j) - δ • total]
  have ev : ∀ {t p q : ℝ}, |t| + p + q = 1 →
      T (pt t (Pi.single i p + Pi.single j q)) = t - c ∧
      D (pt t (Pi.single i p + Pi.single j q)) = p - q - (a - b) := fun {t p q} h =>
    ⟨by simp [T, height_pt, total_pt, h], by simp [D, total_pt, h, pt_ring, hij, hij.symm]⟩
  have hc : ∀ {t p q : ℝ}, |t| + p + q = 1 →
      ((∀ ℓ ∈ L, 0 ≤ ℓ (pt t (Pi.single i p + Pi.single j q))) ↔
        |t - c| ≤ δ ∧ |p - q - (a - b)| ≤ δ) := fun {t p q} h => by
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, ev h, total_pt, h, LinearMap.proj_apply, pt_ring, abs_le]
    simp [hij, hij.symm]
    have ht : c - δ ≤ t → t ≤ c + δ → |t| ≤ |c| + δ := fun h h' =>
      abs_le.2 ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, -, -⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      have := ht (by linarith) (by linarith)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hP : ∀ z ∈ suspendedGraph.space, (∀ ℓ ∈ L, 0 ≤ ℓ z) →
      ∃ t p q, |t| + p + q = 1 ∧ |t - c| ≤ δ ∧ |p - q - (a - b)| ≤ δ ∧
        pt t (Pi.single i p + Pi.single j q) = z := fun z hz h => by
    have e : ∀ ℓ ∈ L, 0 ≤ ℓ z := h
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.smul_apply,
      total_eq_one hz, LinearMap.proj_apply, smul_eq_mul, mul_one] at e
    obtain ⟨t, p, q, h', rfl⟩ := exists_eq_pt hz hij (by linarith) (by linarith)
    exact ⟨t, p, q, h', ((hc h').1 h).1, ((hc h').1 h).2, rfl⟩
  have inv : ∀ {y : ℝ}, |δ⁻¹ * y| ≤ 1 ↔ |y| ≤ δ := fun {y} => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hδ0), ← div_eq_inv_mul, div_le_one hδ0]
  have hΦ : ∀ z, (LinearMap.pi ![δ⁻¹ • T, δ⁻¹ • D, 0] : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) z =
      ![δ⁻¹ * T z, δ⁻¹ * D z, 0] := fun z => by
    ext m
    fin_cases m <;> simp
  refine isPLPointOfKind_of_halfSpaces isListed_suspendedGraph.finite_faces L
    (LinearMap.pi ![δ⁻¹ • T, δ⁻¹ • D, 0]) ⟨?_, ?_, ?_⟩
    (mem_space.2 ⟨c, i, j, a, b, hij, ha.le, hb.le, h1, rfl⟩) ?_ ?_
  · rintro z ⟨hz, h⟩
    obtain ⟨t, p, q, h', h₁, h₂, rfl⟩ := hP z hz h
    rw [hΦ, (ev h').1, (ev h').2]
    exact ⟨rfl, inv.2 h₁, inv.2 h₂⟩
  · rintro z ⟨hz, h⟩ w ⟨hw, k⟩ e
    obtain ⟨t, p, q, h', -, -, rfl⟩ := hP z hz h
    obtain ⟨t', p', q', k', -, -, rfl⟩ := hP w hw k
    rw [hΦ, hΦ, (ev h').1, (ev h').2, (ev k').1, (ev k').2] at e
    have e0 : δ⁻¹ * (t - c) = δ⁻¹ * (t' - c) := congrFun e 0
    have e1 : δ⁻¹ * (p - q - (a - b)) = δ⁻¹ * (p' - q' - (a - b)) := congrFun e 1
    rw [mul_right_inj' (inv_pos.2 hδ0).ne'] at e0 e1
    obtain rfl : t = t' := by linarith
    obtain rfl : p = p' := by linarith
    obtain rfl : q = q' := by linarith
    rfl
  · rintro u ⟨hu2, hu0, hu1⟩
    have h0 : |δ * u 0| ≤ δ := by rw [abs_mul, abs_of_pos hδ0]; nlinarith
    have h1' : |δ * u 1| ≤ δ := by rw [abs_mul, abs_of_pos hδ0]; nlinarith
    have ht : |c + δ * u 0| ≤ |c| + δ := (abs_add_le _ _).trans (by linarith)
    have hu := abs_le.1 h1'
    have h' : |c + δ * u 0| + (1 - |c + δ * u 0| + (a - b + δ * u 1)) / 2 +
      (1 - |c + δ * u 0| - (a - b + δ * u 1)) / 2 = 1 := by ring
    have hd : (1 - |c + δ * u 0| + (a - b + δ * u 1)) / 2 -
      (1 - |c + δ * u 0| - (a - b + δ * u 1)) / 2 - (a - b) = δ * u 1 := by ring
    refine ⟨_, ⟨mem_space.2 ⟨_, i, j, _, _, hij, ?_, ?_, h', rfl⟩, (hc h').2 ⟨?_, ?_⟩⟩, ?_⟩
    · linarith
    · linarith
    · simpa using h0
    · rwa [hd]
    · rw [hΦ, (ev h').1, (ev h').2, hd, add_sub_cancel_left, inv_mul_cancel_left₀ hδ0.ne',
        inv_mul_cancel_left₀ hδ0.ne']
      ext m
      fin_cases m
      exacts [rfl, rfl, hu2.symm]
  · rw [hΦ, (ev h1).1, (ev h1).2]
    simp
  · simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, ev h1, total_pt, h1, LinearMap.proj_apply, pt_ring]
    simp [hij, hij.symm, hδ0]
    constructor <;> linarith

/-- The points over a corner of the tetrahedron and the edges there. -/
theorem exists_eq_pt_succAbove {x : Fin 6 → ℝ} (hx : x ∈ suspendedGraph.space) {i : Fin 4}
    (hi : 0 < x (ring i)) : ∃ (t p s : ℝ) (k : Fin 3), 0 ≤ s ∧ |t| + p + s = 1 ∧
      pt t (Pi.single i p + Pi.single (i.succAbove k) s) = x := by
  obtain ⟨t, i', j, a, b, hij, ha, hb, h1, rfl⟩ := mem_space.1 hx
  rw [pt_ring] at hi
  obtain rfl | rfl : i = i' ∨ i = j := by
    by_contra! h
    simp [h.1, h.2] at hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    exact ⟨t, a, b, k, hb, h1, rfl⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
    exact ⟨t, b, a, k, ha, by rw [← h1]; ring, by rw [add_comm]⟩

/-- The points of the wings of a triple line are different. -/
theorem eq_of_smul_wingEnd {s s' : ℝ} {k k' : Fin 3} (h0 : 0 ≤ s) (h0' : 0 ≤ s')
    (h : s • wingEnd k = s' • wingEnd k') : s = s' ∧ (k = k' ∨ s = 0) := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases k <;> fin_cases k' <;> simp [wingEnd] at h1 h2 ⊢ <;>
    first | exact h1 | exact h2 | exact ⟨by linarith, by linarith⟩

/-- **A point over a corner of the tetrahedron** lies on a triple line. -/
theorem kind_tripleLine {c a : ℝ} (i : Fin 4) (ha : 0 < a) (h1 : |c| + a = 1) :
    IsPLPointOfKind suspendedGraph.space tripleLine (pt c (Pi.single i a)) := by
  set δ := a / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  let T := height - c • total
  let W := ∑ l, coord (ring l) - coord (ring i)
  let w := fun k : Fin 3 => coord (ring (i.succAbove k)) - coord (ring (i.succAbove 2))
  let L := [δ • total - T, δ • total + T, δ • total - W]
  have hx : pt c (Pi.single i a) = pt c (Pi.single i a + Pi.single (i.succAbove 0) 0) := by simp
  have ev : ∀ {t p s : ℝ} {k : Fin 3}, |t| + p + s = 1 →
      T (pt t (Pi.single i p + Pi.single (i.succAbove k) s)) = t - c ∧
      W (pt t (Pi.single i p + Pi.single (i.succAbove k) s)) = s ∧
      ∀ m, w m (pt t (Pi.single i p + Pi.single (i.succAbove k) s)) =
        (if m = k then s else 0) - if 2 = k then s else 0 := fun {t p s k} h => by
    refine ⟨by simp [T, height_pt, total_pt, h], ?_, fun m => ?_⟩
    · simp [W, pt_ring, Finset.sum_add_distrib]
    · simp [w, pt_ring, Pi.single_apply]
  have hc : ∀ {t p s : ℝ} {k : Fin 3}, |t| + p + s = 1 →
      ((∀ ℓ ∈ L, 0 ≤ ℓ (pt t (Pi.single i p + Pi.single (i.succAbove k) s))) ↔
        |t - c| ≤ δ ∧ s ≤ δ) := fun {t p s k} h => by
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, ev h, (total_pt t i (i.succAbove k) p s).trans h, abs_le]
    simp
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨by linarith, by linarith⟩, h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨by linarith, by linarith, h₃⟩
  have hP : ∀ z ∈ suspendedGraph.space, (∀ ℓ ∈ L, 0 ≤ ℓ z) →
      ∃ (t p s : ℝ) (k : Fin 3), 0 ≤ s ∧ |t| + p + s = 1 ∧ |t - c| ≤ δ ∧ s ≤ δ ∧
        pt t (Pi.single i p + Pi.single (i.succAbove k) s) = z := fun z hz h => by
    have e : ∀ ℓ ∈ L, 0 ≤ ℓ z := h
    simp only [L, T, W, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, total_eq_one hz, LinearMap.proj_apply, smul_eq_mul, mul_one,
      LinearMap.sum_apply] at e
    have hs := abs_height_add hz
    have hh : |height z| ≤ |c| + δ :=
      abs_le.2 ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
    obtain ⟨t, p, s, k, h0, h', rfl⟩ := exists_eq_pt_succAbove hz (i := i) (by linarith)
    exact ⟨t, p, s, k, h0, h', ((hc h').1 h).1, ((hc h').1 h).2, rfl⟩
  let Φ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![δ⁻¹ • T, δ⁻¹ • w 0, δ⁻¹ • w 1]
  have hΦ : ∀ {t p s : ℝ} {k : Fin 3}, |t| + p + s = 1 →
      Φ (pt t (Pi.single i p + Pi.single (i.succAbove k) s)) =
        (δ⁻¹ * (t - c)) • ![1, 0, 0] + (δ⁻¹ * s) • wingEnd k := fun {t p s k} h => by
    ext m
    fin_cases m <;> fin_cases k <;> simp [Φ, ev h, wingEnd]
  refine isPLPointOfKind_of_halfSpaces isListed_suspendedGraph.finite_faces L Φ ⟨?_, ?_, ?_⟩
    (hx ▸ mem_space.2 ⟨c, i, _, a, 0, (Fin.succAbove_ne i 0).symm, ha.le, le_rfl, by simpa, rfl⟩)
    ?_ ?_
  · rintro z ⟨hz, h⟩
    obtain ⟨t, p, s, k, h0, h', h₁, h₂, rfl⟩ := hP z hz h
    refine ⟨_, k, _, ?_, ?_, ?_, hΦ h'⟩
    · rwa [abs_mul, abs_of_pos (inv_pos.2 hδ0), ← div_eq_inv_mul, div_le_one hδ0]
    · positivity
    · rwa [← div_eq_inv_mul, div_le_one hδ0]
  · rintro z ⟨hz, h⟩ z' ⟨hz', h'⟩ e
    obtain ⟨t, p, s, k, h0, h1, -, -, rfl⟩ := hP z hz h
    obtain ⟨t', p', s', k', h0', h1', -, -, rfl⟩ := hP z' hz' h'
    rw [hΦ h1, hΦ h1'] at e
    have e0 := congrFun e 0
    have h0 : ∀ k, wingEnd k 0 = 0 := fun k => by fin_cases k <;> rfl
    obtain rfl : t = t' := by simpa [h0, hδ0.ne'] using e0
    obtain ⟨hs, hk⟩ := eq_of_smul_wingEnd (by positivity) (by positivity) (add_left_cancel e)
    obtain rfl : s = s' := (mul_right_inj' (inv_pos.2 hδ0).ne').1 hs
    obtain rfl : p = p' := by linarith
    obtain rfl | hk := hk
    · rfl
    · obtain rfl : s = 0 := by simpa [hδ0.ne'] using hk
      simp
  · rintro _ ⟨t, k, s, ht, hs0, hs1, rfl⟩
    have h0 : |δ * t| ≤ δ := by rw [abs_mul, abs_of_pos hδ0]; nlinarith
    have ht : |c + δ * t| ≤ |c| + δ := (abs_add_le _ _).trans (by linarith)
    have hs : δ * s ≤ δ := by nlinarith
    have h' : |c + δ * t| + (1 - |c + δ * t| - δ * s) + δ * s = 1 := by ring
    refine ⟨_, ⟨mem_space.2 ⟨_, i, i.succAbove k, _, _, (Fin.succAbove_ne i k).symm, ?_, ?_, h',
      rfl⟩, (hc h').2 ⟨?_, hs⟩⟩, ?_⟩
    · linarith
    · positivity
    · simpa using h0
    · rw [hΦ h', add_sub_cancel_left, inv_mul_cancel_left₀ hδ0.ne', inv_mul_cancel_left₀ hδ0.ne']
  · rw [hx, hΦ (by simpa)]
    simp
  · rw [hx]
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, ev (show |c| + a + 0 = 1 by simpa),
      (total_pt c i (i.succAbove 0) a 0).trans (by simpa)]
    simp [hδ0]

/-- The point `pt t y` of the suspended graph, at most two coordinates of `y` being nonzero. -/
theorem pt_mem_space {t : ℝ} {y : Fin 4 → ℝ} (h0 : ∀ l, 0 ≤ y l) (h1 : |t| + ∑ l, y l = 1)
    (h : ∃ i j, ∀ l, l ≠ i → l ≠ j → y l = 0) : pt t y ∈ suspendedGraph.space := by
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i ≠ j ∧ ∀ l, l ≠ i → l ≠ j → y l = 0 := by
    obtain ⟨i, j, h⟩ := h
    obtain ⟨j', h', hj⟩ := (by decide : ∀ i j : Fin 4, ∃ j', i ≠ j' ∧ (i ≠ j → j' = j)) i j
    exact ⟨i, j', h', fun l hi hl => h l hi fun e => hl (e ▸ (hj (e ▸ hi.symm)).symm)⟩
  have e : y = Pi.single i (y i) + Pi.single j (y j) := by
    ext l
    by_cases hi : l = i
    · simp [hi, hij]
    · by_cases hj : l = j
      · simp [hj, hij.symm]
      · simp [hi, hj, h l hi hj]
  refine mem_space.2 ⟨t, i, j, y i, y j, hij, h0 i, h0 j, ?_, by rw [← e]⟩
  rw [add_assoc, ← sum_single i j (y i) (y j), ← e, h1]

theorem exists_eq_pt_of_mem {x : Fin 6 → ℝ} (hx : x ∈ suspendedGraph.space) :
    ∃ t y, (∀ l, 0 ≤ y l) ∧ |t| + ∑ l, y l = 1 ∧ (∃ i j, ∀ l, l ≠ i → l ≠ j → y l = 0) ∧
      pt t y = x := by
  obtain ⟨t, i, j, a, b, hij, ha, hb, h1, rfl⟩ := mem_space.1 hx
  refine ⟨t, _, fun l => add_nonneg ?_ ?_, by simpa [Finset.sum_add_distrib, ← add_assoc] using h1,
    ⟨i, j, fun l hi hj => by simp [hi, hj]⟩, rfl⟩ <;>
      rw [Pi.single_apply] <;> split_ifs <;> first | assumption | exact le_rfl

/-- **An apex** is a true vertex. -/
theorem kind_vertexCone {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPLPointOfKind suspendedGraph.space vertexCone (pt σ 0) := by
  obtain ⟨Λ, hΛ, hinv, -, -⟩ := exists_weights
  let Φ : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    ∑ l, ((2 : ℝ) • coord (ring l)).smulRight (tetrahedronCorner l)
  have hΦ : ∀ t y, Φ (pt t y) = ∑ l, (2 * y l) • tetrahedronCorner l := fun t y => by
    simp [Φ, pt_ring]
  let w : (Fin 4 → ℝ) → Option (Fin 4) → ℝ := fun y o => o.elim (1 - 2 * ∑ l, y l) fun l => 2 * y l
  have hw : ∀ {t : ℝ} {y : Fin 4 → ℝ}, (∀ l, 0 ≤ y l) → ∑ l, y l ≤ 1 / 2 →
      (∃ i j, ∀ l, l ≠ i → l ≠ j → y l = 0) → Φ (pt t y) ∈ vertexCone ∧ Λ (Φ (pt t y)) = w y := by
    intro t y h0 h1 ⟨i, j, h⟩
    rw [hΦ]
    refine hinv (w y) (fun o => ?_) ?_ ⟨i, j, fun l hi hj => ?_⟩
    · cases o
      · show 0 ≤ 1 - 2 * ∑ l, y l
        linarith
      · exact mul_nonneg zero_le_two (h0 _)
    · simp [w, Fintype.sum_option, Finset.mul_sum]
    · simp [w, h l hi hj]
  have hP : ∀ z ∈ suspendedGraph.space, (∀ ℓ ∈ [σ • height - (1 / 2 : ℝ) • total], 0 ≤ ℓ z) →
      ∃ t y, (∀ l, 0 ≤ y l) ∧ t = σ * (1 - ∑ l, y l) ∧ ∑ l, y l ≤ 1 / 2 ∧
        (∃ i j, ∀ l, l ≠ i → l ≠ j → y l = 0) ∧ pt t y = z := by
    intro z hz h
    obtain ⟨t, y, h0, h1, h2, rfl⟩ := exists_eq_pt_of_mem hz
    simp only [List.forall_mem_cons, LinearMap.sub_apply, LinearMap.smul_apply, height_pt,
      total_eq_one hz, smul_eq_mul] at h
    have h3 := h.1
    have ht : |t| = σ * t := by
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [neg_one_mul, abs_of_nonpos (by linarith)]
    refine ⟨t, y, h0, ?_, by linarith, h2, rfl⟩
    rcases hσ with rfl | rfl <;> linarith
  have hx : pt σ 0 ∈ suspendedGraph.space :=
    pt_mem_space (by simp) (by rcases hσ with rfl | rfl <;> simp) (by simp)
  refine isPLPointOfKind_of_halfSpaces isListed_suspendedGraph.finite_faces
    [σ • height - (1 / 2 : ℝ) • total] Φ ⟨?_, ?_, ?_⟩ hx (by simp [hΦ]) ?_
  · rintro z ⟨hz, h⟩
    obtain ⟨t, y, h0, -, h1, h2, rfl⟩ := hP z hz h
    exact (hw h0 h1 h2).1
  · rintro z ⟨hz, h⟩ z' ⟨hz', h'⟩ e
    obtain ⟨t, y, h0, ht, h1, h2, rfl⟩ := hP z hz h
    obtain ⟨t', y', h0', ht', h1', h2', rfl⟩ := hP z' hz' h'
    have e' : w y = w y' := by rw [← (hw h0 h1 h2).2, e, (hw h0' h1' h2').2]
    obtain rfl : y = y' := funext fun l => by simpa [w] using congrFun e' (some l)
    rw [ht, ht']
  · intro u hu
    obtain ⟨h0, h1, h2, h⟩ := hΛ u hu
    rw [Fintype.sum_option] at h1
    have hs : ∑ l, Λ u (some l) / 2 ≤ 1 / 2 := by
      rw [← Finset.sum_div]
      linarith [h0 none]
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hz : pt (σ * (1 - ∑ l, Λ u (some l) / 2)) (fun l => Λ u (some l) / 2) ∈
        suspendedGraph.space := by
      refine pt_mem_space (fun l => by linarith [h0 (some l)]) ?_
        (h.imp fun i => Exists.imp fun j h l hi hj => by rw [h l hi hj, zero_div])
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [abs_mul, this, abs_of_nonneg (by linarith)]
      ring
    refine ⟨_, ⟨hz, ?_⟩, ?_⟩
    · simp only [List.forall_mem_cons, LinearMap.sub_apply, LinearMap.smul_apply, height_pt,
        total_eq_one hz, smul_eq_mul, ← mul_assoc, hσ2]
      exact ⟨by linarith, by simp⟩
    · rw [hΦ, ← h2]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_div_cancel₀ _ two_ne_zero, h2]
  · simp only [List.forall_mem_cons, LinearMap.sub_apply, LinearMap.smul_apply, height_pt,
      total_eq_one hx]
    rcases hσ with rfl | rfl <;> norm_num

/-- **The suspended tetrahedral graph is a closed simple polyhedron.** -/
theorem isClosedPLSimplePolyhedron_suspendedGraph :
    IsClosedPLSimplePolyhedron suspendedGraph.space := by
  refine ⟨⟨pt 1 0, pt_mem_space (by simp) (by simp) (by simp)⟩,
    ⟨suspendedGraph, isListed_suspendedGraph.finite_faces, rfl⟩, fun x hx => ?_⟩
  obtain ⟨t, i, j, a, b, hij, ha, hb, h1, rfl⟩ := mem_space.1 hx
  rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero, add_zero] at h1
    simpa using .inr (.inr (kind_vertexCone (eq_or_eq_neg_of_abs_eq h1)))
  · rw [Pi.single_zero, zero_add]
    exact .inr (.inl (kind_tripleLine j hb (by linarith)))
  · rw [Pi.single_zero, add_zero]
    exact .inr (.inl (kind_tripleLine i ha (by linarith)))
  · exact .inl (kind_disc hij ha hb h1)

end FurtherTheory.SuspendedTetrahedron

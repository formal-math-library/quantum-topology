/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillLocal
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# The picture at the bottom of a face is locally a web

## Main results

* `FurtherTheorems.SLnInjective.isInnerWebAt_bottomPicture`: the picture at the bottom is a web near
  each of its points.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {w : Fin 3 → List Bool} {v : List Bool} {x : TangentPair (𝓡 3) Space}

/-- The strands of the port picture are graphs of constant functions. -/
theorem mem_portPicture_iff_graph {k : Fin 3} {w : List Bool} : x ∈ portPicture k w ↔
    ∃ j, x ∈ graphRay (fun _ => strandPlace k w.length j) (w.get j) (x.1 0) := by
  simp only [portPicture, mem_iUnion, oriented_upLine]
  refine exists_congr fun j => ⟨?_, fun h => ⟨x.1 0, by simpa [graphRay] using h⟩⟩
  rintro ⟨t, h⟩
  have : x.1 0 = t := by rw [fst_of_mem_upRay h]; rfl
  rw [this]
  simpa [graphRay] using h

/-- The edges of a standard vertex are graphs. -/
theorem mem_oriented_upFan_iff {b : Bool} {a : ℝ} : x ∈ oriented b (upFan n a) ↔
    1 / 16 ≤ x.1 0 ∧ ∃ j, x ∈ graphRay (fanGraph n a j) b (x.1 0) := by
  simp only [oriented_upFan, mem_iUnion, ← exists_and_left]
  refine exists_congr fun j => ⟨?_, fun h => ⟨⟨x.1 0, h.1⟩, h.2⟩⟩
  rintro ⟨⟨t, ht⟩, h⟩
  have : x.1 0 = t := by rw [fst_of_mem_upRay h]; rfl
  rw [this]
  exact ⟨ht, h⟩

/-- The picture at the bottom consists of graphs. -/
theorem mem_bottomPicture_iff_graph : x ∈ bottomPicture n w v ↔
    (∃ k j, x ∈ graphRay (fun _ => strandPlace k (w k).length j) ((w k).get j) (x.1 0)) ∨
      1 / 16 ≤ x.1 0 ∧ ∃ (i : Fin v.length) (j : Fin n),
        x ∈ graphRay (fanGraph n (vertexPlace i) j) (v.get i) (x.1 0) := by
  simp only [bottomPicture, mem_union, mem_iUnion, mem_portPicture_iff_graph,
    mem_oriented_upFan_iff, exists_and_left]

/-- The middle of the column `m`: the first three columns are the ports, the next ones the
vertices. -/
def columnPlace (m : ℕ) : ℝ :=
  2 - 2 * m

/-- The columns are disjoint. -/
theorem column_unique {a : ℝ} {m m' : ℕ} (h : |a - columnPlace m| < 1 / 4)
    (h' : |a - columnPlace m'| < 1 / 4) : m = m' := by
  rw [abs_lt, columnPlace] at h h'
  have h1 : (m : ℝ) < m' + 1 := by linarith
  have h2 : (m' : ℝ) < m + 1 := by linarith
  have h3 : m < m' + 1 := by exact_mod_cast h1
  have h4 : m' < m + 1 := by exact_mod_cast h2
  omega

theorem abs_strandPlace_sub (k : Fin 3) {N : ℕ} (j : Fin N) :
    |strandPlace k N j - columnPlace k| < 1 / 4 := by
  have h : strandPlace k N j - columnPlace k = strandPos N j / 4 := by
    simp [strandPlace, portPlace, columnPlace]
  rw [h, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith [abs_strandPos_lt_one j]

theorem abs_fanGraph_sub (i : ℕ) (j : Fin n) {t : ℝ} (ht : 1 / 16 ≤ t) :
    |fanGraph n (vertexPlace i) j t - columnPlace (3 + i)| < 1 / 4 := by
  have h : fanGraph n (vertexPlace i) j t - columnPlace (3 + i) =
      strandPos n j * (fan (16 * t - 1) / 4) := by
    simp only [fanGraph, vertexPlace, columnPlace]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := fan_mem (show 0 ≤ 16 * t - 1 by linarith)
  rw [h, abs_mul, abs_of_nonneg (show 0 ≤ fan (16 * t - 1) / 4 by positivity)]
  have := abs_strandPos_lt_one j
  nlinarith [abs_nonneg (strandPos n j)]

theorem strandPlace_injective (k : Fin 3) (N : ℕ) : Function.Injective (strandPlace k N) :=
  fun i j h => strandPos_injective N (by simpa [strandPlace] using h)

/-- The edges of a vertex are disjoint beyond it. -/
theorem fanGraph_injective {a t : ℝ} (ht : 1 / 16 < t) {i j : Fin n}
    (h : fanGraph n a i t = fanGraph n a j t) : i = j := by
  have h1 := fan_pos (show 0 < 16 * t - 1 by linarith)
  have h2 := mul_right_cancel₀ h1.ne' (add_left_cancel h)
  exact strandPos_injective n (by linarith)

/-- The edges of a vertex have different directions there. -/
theorem deriv_fanGraph_vertex (a : ℝ) (j : Fin n) :
    deriv (fanGraph n a j) (1 / 16) = 4 * strandPos n j := by
  have h : HasDerivAt (fun t : ℝ => 16 * t - 1) 16 (1 / 16) := by
    simpa using ((hasDerivAt_id (1 / 16 : ℝ)).const_mul 16).sub_const 1
  have h1 : HasDerivAt fan 1 (16 * (1 / 16 : ℝ) - 1) := by
    norm_num
    exact hasDerivAt_fan_zero
  have h2 := ((h1.comp (1 / 16 : ℝ) h).const_mul (strandPos n j / 4)).const_add a
  exact h2.deriv.trans (by ring)

theorem fanGraph_vertex (a : ℝ) (j : Fin n) : fanGraph n a j (1 / 16) = a := by
  simp [fanGraph, fan_zero]

/-- A port is no vertex. -/
theorem column_port_ne {a : ℝ} {k : Fin 3} {i : ℕ} (h : |a - columnPlace k| < 1 / 4) :
    ¬ |a - columnPlace (3 + i)| < 1 / 4 := fun h' => by
  have := column_unique h h'
  omega

/-- **The picture at the bottom of a face is a web near each of its points.** -/
theorem isInnerWebAt_bottomPicture (hx : x ∈ bottomPicture n w v) :
    IsInnerWebAt (bottomPicture n w v) n (bottomVertices v) x.1 := by
  have hc : ∀ i, Continuous fun q : Space => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hcol : ∀ (m : ℕ) (p : Space), |p 1 - columnPlace m| < 1 / 4 →
      ∀ᶠ q in 𝓝 p, |q 1 - columnPlace m| < 1 / 4 := fun m p hp =>
    (((hc 1).sub continuous_const).abs.isOpen_preimage _ isOpen_Iio).mem_nhds hp
  have hvert : ∀ i : ℕ, |vertexPlace i - columnPlace (3 + i)| < 1 / 4 := fun i => by
    rw [show vertexPlace i - columnPlace (3 + i) = 0 by
      simp only [vertexPlace, columnPlace]
      push_cast
      ring]
    norm_num
  rcases mem_bottomPicture_iff_graph.1 hx with ⟨k, j, hxj⟩ | ⟨h16, i, j, hxj⟩
  · -- a strand at a port
    rw [fst_of_mem_graphRay hxj]
    clear hxj
    refine isInnerWebAt_of_graph (b := (w k).get j) contDiff_const ?_ ?_
    · have h2 : ∀ j' ≠ j, ∀ᶠ q : Space in 𝓝 !₂[x.1 0, strandPlace k (w k).length j, 0],
          q 1 ≠ strandPlace k (w k).length j' := fun j' hj =>
        (hc 1).continuousAt.eventually_ne fun h => hj (strandPlace_injective k _ h).symm
      filter_upwards [hcol k _ (abs_strandPlace_sub k j), eventually_all.2 fun j' =>
        eventually_imp_distrib_left.2 (h2 j')] with q hq1 hq2
      rintro y rfl
      rw [mem_bottomPicture_iff_graph]
      refine ⟨?_, fun h => Or.inl ⟨k, j, h⟩⟩
      rintro (⟨k', j', h⟩ | ⟨h16, i, j', h⟩)
      · have h1 : y.1 1 = strandPlace k' (w k').length j' := by rw [fst_of_mem_graphRay h]; rfl
        obtain rfl : k = k' := Fin.ext (column_unique hq1 (h1 ▸ abs_strandPlace_sub k' j'))
        obtain rfl : j' = j := by_contra fun hj => hq2 j' hj h1
        exact h
      · have h1 : y.1 1 = fanGraph n (vertexPlace i) j' (y.1 0) := by
          conv_lhs => rw [fst_of_mem_graphRay h]
          rfl
        exact absurd (h1 ▸ abs_fanGraph_sub i j' h16) (column_port_ne hq1)
    · rintro ⟨i, -, h1⟩
      have h2 : strandPlace k (w k).length j = vertexPlace i := congrArg (fun v : Space => v 1) h1
      exact column_port_ne (abs_strandPlace_sub k j) (h2 ▸ hvert i)
  rcases h16.eq_or_lt with h0 | h0
  · -- a vertex
    have h1 : x.1 = !₂[1 / 16, vertexPlace i, 0] := by
      rw [fst_of_mem_graphRay hxj, ← h0, fanGraph_vertex]
    rw [h1]
    refine isInnerWebAt_of_fan (b := v.get i) (fun j => contDiff_fanGraph n (vertexPlace i) j)
      (fun j => fanGraph_vertex _ j) (fun i' j r hr h => fanGraph_injective hr.1 h)
      (fun i' j h => ?_) ?_ ⟨i, i.2, rfl⟩
    · rw [deriv_fanGraph_vertex, deriv_fanGraph_vertex] at h
      exact strandPos_injective n (by linarith)
    · filter_upwards [hcol (3 + i) !₂[1 / 16, vertexPlace i, 0] (hvert i)] with q hq1
      rintro y rfl
      rw [mem_bottomPicture_iff_graph]
      refine ⟨?_, fun h => Or.inr ⟨h.1, i, h.2⟩⟩
      rintro (⟨k', j', h⟩ | ⟨h16, i', j', h⟩)
      · have h1 : y.1 1 = strandPlace k' (w k').length j' := by rw [fst_of_mem_graphRay h]; rfl
        exact absurd hq1 (column_port_ne (h1 ▸ abs_strandPlace_sub k' j'))
      · have h1 : y.1 1 = fanGraph n (vertexPlace i') j' (y.1 0) := by
          conv_lhs => rw [fst_of_mem_graphRay h]
          rfl
        obtain rfl : i' = i := Fin.ext (Nat.add_left_cancel
          (column_unique (h1 ▸ abs_fanGraph_sub i' j' h16) hq1))
        exact ⟨h16, j', h⟩
  · -- an edge of a vertex
    rw [fst_of_mem_graphRay hxj]
    generalize x.1 0 = t at h0 h16 ⊢
    refine isInnerWebAt_of_graph (b := v.get i) (contDiff_fanGraph n (vertexPlace i) j) ?_ ?_
    · have h2 : ∀ j' ≠ j, ∀ᶠ q : Space in 𝓝 !₂[t, fanGraph n (vertexPlace i) j t, 0],
          q 1 - fanGraph n (vertexPlace i) j' (q 0) ≠ 0 := fun j' hj =>
        ((hc 1).sub ((contDiff_fanGraph n (vertexPlace i) j').continuous.comp
          (hc 0))).continuousAt.eventually_ne fun h =>
            hj (fanGraph_injective h0 (sub_eq_zero.1 h)).symm
      filter_upwards [hcol (3 + i) _ (abs_fanGraph_sub i j h16), eventually_all.2 fun j' =>
        eventually_imp_distrib_left.2 (h2 j'), (hc 0).continuousAt.eventually_const_lt h0]
        with q hq1 hq2 hq3
      rintro y rfl
      rw [mem_bottomPicture_iff_graph]
      refine ⟨?_, fun h => Or.inr ⟨hq3.le, i, j, h⟩⟩
      rintro (⟨k', j', h⟩ | ⟨h16, i', j', h⟩)
      · have h1 : y.1 1 = strandPlace k' (w k').length j' := by rw [fst_of_mem_graphRay h]; rfl
        exact absurd hq1 (column_port_ne (h1 ▸ abs_strandPlace_sub k' j'))
      · have h1 : y.1 1 = fanGraph n (vertexPlace i') j' (y.1 0) := by
          conv_lhs => rw [fst_of_mem_graphRay h]
          rfl
        obtain rfl : i' = i := Fin.ext (Nat.add_left_cancel
          (column_unique (h1 ▸ abs_fanGraph_sub i' j' h16) hq1))
        obtain rfl : j' = j := by_contra fun hj => hq2 j' hj (sub_eq_zero.2 h1)
        exact h
    · rintro ⟨i, -, h1⟩
      exact h0.ne' (congrArg (fun v : Space => v 0) h1)

end FurtherTheorems.SLnInjective

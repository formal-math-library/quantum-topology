import Canon.LMO.Iota
import Canon.Lemmas.LMO.IotaFormula
import Canon.ChordDiagram.Completion

/-!
# Values of the map `ι_n` of Le, Murakami and Ohtsuki

Lemmas for computing with the map `ι_n`, stated for the map `LMO.iota.withLoop` that the formula
induces when a circle without vertices counts `δ`; the map `LMO.iota` is the case `δ = -2n`
(`LMO.iota_eq_withLoop`).

* The map `ι_n` sends the class of a chord diagram to the value of the formula on the diagram,
  and to its value on any Gauss code of the diagram; the formula takes the same value when the
  starting points of the words are moved (`LMO.iota.code_rotate`).
* For `n = 0` the diagram without chords on any number of circles goes to the empty graph.
* For `n = 1` on one circle: the diagram without chords goes to zero, the diagram with one chord
  to `δ` times the empty graph, `δ` being the value of a circle without vertices, and a diagram
  with two chords to a combination of graphs with two trivalent vertices.
* For any `n` and any number `k` of circles, `ι_n` sends the chord diagrams with `d` chords on
  `k` circles to combinations of graphs with `2d - 2nk` trivalent vertices
  (`LMO.iota_mem_trivalentPart`).
-/

noncomputable section

namespace LMO

open Jacobi ChordDiagram

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-! ### The map on the classes of chord diagrams -/

/-- The map `ι_n` is the map that the formula induces when a circle without vertices counts
`-2n`. -/
theorem iota_eq_withLoop (n k : ℕ) : iota R n k = iota.withLoop R (-2 * (n : R)) n k :=
  rfl

/-- The map `ι_n` sends the class of a chord diagram to the value of the formula on the
diagram. -/
theorem iota_of (δ : R) (n k : ℕ) (D : OnCircles k) :
    iota.withLoop R δ n k (ChordDiagram.Space.of R D) = iota.value R δ n D :=
  iota.free_single R δ n D

/-- The map `ι_n` sends the class of the chord diagram with Gauss code `w` to the value of the
formula on `w`: the elements `T_m^n` of the circles, glued along the chords. -/
theorem iota_of_mk (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w) :
    iota.withLoop R δ n k (ChordDiagram.Space.of R (OnCircles.mk w h)) = iota.code R δ n w := by
  rw [iota_of, iota.value_mk_code]

/-- The formula takes the same value when the starting points of the words of a family are
moved, for any number of circles: the elements `T_m^n` are invariant under rotating their legs
(Le, Murakami and Ohtsuki, Proposition 2.6). -/
theorem iota.code_rotate (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    iota.code R δ n (fun c => (w c).rotate (r c)) = iota.code R δ n w := by
  rw [iota.code_eq_codeList, iota.code_eq_codeList]
  exact codeList_ofFn_rotate R δ n (forest_rotate R (relabelLegs_finRotate_tree R) n) w r


/-- For `n ≥ 1` the map `ι_n` kills the part of degree zero of the space of chord diagrams on one
circle: a circle without chords is replaced by `T_0^n = 0`. -/
theorem iota_eq_zero_of_mem_degree_zero (δ : R) (n : ℕ) {x : ChordDiagram.Space R 1}
    (hx : x ∈ ChordDiagram.Space.degree R 1 0) : iota.withLoop R δ (n + 1) 1 x = 0 := by
  have h0 : ∀ D ∈ OnCircles.ofOrder 1 0,
      D = OnCircles.mk (fun _ : Fin 1 => []) isCode_empty := by
    decide
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [iota_of R δ (n + 1) 1 D,
      h0 D (OnCircles.mem_ofOrder.mpr hD), iota.value_circle]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The map `ι_0` sends the diagram without chords on `k` circles to the empty graph: every
circle is replaced by `T_0^0`, the empty graph. -/
theorem iota_zero_of_empty (δ : R) (k : ℕ) :
    iota.withLoop R δ 0 k
        (ChordDiagram.Space.of R (OnCircles.mk (fun _ : Fin k => []) isCode_empty)) = 1 := by
  rw [iota_of_mk, iota.code_zero_empty]

/-- The map `ι_1` sends the diagram with one chord on one circle to `δ` times the empty graph:
to the circle without vertices. -/
theorem iota_one_theta (δ : R) :
    iota.withLoop R δ 1 1 (ChordDiagram.Space.of R (OnCircles.mk ![[0, 0]] (by decide))) =
      δ • 1 := by
  rw [iota_of R δ 1 1 _, iota.value_theta]

/-- The map `ι_1` sends the part of degree two of the space of chord diagrams on one circle into
the part with two trivalent vertices of the space of graphs. -/
theorem iota_one_mem_trivalentPart (δ : R) {x : ChordDiagram.Space R 1}
    (hx : x ∈ ChordDiagram.Space.degree R 1 2) :
    iota.withLoop R δ 1 1 x ∈ Space.trivalentPart R Empty 2 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [iota_of R δ 1 1 D]
    exact iota.value_one_mem_trivalentPart R δ D 1 hD
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The image under `ι_1` of the terms of degree at most two of a series of chord diagrams on one
circle whose term of degree one is `c` times the diagram with one chord: it is `δ c` times the
empty graph plus a combination of graphs with two trivalent vertices. -/
theorem iota_one_sum (δ : R) (z : ChordDiagram.Space.Completed R 1) (c : R)
    (h1 : (z 1 : ChordDiagram.Space R 1) =
      c • ChordDiagram.Space.of R (OnCircles.mk ![[0, 0]] (by decide))) :
    ∃ m ∈ Space.trivalentPart R Empty 2,
      ∑ d ∈ Finset.range 3, iota.withLoop R δ 1 1 (z d) = (δ * c) • 1 + m := by
  refine ⟨iota.withLoop R δ 1 1 (z 2), iota_one_mem_trivalentPart R δ (z 2).2, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    iota_eq_zero_of_mem_degree_zero R δ 0 (z 0).2, h1, map_smul, iota_one_theta, zero_add,
    smul_smul, mul_comm]

/-- The map `ι_n` sends the part of degree `d` of the space of chord diagrams on `k` circles
into the part with `2d - 2nk` trivalent vertices of the space of trivalent graphs. -/
theorem iota_mem_trivalentPart (δ : R) (n k : ℕ) {d : ℕ} {x : ChordDiagram.Space R k}
    (hx : x ∈ ChordDiagram.Space.degree R k d) :
    iota.withLoop R δ n k x ∈ Space.trivalentPart R Empty (2 * d - 2 * n * k) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [iota_of]
    have h := iota.value_mem_trivalentPart R δ n D
    rwa [show D.order = d from hD] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end LMO

end

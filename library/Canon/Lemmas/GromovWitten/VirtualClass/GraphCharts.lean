/-
The charts at the vertices of a numbered graph of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BranchNumber
import Canon.Lemmas.GromovWitten.FixedMaps.GluingMap
import Canon.Lemmas.GromovWitten.FixedMaps.PlaceDegree
import Canon.Lemmas.GromovWitten.VirtualClass.VertexModel

/-!
# The charts of a numbered graph

Every vertex of a numbered graph of stable maps that a torus fixes has a chart.  The orders of the
poles are the degrees of the covers that end at the vertex.

## Main definitions

* `GromovWitten.FixedMaps.vertexModel`, `GromovWitten.FixedMaps.vertexChart`: the chart at a vertex,
  with and without its polar maps.

## Main results

* `GromovWitten.FixedMaps.vertexChart_of_not_isPoint`,
  `GromovWitten.FixedMaps.vertexChart_of_length_eq_one`,
  `GromovWitten.FixedMaps.vertexChart_of_length_eq_two`: the three kinds of vertices.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b} {m : ℕ}

/-- The number of branch points at a vertex. -/
theorem branchNumber_add_two (hd : 0 < d) : branchNumber Γ v + 2 = 2 * (Γ.genus v : ℕ) +
    (slots Γ ![] v).length + ∑ i ∈ range (slots Γ ![] v).length, placeDegree Γ v i := by
  have h : (slots Γ ![] v).length ≤ ∑ i ∈ range (slots Γ ![] v).length, placeDegree Γ v i := by
    simpa using card_nsmul_le_sum (range (slots Γ ![] v).length) (placeDegree Γ v) 1 fun i _ =>
      placeDegree_pos i
  have h1 := length_slots_pos (Γ := Γ) (v := v) hd
  have h2 : ∑ i ∈ range (slots Γ ![] v).length, (placeDegree Γ v i + 1) =
      (slots Γ ![] v).length + ∑ i ∈ range (slots Γ ![] v).length, placeDegree Γ v i := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, add_comm]
  rw [branchNumber, ← sum_placeDegree, h2]
  omega

variable (hd : 0 < d) (hm : 0 < m) (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)
  {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
    Fin _ → C.carrier → ℂ} (hz : IsMarkCoordinates (m + 1) z)

open scoped Classical in
/-- The chart at a vertex of a numbered graph, with its polar maps.  The poles are the ends of the
covers at the vertex. -/
def vertexModel : VertexModel (Γ.genus v) (numPoints Γ ![] v) m (branchNumber Γ v)
    fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i :=
  if h : IsPoint Γ ![] v then
    if h1 : (slots Γ ![] v).length = 1 then
      (VertexModel.cover (μ := fun i => placeDegree Γ v i) (by rw [IsPoint, h1] at h; omega)
        (if_pos h) hm (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) (by
          have := branchNumber_add_two (Γ := Γ) (v := v) hd
          rw [IsPoint, h1] at h
          rw [h1, sum_range_one] at this
          change _ = placeDegree Γ v 0 - 1
          omega)).reindex (finCongr h1) fun _ => rfl
    else
      have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      (VertexModel.node (μ := fun i => placeDegree Γ v i) (by rw [IsPoint, h2] at h; omega)
        (if_pos h) hm (Nat.div_mul_cancel (placeDegree_dvd hΓ 0))
        (Nat.div_mul_cancel (placeDegree_dvd hΓ 1)) (by
          have := branchNumber_add_two (Γ := Γ) (v := v) hd
          rw [IsPoint, h2] at h
          rw [h2, sum_range_succ, sum_range_one] at this
          change _ = placeDegree Γ v 0 + placeDegree Γ v 1
          omega)).reindex (finCongr h2) fun _ => rfl
  else
    have hn : numPoints Γ ![] v = (slots Γ ![] v).length := if_neg h
    (VertexModel.stable (μ := fun i => placeDegree Γ v i) (by rw [hn]; exact not_le.1 h) hz
      (fun i => Nat.le_of_dvd hm (placeDegree_dvd hΓ i)) (fun i => placeDegree_pos i) hm
      (fun i => Nat.div_mul_cancel (placeDegree_dvd hΓ i)) (by
        rw [branchNumber_add_two hd, Fin.sum_univ_eq_sum_range (placeDegree Γ v), hn])).reindex
          (finCongr hn.symm) fun _ => rfl

/-- The polar maps at a vertex with a stable curve. -/
theorem vertexModel_of_not_isPoint (h : ¬ IsPoint Γ ![] v) : ∃ hg hN hr,
    ∃ hn : (slots Γ ![] v).length = numPoints Γ ![] v, vertexModel hd hm hΓ hz =
      (VertexModel.stable (μ := fun i => placeDegree Γ v i) hg hz hN (fun i => placeDegree_pos i) hm
        (fun i => Nat.div_mul_cancel (placeDegree_dvd hΓ i)) hr).reindex (finCongr hn)
          fun _ => rfl :=
  ⟨_, _, _, _, dif_neg h⟩

/-- The polar maps at the end of one cover. -/
theorem vertexModel_of_length_eq_one (h : IsPoint Γ ![] v) (h1 : (slots Γ ![] v).length = 1) :
    ∃ hg hn hr, vertexModel hd hm hΓ hz = (VertexModel.cover (μ := fun i => placeDegree Γ v i) hg hn
      hm (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) hr).reindex (finCongr h1) fun _ => rfl :=
  ⟨_, _, _, (dif_pos h).trans (dif_pos h1)⟩

/-- The polar maps at a node between two covers. -/
theorem vertexModel_of_length_eq_two (h : IsPoint Γ ![] v) (h2 : (slots Γ ![] v).length = 2) :
    ∃ hg hn hr, vertexModel hd hm hΓ hz = (VertexModel.node (μ := fun i => placeDegree Γ v i) hg hn
      hm (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) (Nat.div_mul_cancel (placeDegree_dvd hΓ 1))
        hr).reindex (finCongr h2) fun _ => rfl :=
  ⟨_, _, _, (dif_pos h).trans (dif_neg (by omega))⟩

/-- **The chart at a vertex** of a numbered graph, for a common multiple `m` of the degrees of the
covers and coordinates `z` at the marked points of the curves.  A scalar `t` multiplies the branch
points by `t ^ m`. -/
abbrev vertexChart : VertexChart (Γ.genus v) (numPoints Γ ![] v) m (branchNumber Γ v) :=
  (vertexModel hd hm hΓ hz).toVertexChart

/-- The chart at a vertex with a stable curve. -/
theorem vertexChart_of_not_isPoint (h : ¬ IsPoint Γ ![] v) : ∃ hg hN hr,
    vertexChart hd hm hΓ hz = stableVertex (μ := fun i => placeDegree Γ v i) hg hz hN
      (fun i => placeDegree_pos i) hm (fun i => Nat.div_mul_cancel (placeDegree_dvd hΓ i)) hr := by
  obtain ⟨hg, hN, hr, _, h⟩ := vertexModel_of_not_isPoint hd hm hΓ hz h
  exact ⟨hg, hN, hr, congrArg VertexModel.toVertexChart h⟩

/-- The chart at the end of one cover. -/
theorem vertexChart_of_length_eq_one (h : IsPoint Γ ![] v) (h1 : (slots Γ ![] v).length = 1) :
    ∃ hg hn hr, vertexChart hd hm hΓ hz = .ofCover (d := placeDegree Γ v 0) hg hn hm
      (Nat.div_mul_cancel (placeDegree_dvd hΓ 0)) hr := by
  obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_one hd hm hΓ hz h h1
  exact ⟨hg, hn, hr, congrArg VertexModel.toVertexChart h⟩

/-- The chart at a node between two covers. -/
theorem vertexChart_of_length_eq_two (h : IsPoint Γ ![] v) (h2 : (slots Γ ![] v).length = 2) :
    ∃ hg hn hr, vertexChart hd hm hΓ hz = .ofNode (p := placeDegree Γ v 0) (q := placeDegree Γ v 1)
      hg hn hm (Nat.div_mul_cancel (placeDegree_dvd hΓ 0))
        (Nat.div_mul_cancel (placeDegree_dvd hΓ 1)) hr := by
  obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_two hd hm hΓ hz h h2
  exact ⟨hg, hn, hr, congrArg VertexModel.toVertexChart h⟩

end GromovWitten.FixedMaps

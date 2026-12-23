/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.ArcExponents
import Canon.Lemmas.QuantumTrace.SLn.DisjointFaces

/-!
# The degree of the value of a web of the triangle

The degree of an exponent of the triangle is the sum of its values on the sides.  The values of a
web with given states at its ends have the degree prescribed by the states, and the degree is
largest if all the states are highest.

## Main definitions

* `FurtherTheorems.SLnInjective.stateDegree n s`: the degree of an end with the state `s`.
* `FurtherTheorems.SLnInjective.sideDegree a`: the degree of an exponent of the triangle.

## Main results

* `FurtherTheorems.SLnInjective.stateDegree_lt`: higher states have higher degrees.
* `FurtherTheorems.SLnInjective.sideDegree_eq`: the degree of the value of a web.
-/

open scoped Manifold ContDiff
open Set Skein Surface SLnTriangle

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The degree of an end with the state `s`. -/
def stateDegree (n s : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ioo 0 n, sideExponent n s i

/-- Higher states have higher degrees. -/
theorem stateDegree_lt {n s t : ℕ} (h : s < t) (ht : t < n) :
    stateDegree n s < stateDegree n t := by
  refine Finset.sum_lt_sum (fun i hi => ?_) ⟨t, Finset.mem_Ioo.2 ⟨by omega, ht⟩, ?_⟩
  · unfold sideExponent
    have := (Finset.mem_Ioo.1 hi).2
    split_ifs <;> omega
  · unfold sideExponent
    rw [if_neg (by omega), if_pos le_rfl]
    omega

/-- The degree of the highest state is positive. -/
theorem stateDegree_pos {n : ℕ} (hn : 2 ≤ n) : 0 < stateDegree n (n - 1) := by
  refine Finset.sum_pos (fun i hi => ?_) ⟨1, Finset.mem_Ioo.2 ⟨one_pos, by omega⟩⟩
  have := Finset.mem_Ioo.1 hi
  rw [sideExponent, if_pos (by omega)]
  omega

variable {n : ℕ}

/-- The degree of an exponent of the triangle: the sum of its values on the sides. -/
def sideDegree (a : SmallVertex n → ℤ) : ℤ :=
  ∑ k : Fin 3, ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, a b

/-- A small vertex on a side is determined by one coordinate. -/
theorem smallVertex_eq {k : Fin 3} {b c : SmallVertex n} (hb : (b.1 (k + 2) : ℕ) = 0)
    (hc : (c.1 (k + 2) : ℕ) = 0) (h : (b.1 k : ℕ) = c.1 k) : b = c := by
  have h1 := coord_sum k b
  have h2 := coord_sum k c
  have hj : ∀ k j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
  refine Subtype.ext (funext fun j => Fin.ext ?_)
  obtain rfl | rfl | rfl := hj k j <;> omega

/-- The small vertices on a side are numbered by one of their coordinates. -/
theorem sum_side (g : ℕ → ℤ) (k : Fin 3) :
    ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, g (b.1 k) = ∑ i ∈ Finset.Ioo 0 n, g i := by
  refine Finset.sum_bij (fun b _ => (b.1 k : ℕ)) (fun b hb => ?_) (fun b hb c hc h =>
    smallVertex_eq (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hc).2 h)
    (fun i hi => ?_) fun _ _ => rfl
  · have h1 := coord_sum k b
    have h2 := (Finset.mem_filter.1 hb).2
    have h3 := (b.1 (k + 1)).isLt
    exact Finset.mem_Ioo.2 ⟨by omega, (b.1 k).isLt⟩
  · have hi' := Finset.mem_Ioo.1 hi
    obtain ⟨v, h1, h2, h3⟩ := exists_smallVertex (n := n) (k + 1) (i := n - i) (j := i) (by omega)
      hi'.2 (by omega)
    obtain ⟨e1, e2, -, -⟩ := fin_three_add k
    rw [e1] at h2
    rw [e2] at h3
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h3⟩

/-- The same with the other coordinate. -/
theorem sum_side' (g : ℕ → ℤ) (k : Fin 3) :
    ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, g (b.1 (k + 1)) =
      ∑ i ∈ Finset.Ioo 0 n, g i := by
  have h := sum_side (n := n) (fun i => g (n - i)) k
  refine Eq.trans (Finset.sum_congr rfl fun b hb => ?_) (h.trans ?_)
  · have h1 := coord_sum k b
    have h2 := (Finset.mem_filter.1 hb).2
    exact congrArg g (by omega)
  · refine Finset.sum_bij (fun i _ => n - i) (fun i hi => ?_) (fun i hi j hj h => ?_)
      (fun i hi => ⟨n - i, ?_, ?_⟩) fun _ _ => rfl
    · have := Finset.mem_Ioo.1 hi
      exact Finset.mem_Ioo.2 (by omega)
    · have := Finset.mem_Ioo.1 hi
      have := Finset.mem_Ioo.1 hj
      omega
    · have := Finset.mem_Ioo.1 hi
      exact Finset.mem_Ioo.2 (by omega)
    · have := Finset.mem_Ioo.1 hi
      omega

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {τ : IdealTriangulation D Unit (Fin 3)} {nE : ℕ}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)} {s : Fin nE → Bool → Fin n}

omit [IsManifold (𝓡∂ 2) ∞ D] in
/-- A boundary point of a triangle lies on exactly one side. -/
theorem existsUnique_mem_edgeSet {d : D} (hd : d ∈ (𝓡∂ 2).boundary D) :
    ∃! k, d ∈ τ.edgeSet (τ.side () k) := by
  obtain ⟨k, x, hx, rfl⟩ := (IdealTriangulation.mem_boundary_unit_iff τ).1 hd
  refine ⟨k, τ.faceMap_mem_edgeSet hx, fun l hl => by_contra fun hne => ?_⟩
  exact Set.disjoint_left.1 (τ.edgeSet_disjoint fun h =>
    hne (IdealTriangulation.side_unit_injective τ h)) hl (τ.faceMap_mem_edgeSet hx)

omit [IsManifold (𝓡∂ 2) ∞ D] in
open Classical in
/-- **The degree of the exponents prescribed by the ends of a web.** -/
theorem sideDegree_eq {a : SmallVertex n → ℤ} (ha : ∀ (k : Fin 3) (b : SmallVertex n),
    (b.1 (k + 2) : ℕ) = 0 → a b = endSum τ e s () k b) :
    sideDegree a = ∑ x : Fin nE × Bool with (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary D,
      stateDegree n (s x.1 x.2) := by
  have h1 : ∀ k : Fin 3, ∑ b : SmallVertex n with (b.1 (k + 2) : ℕ) = 0, a b =
      ∑ x : Fin nE × Bool, if (endFrame e x).proj.1 ∈ τ.edgeSet (τ.side () k) then
        stateDegree n (s x.1 x.2) else 0 := by
    intro k
    rw [Finset.sum_congr rfl fun b hb => ha k b (Finset.mem_filter.1 hb).2]
    unfold endSum
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => if_congr Iff.rfl ?_ rfl
    cases x.2
    · exact sum_side' (sideExponent n (s x.1 false)) k
    · exact sum_side (sideExponent n (s x.1 true)) k
  rw [sideDegree, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · obtain ⟨k, hk, hu⟩ := existsUnique_mem_edgeSet (τ := τ) hx
    rw [Finset.sum_eq_single k, if_pos hk]
    · exact fun l _ hl => if_neg fun h => hl (hu l h)
    · exact fun h => absurd (Finset.mem_univ k) h
  · refine Finset.sum_eq_zero fun k _ => if_neg fun h => hx ?_
    obtain ⟨_, l, y, -, hy, hyx⟩ := h
    exact (IdealTriangulation.mem_boundary_unit_iff τ).2 ⟨l, y, hy, hyx⟩

end FurtherTheorems.SLnInjective

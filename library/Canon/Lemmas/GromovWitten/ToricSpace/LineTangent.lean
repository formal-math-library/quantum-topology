/-
The tangent bundle of a toric threefold along an invariant curve.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.ChangeOfFrame
import Canon.Lemmas.GromovWitten.ToricSpace.Curves

/-!
# The tangent bundle along an invariant curve

The compact invariant curve of an interior side is a sphere with the coordinate `z`, which is `0` at
the fixed point of the first triangle and `∞` at that of the second one.  Along it the tangent
bundle of the toric threefold is the sum of three line bundles: the tangent bundle of the curve, of
degree `2`, and a summand of the normal bundle for each of the two vertices of the side.  The
summand `s` has the coordinate `i + 2 + s` in the chart of the first triangle and `j + 2 - s` in
that of the second one, where `i` and `j` are the numbers of the side in the two triangles.

## Main definition

* `GromovWitten.ToricTriangulation.InteriorSide.tangentDegree`: the degrees of the summands.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.changeOfFrame_line`: the change of frames.
* `GromovWitten.ToricTriangulation.InteriorSide.torusWeight_target`: the weights of the torus at the
  two ends.
-/

open Set
open scoped OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

namespace InteriorSide

variable (e : X.InteriorSide)

/-- The **degrees of the tangent bundle** along the invariant curve of a side: of the tangent bundle
of the curve, and of the summands of the normal bundle at the two vertices of the side. -/
def tangentDegree (e : X.InteriorSide) : Fin 3 → ℤ :=
  ![2, e.normalDegree.1, e.normalDegree.2]

/-- The barycentric coordinates of the third vertex of the first triangle in the second one. -/
theorem bary_target_apex (s : Fin 3) :
    X.bary e.target.1 (e.target.2 + 2 - s) (X.apex e.source) =
      if s = 0 then -1 else -e.tangentDegree s := by
  have h1 := X.det_rotate e.source.1 e.source.2
  have h2 := X.det_rotate e.target.1 e.target.2
  have h3 : X.vertex e.source.1 e.source.2 = X.vertex e.target.1 (e.target.2 + 1) :=
    e.vertex_target_succ.symm
  have h4 : X.vertex e.source.1 (e.source.2 + 1) = X.vertex e.target.1 e.target.2 :=
    e.vertex_target.symm
  have hrot (i : Fin 3) : i + 2 - 0 + 1 = i ∧ i + 2 - 0 + 2 = i + 1 ∧ i + 2 - 1 + 1 = i + 2 ∧
    i + 2 - 1 + 2 = i ∧ i + 2 - 2 + 1 = i + 1 ∧ i + 2 - 2 + 2 = i + 2 := by decide +revert
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrot e.target.2
  rw [h3, h4] at h1
  fin_cases s
  all_goals
    simp only [bary, planeDet, tangentDegree, normalDegree, framing, apex, start, finish, h3, h4,
      r1, r2, r3, r4, r5, r6, Prod.fst_sub, Prod.snd_sub, Fin.isValue, Fin.mk_one, Fin.zero_eta,
      Fin.reduceFinMk, if_true, Fin.reduceEq, reduceIte, one_ne_zero, Matrix.cons_val] at h1 h2 ⊢
  · linear_combination -h1
  · linear_combination h2
  · linear_combination h1

/-- The barycentric coordinates in the second triangle of the vertices of the first one. -/
theorem bary_target (s : Fin 3) :
    X.bary e.target.1 (e.target.2 + 2 - s) (X.vertex e.source.1 e.source.2) =
        (if s = 1 then 1 else 0) ∧
      X.bary e.target.1 (e.target.2 + 2 - s) (X.vertex e.source.1 (e.source.2 + 1)) =
        (if s = 2 then 1 else 0) := by
  have h3 : X.vertex e.source.1 e.source.2 = X.vertex e.target.1 (e.target.2 + 1) :=
    e.vertex_target_succ.symm
  have h4 : X.vertex e.source.1 (e.source.2 + 1) = X.vertex e.target.1 e.target.2 :=
    e.vertex_target.symm
  have h (j s : Fin 3) : (j + 2 - s = j + 1 ↔ s = 1) ∧ (j + 2 - s = j ↔ s = 2) := by
    decide +revert
  rw [h3, h4, bary_vertex, bary_vertex]
  simp only [(h _ _).1, (h _ _).2, and_self]

/-- The weights of the torus on the summands of the tangent bundle at the two ends of the curve. -/
theorem torusWeight_target {K : Type*} [CommRing K] (u : Fin 3 → K) (s : Fin 3) :
    X.torusWeight u e.target.1 (e.target.2 - s) = X.torusWeight u e.source.1 (e.source.2 + s) -
      e.tangentDegree s * X.torusWeight u e.source.1 e.source.2 := by
  have h1 (j s : Fin 3) : j - s = j + 2 - s + 1 := by decide +revert
  have hsum (f : Fin 3 → K) (i : Fin 3) : ∑ l, f l = f i + f (i + 1) + f (i + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · exact add_rotate _ _ _
    · exact (add_rotate _ _ _).symm
  have h2 (i : Fin 3) : i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i := by decide +revert
  rw [h1, torusWeight_eq_sum u e.source.1, hsum _ e.source.2, (e.bary_target s).1,
    (e.bary_target s).2, (h2 _).1, (h2 _).2]
  rw [← apex, e.bary_target_apex]
  fin_cases s
  · simp [tangentDegree]
    ring
  · simp
    ring
  · simp
    ring

/-- **The tangent bundle along the invariant curve of a side** is the sum of line bundles: the
change of frames from the chart of the first triangle to that of the second one, at a point `z`. -/
theorem changeOfFrame_line {z : ℂ} (hz : z ≠ 0) (w : Fin 3 → ℂ) (s : Fin 3) :
    changeOfFrame e.source.1 e.target.1 (e.line z) w (e.target.2 + 2 - s) =
      (if s = 0 then -1 else 1) * z ^ (-e.tangentDegree s) * w (e.source.2 + 2 + s) := by
  have hs : e.line z ∈ (chart e.source.1).source := by
    rw [chart_source, ← range_chartMap]
    exact ⟨_, rfl⟩
  have ht : e.line z ∈ (chart e.target.1).source := by
    rw [chart_source, ← range_chartMap]
    exact ⟨_, (e.chartMap_single hz).symm⟩
  have hc : chart e.source.1 (e.line z) = Pi.single (e.source.2 + 2) z := chart_chartMap _ _
  rw [changeOfFrame_apply hs ht, hc]
  have h0 := (e.bary_target s).1
  have h1 := (e.bary_target s).2
  have h2 : X.bary e.target.1 (e.target.2 + 2 - s) (X.vertex e.source.1 (e.source.2 + 2)) = _ :=
    e.bary_target_apex s
  have hD : e.tangentDegree 0 = 2 := rfl
  generalize e.tangentDegree = D at *
  generalize e.source.2 = i at *
  generalize hm : (fun j => X.bary e.target.1 (e.target.2 + 2 - s) (X.vertex e.source.1 j)) = m
  have hm' (j) : X.bary e.target.1 (e.target.2 + 2 - s) (X.vertex e.source.1 j) = m j :=
    congrFun hm j
  simp only [hm'] at h0 h1 h2 ⊢
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  clear hs ht hc hm hm'
  fin_cases i <;> fin_cases s <;> simp_all [Fin.sum_univ_three]

end InteriorSide

end GromovWitten.ToricTriangulation

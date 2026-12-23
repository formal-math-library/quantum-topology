/-
Lemmas only: the inside of the quadrilateral of a crossing.
-/
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.LinearCombination

/-!
# The inside of the quadrilateral of a crossing

A combination with positive weights of the four corners of a crossing is an interior point of
their hull, as the diagonals are independent.  So a point of a strand other than an end is interior, as the inner points of
the ladder are (`FoamCat.node_mem_interior`).

## Main results

* `FoamCat.mem_interior_of_strand`: the points inside the strands.
-/

open GlFoam Set

noncomputable section

namespace FoamCat

/-- A combination with positive weights of the ends of two independent diagonals is in the interior
of their hull. -/
theorem mem_interior_quad {A B C E : ℝ × ℝ}
    (hdet : (C.1 - A.1) * (E.2 - B.2) - (C.2 - A.2) * (E.1 - B.1) ≠ 0) {a b c e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (h1 : a + b + c + e = 1) :
    a • A + b • B + c • C + e • E ∈ interior (convexHull ℝ ({A, B, C, E} : Set (ℝ × ℝ))) := by
  set d := (C.1 - A.1) * (E.2 - B.2) - (C.2 - A.2) * (E.1 - B.1) with hd
  set y₀ := a • A + b • B + c • C + e • E with hy₀
  let u : ℝ × ℝ → ℝ := fun y =>
    ((y.1 - y₀.1) * (E.2 - B.2) - (y.2 - y₀.2) * (E.1 - B.1)) / d
  let v : ℝ × ℝ → ℝ := fun y =>
    ((C.1 - A.1) * (y.2 - y₀.2) - (C.2 - A.2) * (y.1 - y₀.1)) / d
  let δ := min (min a b) (min c e)
  have hδ : 0 < δ := lt_min (lt_min ha hb) (lt_min hc he)
  have hcu : Continuous fun y => |u y| := by fun_prop
  have hcv : Continuous fun y => |v y| := by fun_prop
  refine mem_interior.2 ⟨{y | |u y| < δ ∧ |v y| < δ}, fun y ⟨hu, hv⟩ => ?_,
    (isOpen_lt hcu continuous_const).inter (isOpen_lt hcv continuous_const),
    by simp [u, v, hδ]⟩
  obtain ⟨hu', hu''⟩ := abs_lt.1 hu
  obtain ⟨hv', hv''⟩ := abs_lt.1 hv
  have h2 : δ ≤ a ∧ δ ≤ b ∧ δ ≤ c ∧ δ ≤ e :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hw := (convex_convexHull ℝ ({A, B, C, E} : Set (ℝ × ℝ))).sum_mem
    (t := Finset.univ) (w := ![a - u y, b - v y, c + u y, e + v y]) (z := ![A, B, C, E])
    (fun i _ => by fin_cases i <;> simp <;> linarith [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2])
    (by simp [Fin.sum_univ_four]; linarith)
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
  convert hw using 1
  simp only [Fin.sum_univ_four]
  have e1 : u y * d = (y.1 - y₀.1) * (E.2 - B.2) - (y.2 - y₀.2) * (E.1 - B.1) :=
    div_mul_cancel₀ _ hdet
  have e2 : v y * d = (C.1 - A.1) * (y.2 - y₀.2) - (C.2 - A.2) * (y.1 - y₀.1) :=
    div_mul_cancel₀ _ hdet
  have f1 : u y * (C.1 - A.1) + v y * (E.1 - B.1) = y.1 - y₀.1 := mul_right_cancel₀ hdet
    (by linear_combination (C.1 - A.1) * e1 + (E.1 - B.1) * e2 - (y.1 - y₀.1) * hd)
  have f2 : u y * (C.2 - A.2) + v y * (E.2 - B.2) = y.2 - y₀.2 := mul_right_cancel₀ hdet
    (by linear_combination (C.2 - A.2) * e1 + (E.2 - B.2) * e2 - (y.2 - y₀.2) * hd)
  simp only [hy₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at f1 f2
  ext <;> simp <;> linarith

variable {D : DrawnDiagram} (c : Fin D.numCrossings)

/-- The corners in the order of the ladder are the ends of the two segments. -/
theorem corners_eq : corners D c = {D.tail (D.leftStrand c), D.tail (D.rightStrand c),
    D.head (D.leftStrand c), D.head (D.rightStrand c)} :=
  (D.corner_set c).symm

/-- The points inside the two strands of a crossing are interior points of the quadrilateral. -/
theorem mem_interior_of_strand {g : Fin D.numEdges} (hg : g = D.leftStrand c ∨ g = D.rightStrand c)
    {p : ℝ × ℝ} (hp : p ∈ openSegment ℝ (D.tail g) (D.head g)) :
    p ∈ interior (convexHull ℝ (corners D c)) := by
  rw [corners_eq]
  obtain ⟨hdet, X, ⟨α, α', hα, hα', hαs, hX⟩, ⟨β, β', hβ, hβ', hβs, hX'⟩⟩ := D.strands_cross c
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := hp
  set ε := min s s' / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hle : ε < s ∧ ε < s' := ⟨by linarith [min_le_left s s'], by linarith [min_le_right s s']⟩
  rcases hg with rfl | rfl
  · convert mem_interior_quad hdet (a := s - ε * α) (b := ε * β) (c := s' - ε * α') (e := ε * β')
      (by nlinarith) (by positivity) (by nlinarith) (by positivity)
      (by linear_combination hss - ε * hαs + ε * hβs) using 1
    have h := congrArg (ε • ·) (hX.trans hX'.symm)
    simp only [smul_add, smul_smul] at h
    simp only [sub_smul]
    linear_combination (norm := module) h
  · convert mem_interior_quad hdet (a := ε * α) (b := s - ε * β) (c := ε * α') (e := s' - ε * β')
      (by positivity) (by nlinarith) (by positivity) (by nlinarith)
      (by linear_combination hss + ε * hαs - ε * hβs) using 1
    have h := congrArg (ε • ·) (hX'.trans hX.symm)
    simp only [smul_add, smul_smul] at h
    simp only [sub_smul]
    linear_combination (norm := module) h

end FoamCat

end

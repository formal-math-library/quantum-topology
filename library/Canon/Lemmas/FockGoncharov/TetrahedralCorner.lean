/-
A plane chart at a corner of the surface of a tetrahedron.
-/
import Canon.Lemmas.Surface.TetrahedralSphere
import Canon.Lemmas.TopManifold.Boundary

/-!
# A corner of the surface of a tetrahedron

The open star of the corner `0` is projected to the plane along the direction `(1, 1, 1)` of the
other three coordinates; so the corner is not a boundary point.

## Main statement

* `FockGoncharov.TetrahedralCorner.corner_zero_notMem_boundary`.
-/

open Surface TetrahedralSphere Topology

noncomputable section

namespace FockGoncharov.TetrahedralCorner

/-- The least of `0`, `a` and `b`. -/
def low (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min 0 (min (w 0) (w 1))

/-- The coordinates of the point of the open star over a point of the plane. -/
def lift (w : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![1 - (w 0 + w 1 - 3 * low w), w 0 - low w, w 1 - low w, -low w]

/-- The projection. -/
def project (p : Space) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.1 1 - p.1 3, p.1 2 - p.1 3]

theorem low_project (p : Space) (hp : 0 < p.1 0) : low (project p) = -p.1 3 := by
  obtain ⟨p, ⟨h, hs⟩, h0⟩ := p
  simp only [low, project, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [mul_eq_zero, (show p 0 ≠ 0 from hp.ne'), false_or] at h0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  refine le_antisymm ?_ (le_min (by linarith) (le_min (by linarith) (by linarith)))
  rcases h0 with (e | e) | e
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

theorem lift_mem {w : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ 1 - (w 0 + w 1 - 3 * low w)) :
    lift w ∈ stdSimplex ℝ (Fin 4) ∧ lift w 0 * lift w 1 * lift w 2 * lift w 3 = 0 := by
  have a0 : low w ≤ 0 := min_le_left _ _
  have a1 : low w ≤ w 0 := (min_le_right _ _).trans (min_le_left _ _)
  have a2 : low w ≤ w 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨⟨fun j => ?_, by simp [lift, Fin.sum_univ_four]; ring⟩, ?_⟩
  · fin_cases j <;> simp [lift] <;> linarith
  · simp only [lift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases min_choice (0 : ℝ) (min (w 0) (w 1)) with e | e
    · simp [low, e]
    · rcases min_choice (w 0) (w 1) with e' | e'
      · rw [show w 0 - low w = 0 by rw [low, e, e', sub_self]]
        simp
      · rw [show w 1 - low w = 0 by rw [low, e, e', sub_self]]
        simp

/-- The chart. -/
def chart : OpenPartialHomeomorph Space (EuclideanSpace ℝ (Fin 2)) where
  toFun := project
  invFun w := if h : 0 ≤ 1 - (w 0 + w 1 - 3 * low w) then ⟨lift w, lift_mem h⟩
    else corner 0
  source := {p | 0 < p.1 0}
  target := {w | 0 < 1 - (w 0 + w 1 - 3 * low w)}
  map_source' p hp := by
    obtain ⟨⟨h, hs⟩, -⟩ := p.2
    rw [Fin.sum_univ_four] at hs
    show 0 < 1 - (project p 0 + project p 1 - 3 * low (project p))
    rw [low_project p hp]
    simp [project]
    have : (0 : ℝ) < p.1 0 := hp
    linarith
  map_target' w hw := by
    show 0 < (dite _ _ _ : Space).1 0
    rw [dif_pos hw.le]
    exact hw
  left_inv' p hp := by
    obtain ⟨⟨h, hs⟩, -⟩ := p.2
    rw [Fin.sum_univ_four] at hs
    have hl := low_project p hp
    rw [dif_pos (by rw [hl]; simp [project]; linarith [h 0])]
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j <;> simp [lift, hl] <;> simp [project] <;> linarith
  right_inv' w hw := by
    rw [dif_pos hw.le]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [project, lift]
  open_source := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  open_target := by
    unfold low
    exact isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
    fin_cases i <;>
      exact ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous lift := by
      refine continuous_pi fun j => ?_
      unfold lift low
      fin_cases j <;> simp <;> fun_prop
    refine ((hc.comp continuous_subtype_val).subtype_mk
      fun w => lift_mem (show (0 : ℝ) < 1 - (w.1 0 + w.1 1 - 3 * low w.1) from w.2).le).congr fun w => ?_
    refine Eq.symm ?_
    rw [Set.domRestrict_apply, dif_pos (show (0 : ℝ) < 1 - (w.1 0 + w.1 1 - 3 * low w.1) from w.2).le]
    rfl

/-- The corner `0` is not a boundary point. -/
theorem corner_zero_notMem_boundary : corner 0 ∉ TopManifold.boundary 2 Space := by
  refine TopManifold.notMem_boundary_of_mem_source chart ?_
  show (0 : ℝ) < (Pi.single 0 1 : Fin 4 → ℝ) 0
  simp

end FockGoncharov.TetrahedralCorner

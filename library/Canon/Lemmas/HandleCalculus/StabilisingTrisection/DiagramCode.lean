/-
The datum of the unbalanced diagram of genus one of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Diagram
import Canon.Trisection.Code

/-!
# The datum of the diagram of genus one with parameters `(0, 1, 0)`

The diagram `HandleCalculus.Stabilising.diagram` of the 4-sphere has two parallel curves and a third
one that crosses both once.

* `HandleCalculus.Stabilising.diagramCode`: its datum.
* `HandleCalculus.Stabilising.isCode_diagram`: it is one.
-/

open Set Trisection
open scoped Real

namespace HandleCalculus.Stabilising

/-- The datum with one `α`-curve that crosses the `β`-curve from one side and the `κ`-curve, which
is parallel to it. -/
def diagramCode : Code 1 where
  numAB := 1
  numBC := 0
  numCA := 1
  curveA _ := [Sum.inl 0, Sum.inr 0]
  curveB _ := [Sum.inl 0]
  curveC _ := [Sum.inr 0]
  signAB _ := 1
  signBC := Fin.elim0
  signCA _ := -1
  curveA_once := ⟨by simp, by rintro (x | x) <;> fin_cases x <;> simp⟩
  curveB_once := ⟨by simp, by rintro (x | x); exacts [by fin_cases x; simp, x.elim0]⟩
  curveC_once := ⟨by simp, by rintro (x | x); exacts [x.elim0, by fin_cases x; simp]⟩

/-- Two curves of the diagram cross with the sign of the determinant of their directions. -/
theorem isCrossing_diagramCurve {c c' : Fin 3} {i j : Fin 1} {s t : ℝ} {ε : ℤˣ}
    (he : diagramCurve c i (Circle.exp s) = diagramCurve c' j (Circle.exp t))
    (hd : 0 < ((ε : ℤ) : ℝ) * ((![(1, 0), (0, 1), (0, 1)] c : ℝ × ℝ).1 *
      (![(1, 0), (0, 1), (0, 1)] c' : ℝ × ℝ).2 - (![(1, 0), (0, 1), (0, 1)] c : ℝ × ℝ).2 *
      (![(1, 0), (0, 1), (0, 1)] c' : ℝ × ℝ).1)) :
    IsCrossing (Manifold.FlatTorus.orientation 2) (diagramCurve c i) (diagramCurve c' j) s t ε := by
  refine ⟨he, fun e hor => TorusCurves.det_pos hor ?_⟩
  rw [velocity_diagramCurve, velocity_diagramCurve]
  have h2 : 0 < (2 * π)⁻¹ * (2 * π)⁻¹ := by positivity
  calc (0 : ℝ) < _ := mul_pos h2 hd
    _ = _ := by simp; ring

/-- The datum of the diagram. -/
theorem isCode_diagram : IsCode diagram diagramCode := by
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, by positivity⟩
  have hpi : π ∈ Ico 0 (2 * π) := ⟨hp.le, by linarith⟩
  have hc : ∀ (c : Fin 3) (i : Fin 1) (c' : Fin 3) (j : Fin 1) (s t : ℝ),
      diagramCurve c i (Circle.exp s) = diagramCurve c' j (Circle.exp t) ↔
        Circle.exp (diagramAngles c s).1 = Circle.exp (diagramAngles c' t).1 ∧
          Circle.exp (diagramAngles c s).2 = Circle.exp (diagramAngles c' t).2 := by
    intro c i c' j s t
    rw [← TorusCurves.coord_bijective.1.eq_iff, coord_diagramCurve, coord_diagramCurve, Prod.ext_iff]
  refine ⟨Sum.elim (fun _ => 0) fun _ => π, fun _ => 0, fun _ => 0, ?_, fun _ => h0, fun _ => h0,
    fun i => by simp [diagramCode, hp], fun i => by simp [diagramCode],
    fun i => by simp [diagramCode], ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro (x | x)
    exacts [h0, hpi]
  · exact fun i j x _ _ => isCrossing_diagramCurve (c := 0) (c' := 1) (i := i) (j := j) (ε := 1)
      ((hc _ _ _ _ _ _).2 (by simp [diagramAngles])) (by simp)
  · intro i j s hs t ht h
    have h := (hc 0 i 1 j s t).1 h
    simp only [diagramAngles] at h
    exact ⟨(0 : Fin 1), List.mem_cons_self, List.mem_cons_self,
      (TorusCurves.eq_of_exp_eq hs h0 h.1).symm, TorusCurves.eq_of_exp_eq h0 ht h.2⟩
  · exact fun i j x => x.elim0
  · exact fun i j s hs t ht h =>
      (disjoint_left.1 (disjoint_parallel i j) (mem_range_self _) ⟨_, h.symm⟩).elim
  · exact fun i j x _ _ => isCrossing_diagramCurve (c := 2) (c' := 0) (i := i) (j := j) (ε := -1)
      ((hc _ _ _ _ _ _).2 (by simp [diagramAngles])) (by simp)
  · intro i j s hs t ht h
    have h := (hc 2 i 0 j s t).1 h
    simp only [diagramAngles] at h
    exact ⟨(0 : Fin 1), List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      (TorusCurves.eq_of_exp_eq hs h0 h.2).symm, TorusCurves.eq_of_exp_eq hpi ht h.1⟩

end HandleCalculus.Stabilising

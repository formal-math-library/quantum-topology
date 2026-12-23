/-
The angles as coordinates on the once-punctured torus.
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The angles as coordinates on the once-punctured torus

Near every point the two angles, counted in full turns, are a chart of the once-punctured torus with
values in the complex plane.  In these charts the two triangles of the torus are read as shears.

## Main statements

* `FurtherTheory.TorusChart.exists_chart`: the charts.
* `FurtherTheory.TorusChart.eventuallyEq_faceMap`: the triangles in a chart.
* `FurtherTheory.TorusChart.isOrientationPreservingAt_shear`: the shears preserve orientation.
-/

open Topology Set Surface

noncomputable section

namespace FurtherTheory.TorusChart

/-- The point of the torus with the angles `2π re w` and `2π im w`. -/
def angles (w : ℂ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * w.re), Circle.exp (2 * Real.pi * w.im))

theorem angles_add (v w : ℂ) : angles (v + w) = angles v * angles w := by
  simp [angles, mul_add, Circle.exp_add]

theorem isLocalHomeomorph_angles : IsLocalHomeomorph angles := by
  have h : IsLocalHomeomorph fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    isLocalHomeomorph_circleExp.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isLocalHomeomorph
  intro w
  obtain ⟨e, he, h1⟩ := h w.re
  obtain ⟨e', he', h1'⟩ := h w.im
  refine ⟨Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph.trans (e.prod e'),
    by simp [he, he'], funext fun v => ?_⟩
  exact Prod.ext (congrFun h1 v.re) (congrFun h1' v.im)

/-- **The angles are coordinates** near every point. -/
theorem exists_chart (x : puncturedTorus) :
    ∃ e : OpenPartialHomeomorph puncturedTorus ℂ, x ∈ e.source ∧
      ∀ w ∈ e.target, (e.symm w : Circle × Circle) = angles w := by
  have hpi := Real.two_pi_pos.ne'
  obtain ⟨a, ha⟩ : ∃ w, angles w = x := by
    refine ⟨⟨Complex.arg (x : Circle × Circle).1 / (2 * Real.pi),
      Complex.arg (x : Circle × Circle).2 / (2 * Real.pi)⟩, Prod.ext ?_ ?_⟩
    · show Circle.exp (2 * Real.pi * (_ / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ hpi, Circle.exp_arg]
    · show Circle.exp (2 * Real.pi * (_ / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ hpi, Circle.exp_arg]
  obtain ⟨φ, hφ, h⟩ := isLocalHomeomorph_angles a
  have hx : (x : Circle × Circle) ∈ φ.target := by
    rw [← ha, h]
    exact φ.map_source hφ
  refine ⟨φ.symm.subtypeRestr ⟨x⟩, by simpa using hx, fun w hw => ?_⟩
  have h1 := (φ.symm.subtypeRestr ⟨x⟩).map_target hw
  have h2 : φ.symm ((φ.symm.subtypeRestr ⟨x⟩).symm w : Circle × Circle) = w :=
    (φ.symm.subtypeRestr ⟨x⟩).right_inv hw
  rw [φ.symm.subtypeRestr_source] at h1
  rw [h, ← φ.right_inv h1, h2]

/-- The triangle `f` of the torus, opened out in the plane: it is the triangle with the corners
`0`, `1`, `i`, sheared. -/
def shear (f : Fin 2) (w : ℂ) : ℂ := if f = 0 then w + w.im else w + w.re * Complex.I

theorem continuous_shear (f : Fin 2) : Continuous (shear f) := by
  unfold shear
  split_ifs <;> fun_prop

/-- **The triangles in a chart** by the angles are sheared. -/
theorem eventuallyEq_faceMap {e : OpenPartialHomeomorph puncturedTorus ℂ}
    (he : ∀ w ∈ e.target, (e.symm w : Circle × Circle) = angles w) {f : Fin 2}
    {σ : ℂ → puncturedTorus} (hσ : ∀ x : idealTriangle, σ (x.1 1 + x.1 2 * Complex.I) =
      IdealTriangulation.puncturedTorus.faceMap f x) {w : ℂ} (h0 : 0 < w.re) (h1 : 0 < w.im)
    (h2 : w.re + w.im < 1) (hw : σ w ∈ e.source) :
    e ∘ σ =ᶠ[𝓝 w] fun y => e (σ w) + (shear f y - shear f w) := by
  have hσ' : ∀ y : ℂ, 0 < y.re → 0 < y.im → y.re + y.im < 1 →
      (σ y : Circle × Circle) = angles (shear f y) := fun y h0 h1 h2 => by
    have hy : (![1 - y.re - y.im, y.re, y.im] : Fin 3 → ℝ) ∈ idealTriangle := by
      rw [mem_idealTriangle_iff]
      refine ⟨fun i => ?_, by simp; ring, fun i => ?_⟩
      · fin_cases i <;> simp <;> linarith
      · fin_cases i <;> simp <;> linarith
    have h := hσ ⟨_, hy⟩
    have e1 : ((y.re : ℂ) + y.im * Complex.I) = y := Complex.re_add_im y
    simp only [Matrix.cons_val_one, Matrix.cons_val, e1] at h
    rw [h, IdealTriangulation.puncturedTorus_faceMap_coe]
    fin_cases f
    · exact (IdealTriangulation.torusMap_zero _).trans (by simp [angles, shear])
    · exact (IdealTriangulation.torusMap_one _).trans (by simp [angles, shear, add_comm])
  have hc : Continuous fun y => e (σ w) + (shear f y - shear f w) := by
    have := continuous_shear f
    fun_prop
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0,
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1,
    (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const).mem_nhds h2,
    hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (by simpa using e.map_source hw))]
    with y hy0 hy1 hy2 hy
  have e1 := he _ hy
  have e2 := he _ (e.map_source hw)
  rw [e.left_inv hw] at e2
  have e3 : angles (e (σ w) + (shear f y - shear f w)) * angles (shear f w) =
      angles (e (σ w)) * angles (shear f y) := by
    rw [← angles_add, ← angles_add]
    congr 1
    ring
  rw [← e2, hσ' w h0 h1 h2, ← hσ' y hy0 hy1 hy2, mul_comm, mul_right_inj, ← e1] at e3
  rw [Function.comp_apply, ← Subtype.ext e3, e.right_inv hy]

/-- A shear preserves orientation. -/
theorem isOrientationPreservingAt_shear (f : Fin 2) (c w : ℂ) :
    IsOrientationPreservingAt (fun y => c + (shear f y - shear f w)) w := by
  have hc := continuous_shear f
  refine isOrientationPreservingAt_of_segment one_pos (by fun_prop) fun t _ y hy h => hy.2 ?_
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  unfold shear at h1 h2
  split_ifs at h1 h2
  · simp at h1 h2
    have hi : y.im = w.im := by linear_combination h2
    rw [hi] at h1
    exact Complex.ext (by linear_combination h1) hi
  · simp at h1 h2
    have hr : y.re = w.re := by linear_combination h1
    rw [hr] at h2
    exact Complex.ext hr (by linear_combination h2)

end FurtherTheory.TorusChart

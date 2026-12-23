/-
The maps whose volume forms make up the edges of the wheel.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.CornerMap

/-!
# The maps of the edges of the wheel

Three bulk points near a boundary point, of heights about `1 : 2 : 17`, are joined in a circle, and
each of them with one of three points on another part of the boundary.  Each edge has its own map
to `ℝ³`; the first component of this map vanishes unless the two points lie in a certain position.

## Main definitions

* `FurtherProofs.SeamWheel.middleLowMap`, `highMiddleMap`, `highLowMap`: the maps of the circle.
* `FurtherProofs.SeamWheel.leafMap`, `lastMap`: those of the edges to the boundary.
* `FurtherProofs.SeamWheel.edgeMap`: all of them.
* `FurtherProofs.SeamWheel.fieldMap`: the map of the third boundary field.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The map of an edge from the lowest to the middle point. -/
def middleLowMap : E₄ × E₄ → Fin 3 → ℝ :=
  cornerMap (fun _ => 1) ![2, 1, 0, 0] ![10, 5, 10, 10] 2 3

/-- The map of an edge from the middle to the highest point. -/
def highMiddleMap : E₄ × E₄ → Fin 3 → ℝ :=
  cornerMap (fun _ => 1) ![8, 0, 0, 0] ![2, 100, 1, 10] 1 3

/-- The map of an edge from the lowest to the highest point. -/
def highLowMap : E₄ × E₄ → Fin 3 → ℝ :=
  cornerMap (fun u => Real.smoothTransition (u 1)) ![35 / 2, 1, 3, 0] ![10, 20, 1, 1] 0 1

/-- Bounds for a quotient as bounds for the numerator. -/
theorem bounds_of_abs_lt {a c f t : ℝ} (ha : 0 < a) (hf : 0 < f)
    (h : |a * (f⁻¹ * t - c)| < 2) : (c - 2 / a) * f < t ∧ t < (c + 2 / a) * f := by
  have h1 : |f⁻¹ * t - c| < 2 / a := by
    rwa [abs_mul, abs_of_pos ha, ← lt_div_iff₀' ha] at h
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  constructor
  · rw [← lt_div_iff₀ hf, div_eq_inv_mul t f]
    linarith
  · rw [← div_lt_iff₀ hf, div_eq_inv_mul t f]
    linarith

theorem bounds_zero {a c : ℝ} {u v : E₄} (ha : 0 < a) (hv : 0 < v 0)
    (h : |a * (relativePosition u v 0 - c)| < 2) :
    (c - 2 / a) * v 0 < u 0 ∧ u 0 < (c + 2 / a) * v 0 :=
  bounds_of_abs_lt ha hv (by rwa [relativePosition_apply_zero] at h)

theorem bounds_ne_zero {a c : ℝ} {u v : E₄} {k : Fin (3 + 1)} (hk : k ≠ 0) (ha : 0 < a)
    (hv : 0 < v 0) (h : |a * (relativePosition u v k - c)| < 2) :
    (c - 2 / a) * v 0 < u k - v k ∧ u k - v k < (c + 2 / a) * v 0 :=
  bounds_of_abs_lt ha hv (by rwa [relativePosition_apply hk] at h)

/-- The middle point lies a little more than twice as high as the lowest and to its right. -/
theorem bounds_middleLow {u v : E₄} (hv : 0 < v 0) (h : middleLowMap (u, v) 0 ≠ 0) :
    (9 / 5 * v 0 < u 0 ∧ u 0 < 11 / 5 * v 0) ∧
      (3 / 5 * v 0 < u 1 - v 1 ∧ u 1 - v 1 < 7 / 5 * v 0) ∧
      (-(1 / 5) * v 0 < u 2 - v 2 ∧ u 2 - v 2 < 1 / 5 * v 0) ∧
        (-(1 / 5) * v 0 < u 3 - v 3 ∧ u 3 - v 3 < 1 / 5 * v 0) := by
  have h' := fun k => (of_cornerMap_ne_zero h k).2.2
  have h0 := bounds_zero (a := 10) (c := 2) (by norm_num) hv (h' 0)
  have h1 := bounds_ne_zero (a := 5) (c := 1) (by decide) (by norm_num) hv (h' 1)
  have h2 := bounds_ne_zero (a := 10) (c := 0) (by decide) (by norm_num) hv (h' 2)
  have h3 := bounds_ne_zero (a := 10) (c := 0) (by decide) (by norm_num) hv (h' 3)
  norm_num at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

/-- The highest point lies about eight times as high as the middle one. -/
theorem bounds_highMiddle {u v : E₄} (hv : 0 < v 0) (h : highMiddleMap (u, v) 0 ≠ 0) :
    (7 * v 0 < u 0 ∧ u 0 < 9 * v 0) ∧
      (-(1 / 50) * v 0 < u 1 - v 1 ∧ u 1 - v 1 < 1 / 50 * v 0) ∧
      (-2 * v 0 < u 2 - v 2 ∧ u 2 - v 2 < 2 * v 0) ∧
        (-(1 / 5) * v 0 < u 3 - v 3 ∧ u 3 - v 3 < 1 / 5 * v 0) := by
  have h' := fun k => (of_cornerMap_ne_zero h k).2.2
  have h0 := bounds_zero (a := 2) (c := 8) (by norm_num) hv (h' 0)
  have h1 := bounds_ne_zero (a := 100) (c := 0) (by decide) (by norm_num) hv (h' 1)
  have h2 := bounds_ne_zero (a := 1) (c := 0) (by decide) (by norm_num) hv (h' 2)
  have h3 := bounds_ne_zero (a := 10) (c := 0) (by decide) (by norm_num) hv (h' 3)
  norm_num at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

/-- The highest point lies between seventeen and eighteen times as high as the lowest. -/
theorem bounds_highLow {u v : E₄} (hv : 0 < v 0) (h : highLowMap (u, v) 0 ≠ 0) :
    (173 / 10 * v 0 < u 0 ∧ u 0 < 177 / 10 * v 0) ∧
      (9 / 10 * v 0 < u 1 - v 1 ∧ u 1 - v 1 < 11 / 10 * v 0) ∧
      (v 0 < u 2 - v 2 ∧ u 2 - v 2 < 5 * v 0) ∧
        (-2 * v 0 < u 3 - v 3 ∧ u 3 - v 3 < 2 * v 0) := by
  have h' := fun k => (of_cornerMap_ne_zero h k).2.2
  have h0 := bounds_zero (a := 10) (c := 35 / 2) (by norm_num) hv (h' 0)
  have h1 := bounds_ne_zero (a := 20) (c := 1) (by decide) (by norm_num) hv (h' 1)
  have h2 := bounds_ne_zero (a := 1) (c := 3) (by decide) (by norm_num) hv (h' 2)
  have h3 := bounds_ne_zero (a := 1) (c := 0) (by decide) (by norm_num) hv (h' 3)
  norm_num at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

/-- The plateau around the place of the boundary field `j`. -/
def outerBox (j : Fin 3) : E₄ → ℝ :=
  boxPlateau ![0, 10 * (j : ℕ), 0, 0] fun _ => 1

/-- The plateau over the slope on which `outerBox j` falls. -/
def slopeBox (j : Fin 3) : E₄ → ℝ :=
  boxPlateau ![0, 10 * (j : ℕ) + 2, 0, 0] ![1, 1, 1 / 2, 1 / 2]

/-- The plateau that fixes the scale. -/
def scaleBox : E₄ → ℝ :=
  boxPlateau 0 ![1, 1 / 4, 1, 1]

theorem hasFDerivAt_outerBox (j : Fin 3) (w : E₄) :
    HasFDerivAt (outerBox j) (fderiv ℝ (outerBox j) w) w :=
  (contDiff_boxPlateau.differentiable (by simp) w).hasFDerivAt

theorem hasFDerivAt_slopeBox (j : Fin 3) (w : E₄) :
    HasFDerivAt (slopeBox j) (fderiv ℝ (slopeBox j) w) w :=
  (contDiff_boxPlateau.differentiable (by simp) w).hasFDerivAt

theorem hasFDerivAt_scaleBox (w : E₄) : HasFDerivAt scaleBox (fderiv ℝ scaleBox w) w :=
  (contDiff_boxPlateau.differentiable (by simp) w).hasFDerivAt

/-- The map of an edge to one of the first two boundary fields. -/
def leafMap (j : Fin 3) (z : E₄ × E₄) : Fin 3 → ℝ :=
  ![window 200 z.1 * outerBox j z.2, z.2 2, z.2 3]

/-- The map of an edge to the last boundary field. -/
def lastMap (z : E₄ × E₄) : Fin 3 → ℝ :=
  ![scaleBox z.1 * slopeBox 2 z.2, z.1 2, z.1 3]

/-- The map of the last boundary field itself. -/
def fieldMap (w : E₄) : Fin 3 → ℝ :=
  ![outerBox 2 w, w 2, w 3]

/-- The maps of the edges, on the coordinates of the first point near the seam and on those of the
second near the seam and near the other part of the boundary. -/
def edgeMap (i : Fin 6) (z : E₄ × E₄ × E₄) : Fin 3 → ℝ :=
  ![leafMap 0 (z.1, z.2.2), leafMap 1 (z.1, z.2.2), middleLowMap (z.1, z.2.1),
    highMiddleMap (z.1, z.2.1), highLowMap (z.2.1, z.1), lastMap (z.1, z.2.2)] i

theorem fderiv_leafMap_apply {j : Fin 3} {z : E₄ × E₄} (h : ∀ k, |z.1 k| < 200) (e : E₄ × E₄) :
    fderiv ℝ (leafMap j) z e = ![fderiv ℝ (outerBox j) z.2 e.2, e.2 2, e.2 3] := by
  have h1 := (hasFDerivAt_outerBox j z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := E₄) (F := E₄))
  have h2 := hasFDerivAt_vec (f := ![fun w : E₄ × E₄ => outerBox j w.2, fun w => w.2 2,
    fun w => w.2 3]) (f' := ![_, _, _]) h1
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).hasFDerivAt.comp z hasFDerivAt_snd)
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).hasFDerivAt.comp z hasFDerivAt_snd)
  have hev : leafMap j =ᶠ[𝓝 z] fun w => ![outerBox j w.2, w.2 2, w.2 3] := by
    filter_upwards [continuousAt_fst.eventually (eventually_window_eq_one (by norm_num) h)]
      with w hw
    rw [leafMap, hw, one_mul]
  rw [(h2.congr_of_eventuallyEq hev).fderiv]
  funext k
  fin_cases k <;> rfl

theorem fderiv_lastMap_apply {z : E₄ × E₄} (e : E₄ × E₄) :
    fderiv ℝ lastMap z e = ![slopeBox 2 z.2 * fderiv ℝ scaleBox z.1 e.1 +
      scaleBox z.1 * fderiv ℝ (slopeBox 2) z.2 e.2, e.1 2, e.1 3] := by
  have h1 := (hasFDerivAt_scaleBox z.1).comp z (hasFDerivAt_fst (𝕜 := ℝ) (E := E₄) (F := E₄))
  have h1' := (hasFDerivAt_slopeBox 2 z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ) (E := E₄) (F := E₄))
  have h2 := hasFDerivAt_vec (f := ![fun w : E₄ × E₄ => scaleBox w.1 * slopeBox 2 w.2,
    fun w => w.1 2, fun w => w.1 3]) (f' := ![_, _, _]) (h1.mul h1')
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).hasFDerivAt.comp z hasFDerivAt_fst)
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).hasFDerivAt.comp z hasFDerivAt_fst)
  have h3 : HasFDerivAt lastMap _ z := h2
  rw [h3.fderiv]
  funext k
  fin_cases k
  · exact add_comm _ _
  · rfl
  · rfl

theorem fderiv_fieldMap_apply {w : E₄} (e : E₄) :
    fderiv ℝ fieldMap w e = ![fderiv ℝ (outerBox 2) w e, e 2, e 3] := by
  have h2 := hasFDerivAt_vec (f := ![outerBox 2, fun w => w 2, fun w => w 3]) (f' := ![_, _, _])
    (hasFDerivAt_outerBox 2 w)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).hasFDerivAt (x := w))
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).hasFDerivAt (x := w))
  have h3 : HasFDerivAt fieldMap _ w := h2
  rw [h3.fderiv]
  funext k
  fin_cases k <;> rfl

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

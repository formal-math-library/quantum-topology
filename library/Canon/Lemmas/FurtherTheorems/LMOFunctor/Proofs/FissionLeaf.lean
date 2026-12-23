/-
The core and the parallel of a leaf on the way to its box model and back.
-/
import Canon.Bridge.Proofs.Clasper.Model.BackModel

/-!
# The core and the parallel of a leaf in its box model

A leaf over star charts goes to its box model and back by maps that keep its core.  Its parallel
slides back to its place off the core.

## Main results

* `FurtherTheorems.LMOFunctor.leafBack_circle`, `endMap_circle`: the core.
* `FurtherTheorems.LMOFunctor.lineMap_mem_leafDomain`: the slide of the parallel.
-/

open Set Clasper Clasper.ModelBridge
open Canon.Clasper (Constituent)

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- Before the arm begins the plane of the hairpin of a leaf is level. -/
theorem armRise_eq_zero {u : ℝ} (h : u ≤ 1) (y : ℝ) : armRise .diskLeaf u y = 0 := by
  have h1 : endX u ≤ 1 := by
    have e : endUExt 1 = 1 := by
      rw [endUExt_eq (by norm_num), endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)]
    have e' := endX_props.2.1 1
    rw [e] at e'
    exact ((strictMono_of_exists_hasDerivAt endX_props.2.2.2).monotone h).trans e'.le
  simp [armRise, armLift, armSlope, step_eq_zero (by norm_num : (1 : ℝ) < 8 / 5) h1]

/-- Around the hole of a leaf the way back to its box, over a point of the plane. -/
theorem leafBack_eq {u v : ℝ} (h : 1 ≤ u ^ 2 + v ^ 2) (hu : |u| ≤ 101 / 100)
    (hv : |v| ≤ 101 / 100) : leafBack !₂[u, v, 0] =
      !₂[settle u, v / breadth, settle (-armRise .diskLeaf u (v / breadth) / 3)] := by
  have hb : breadth = 249 / 200 := rfl
  have hd : 16 / 25 ≤ holeDist !₂[u, v, 0] := by
    have e : holeDist !₂[u, v, 0] = u ^ 2 + (v / breadth) ^ 2 := by simp [holeDist]
    have e' : (v / breadth) ^ 2 = 40000 / 62001 * v ^ 2 := by rw [hb]; ring
    rw [e, e']
    nlinarith [sq_nonneg u]
  have hu' : u ≤ 79 / 50 := by linarith [le_abs_self u]
  have hv' : |v / breadth| ≤ 1 := by
    rw [abs_div, hb, abs_of_pos (by norm_num : (0 : ℝ) < 249 / 200), div_le_one (by norm_num)]
    linarith
  rw [leafBack, holePush_eq_self hd]
  ext i
  fin_cases i
  · simp [endBack, endSettle, endSolve, (axisRun_bounds (s := u)).1 hu']
  · simp [endBack, endSettle, endSolve, slotStep_eq_zero hu', settle_eq_self hv']
  · simp [endBack, endSettle, endSolve]

/-- The core of a leaf in its box. -/
theorem leafBack_circle {z : ℂ} (hz : ‖z‖ = 1) :
    leafBack (planeChart.symm (0, z)) = !₂[z.re, z.im / breadth, 0] := by
  have hu := (Complex.abs_re_le_norm z).trans hz.le
  have hv := (Complex.abs_im_le_norm z).trans hz.le
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    rw [← one_pow 2, ← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have := leafBack_eq h.ge (hu.trans (by norm_num)) (hv.trans (by norm_num))
  rw [armRise_eq_zero (le_of_abs_le hu), neg_zero, zero_div, settle_eq_self hu,
    settle_eq_self (by norm_num)] at this
  exact this

/-- The core of a leaf comes back from its box. -/
theorem endMap_circle {z : ℂ} (hz : ‖z‖ = 1) : endMap !₂[z.re, z.im / breadth, 0] = (0, z) := by
  have hu := (Complex.abs_re_le_norm z).trans hz.le
  have hv := (Complex.abs_im_le_norm z).trans hz.le
  have hv' : |z.im / breadth| ≤ 1 := by
    rw [abs_div, breadth, abs_of_pos (by norm_num : (0 : ℝ) < 249 / 200), div_le_one (by norm_num)]
    linarith
  have h1 : z.re ≤ 1 := le_of_abs_le hu
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [endMap, endStages, step_eq_zero (by norm_num : (1 : ℝ) < 8 / 5) h1, squeeze_eq_self]
  · simp [endMap, endStages, endU_eq_squeeze h1, squeeze_eq_self hu]
  · simp [endMap, endStages, squeeze_eq_self hv', mul_div_cancel₀,
      show breadth ≠ 0 by norm_num [breadth]]

/-- The way of a point of the parallel of a leaf to its box and back. -/
theorem endMap_leafBack {z : ℂ} (hz : ‖z‖ = 101 / 100) :
    |(endMap (leafBack (planeChart.symm (0, z)))).1| < 1 ∧
      (endMap (leafBack (planeChart.symm (0, z)))).2.im = z.im ∧
      (|z.re| ≤ 1 → endMap (leafBack (planeChart.symm (0, z))) = (0, z)) ∧
      (1 < z.re → (endMap (leafBack (planeChart.symm (0, z)))).2.re ∈ Ioo (1 : ℝ) (11 / 5)) ∧
      (z.re < -1 → (endMap (leafBack (planeChart.symm (0, z)))).2.re ∈
        Ioo (-(101 / 100) : ℝ) (-1)) := by
  have hu := (Complex.abs_re_le_norm z).trans hz.le
  have hv := (Complex.abs_im_le_norm z).trans hz.le
  have h : z.re ^ 2 + z.im ^ 2 = (101 / 100) ^ 2 := by
    rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hv' : |z.im / breadth| ≤ 1 := by
    rw [abs_div, breadth, abs_of_pos (by norm_num : (0 : ℝ) < 249 / 200), div_le_one (by norm_num)]
    linarith
  have hb : breadth ≠ 0 := by norm_num [breadth]
  have hs1 : settle 1 = 1 := settle_eq_self (by norm_num)
  have hs := abs_lt.1 (abs_settle_lt z.re)
  rw [show leafBack (planeChart.symm (0, z)) = _ from leafBack_eq (by rw [h]; norm_num) hu hv]
  set q : EuclideanSpace ℝ (Fin 3) := !₂[settle z.re, z.im / breadth,
    settle (-armRise .diskLeaf z.re (z.im / breadth) / 3)] with hq
  have hmem : endMap q ∈ diskLeafDomain := endMap_mem (show settle z.re < 61 / 10 by linarith)
  have e0 : (endMap q).2.re = endU (settle z.re) := by simp [endMap, endStages, hq]
  refine ⟨hmem.elim (fun h => h.1) fun h => h.1, ?_, fun h1 => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · simp [endMap, endStages, hq, squeeze_eq_self hv', mul_div_cancel₀, hb]
  · have h2 : z.re ≤ 1 := le_of_abs_le h1
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [endMap, endStages, hq, armRise_eq_zero h2, settle_eq_self h1, settle_eq_self,
        step_eq_zero (by norm_num : (1 : ℝ) < 8 / 5) h2, squeeze_eq_self]
    · rw [e0, settle_eq_self h1, endU_eq_squeeze h2, squeeze_eq_self h1]
    · simp [endMap, endStages, hq, squeeze_eq_self hv', mul_div_cancel₀, hb]
  · have h2 := strictMono_settle h1
    have h3 := strictMono_endU (hs1 ▸ h2)
    have h4 := strictMono_endU hs.2
    rw [endU_eq_squeeze le_rfl, squeeze_eq_self (by norm_num)] at h3
    rw [endU_eq_line (x := 2) (by norm_num)] at h4
    exact ⟨e0 ▸ h3, e0 ▸ h4.trans (by norm_num)⟩
  · have h2 := strictMono_settle h1
    rw [settle_neg, hs1] at h2
    have h3 := strictMono_squeeze h2
    rw [squeeze_eq_self (x := -1) (by norm_num)] at h3
    rw [e0, endU_eq_squeeze (by linarith)]
    exact ⟨(abs_lt.1 (abs_squeeze_lt _)).1, h3⟩

/-- The parallel of a leaf slides from the place to which it comes back to its old place, in the
domain of the star chart off the core. -/
theorem lineMap_mem_leafDomain {z : ℂ} (hz : ‖z‖ = 101 / 100) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (endMap (leafBack (planeChart.symm (0, z)))) ((0 : ℝ), z) t ∈ leafDomain ∧
      ¬((AffineMap.lineMap (endMap (leafBack (planeChart.symm (0, z)))) ((0 : ℝ), z) t : ℝ × ℂ).1 =
          0 ∧
        ‖(AffineMap.lineMap (endMap (leafBack (planeChart.symm (0, z)))) ((0 : ℝ), z) t :
          ℝ × ℂ).2‖ = 1) := by
  obtain ⟨hh, him, hmid, hpos, hneg⟩ := endMap_leafBack hz
  set p := endMap (leafBack (planeChart.symm (0, z)))
  have hv := (Complex.abs_im_le_norm z).trans hz.le
  have e1 : (AffineMap.lineMap p ((0 : ℝ), z) t : ℝ × ℂ).1 = (1 - t) * p.1 := by
    simp [AffineMap.lineMap_apply_module]
  have e2 : (AffineMap.lineMap p ((0 : ℝ), z) t : ℝ × ℂ).2 =
      ⟨(1 - t) * p.2.re + t * z.re, z.im⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [AffineMap.lineMap_apply_module, him]
    ring
  have h1 : |(1 - t) * p.1| < 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
    nlinarith [abs_nonneg p.1, ht.1, ht.2]
  suffices h : 1 < ‖(AffineMap.lineMap p ((0 : ℝ), z) t : ℝ × ℂ).2‖ ∧
      ‖(AffineMap.lineMap p ((0 : ℝ), z) t : ℝ × ℂ).2‖ < 3 from
    ⟨⟨.inl ⟨e1 ▸ h1, h.2⟩, by linarith [h.1]⟩, fun h0 => h.1.ne' h0.2⟩
  rcases le_or_gt |z.re| 1 with hu | hu
  · rw [hmid hu, AffineMap.lineMap_same_apply, hz]
    norm_num
  have key : ∀ a : ℝ, |a| ∈ Ioo (1 : ℝ) (11 / 5) → 1 < ‖(⟨a, z.im⟩ : ℂ)‖ ∧
      ‖(⟨a, z.im⟩ : ℂ)‖ < 3 := fun a ha => by
    refine ⟨ha.1.trans_le (Complex.abs_re_le_norm ⟨a, z.im⟩), ?_⟩
    have e : ‖(⟨a, z.im⟩ : ℂ)‖ ^ 2 = |a| ^ 2 + |z.im| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (⟨a, z.im⟩ : ℂ), abs_nonneg z.im, ha.1, ha.2]
  rw [e2]
  refine key _ ?_
  rcases lt_abs.1 hu with h | h
  · have h3 := convex_Ioo (1 : ℝ) (11 / 5) (hpos h)
      ⟨h, by linarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z)]⟩
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h3
    rwa [abs_of_pos (by linarith [h3.1])]
  · have h3 := hneg (by linarith)
    have hz' := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
    have h4 := convex_Ioo (-(11 / 5) : ℝ) (-1) (x := p.2.re) (y := z.re)
      ⟨by linarith [h3.1], h3.2⟩ ⟨by linarith, by linarith⟩
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at h4
    rw [abs_of_neg (by linarith [h4.2])]
    exact ⟨by linarith [h4.2], by linarith [h4.1]⟩

end FurtherTheorems.LMOFunctor

end

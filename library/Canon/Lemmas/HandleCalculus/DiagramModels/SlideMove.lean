/-
A handle slide between two diagrams of genus two.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideDiagram
import Canon.Trisection.Moves

/-!
# A handle slide in genus two

* `HandleCalculus.DiagramModels.isHandleSlide_slidDiagram`: the band sum of two parallel systems
  of circles in a pair of pants is a handle slide.
-/

open Set Surface Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The image under the chart of a circle is that of the sphere of the plane. -/
theorem range_pantsSheet_circle (a : ℂ) {r : ℝ} (hr : 0 < r) :
    range (fun u : Circle => pantsSheet (a + r * (u : ℂ))) = pantsSheet '' sphere a r := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨_, by simp [abs_of_pos hr, Circle.norm_coe], rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hn : ‖(z - a) / r‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.dist_eq,
        mem_sphere.1 hz, div_self hr.ne']
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    exact ⟨⟨(z - a) / r, mem_sphere_zero_iff_norm.2 hn⟩, congrArg pantsSheet (by field_simp; ring)⟩

/-- The curve `0` of colour `0` is slid over the curve `1`. -/
theorem isHandleSlide_slidDiagram : Trisection.IsHandleSlide slideDiagram slidDiagram := by
  have hcirc : ∀ i : Fin 2,
      range (slideCurve 0 i) = pantsSheet '' sphere ((i : ℕ) : ℂ) (1 / 4) := fun i => by
    rw [← range_pantsSheet_circle _ (by norm_num : (0 : ℝ) < 1 / 4)]
    ext x; norm_num [slideCurve]
  have hout : range (slidCurve 0 0) = pantsSheet '' sphere 0 3 := by
    rw [← range_pantsSheet_circle _ (by norm_num : (0 : ℝ) < 3)]
    ext x; simp [slidCurve]
  refine ⟨rfl, 0, (0 : Fin 2), (1 : Fin 2), pantsSheet, fun e => absurd (congrArg Fin.val e) (by decide), fun c hc => ?_,
    isLocalDiffeomorphOn_pantsSheet, injOn_pantsSheet, ?_, ?_, ?_, ?_⟩
  · refine iUnion_congr fun i => congrArg range (funext fun u => ?_)
    exact if_neg fun h => hc h.1
  · exact Eq.symm ((hcirc 0).trans (congrArg (fun a : ℂ => pantsSheet '' sphere a (1 / 4)) Nat.cast_zero))
  · exact Eq.symm ((hcirc 1).trans (congrArg (fun a : ℂ => pantsSheet '' sphere a (1 / 4)) Nat.cast_one))
  · exact fun l h h' => absurd (Fin.eq_one_of_ne_zero l h) h'
  · show ⋃ i, range (slidCurve 0 i) = (⋃ (l) (_ : l ≠ (0 : Fin 2)), range (slideCurve 0 l)) ∪ _
    erw [← hout]
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two, exists_prop]
    simp [slidCurve, or_comm]

end HandleCalculus.DiagramModels

/-
Level spheres of the 3-sphere with a collar.
-/
import Canon.Lemmas.Knot.HyperbolicNonSplit
import Canon.Lemmas.Surgery.UnknotFilling

/-!
# Level spheres of the 3-sphere

* `Published3.LevelSphere.exists_collar`: a round 2-sphere in the 3-sphere is the middle level of an
  open embedding of `S² × ℝ`.
* `Published3.LevelSphere.inner_tube`: the height of a point of the standard tube of the great
  circle.
-/

open Metric Topology

namespace Published3.LevelSphere

/-- A round 2-sphere in the 3-sphere is the middle level of an open embedding of `S² × ℝ`. -/
theorem exists_collar {e : EuclideanSpace ℝ (Fin 4)} (he : ‖e‖ = 1) {a : ℝ} (ha : |a| < 1) :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding c ∧
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ e y.1 = a} = c '' {x | x.2 = 0} := by
  obtain ⟨c, hc, hinj, -, h0, hs⟩ := Knot.exists_collar_setOf_inner_eq he ha one_pos
  have hc' := Manifold3.isOpenEmbedding_of_continuous_of_injective
    (F := EuclideanSpace ℝ (Fin 3)) rfl (fun q => ⟨chartAt _ q, mem_chart_source _ q⟩) hc hinj
  refine ⟨c, hc', Set.Subset.antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨u, hu⟩ := hs y hy
    exact ⟨(u, 0), rfl, hu⟩
  · rintro _ ⟨⟨u, t⟩, ht, rfl⟩
    obtain rfl : t = 0 := ht
    exact h0 u

/-- The height of a point of the standard tube of the great circle, in the direction `e`. -/
theorem inner_tube (e : EuclideanSpace ℝ (Fin 4)) (t : ℝ) (w : ℂ) :
    inner ℝ e (Knot.SphereTube.tube 0 0 (t, w)).1 =
      (e 0 * Real.cos t + e 1 * Real.sin t + e 2 * w.re + e 3 * w.im) / Surgery.Unknot.hyp w := by
  rw [show Knot.SphereTube.tube 0 0 (t, w) = Surgery.Unknot.tubeFun (Circle.exp t) w from
    Surgery.Unknot.tubeMap_zero_eq t w]
  simp [Surgery.Unknot.tubeFun, PiLp.inner_apply, Fin.sum_univ_four, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- The two points of the circle on the real axis. -/
theorem sin_eq_zero_iff (t : ℝ) : Real.sin t = 0 ↔ Circle.exp t = 1 ∨ Circle.exp t = -1 := by
  refine ⟨fun h => (Real.sin_eq_zero_iff_cos_eq.1 h).imp (fun hc => ?_) fun hc => ?_, ?_⟩
  · exact Circle.ext (Complex.ext (by simp [Complex.exp_ofReal_mul_I_re, hc])
      (by simp [Complex.exp_ofReal_mul_I_im, h]))
  · exact Circle.ext (Complex.ext (by simp [Complex.exp_ofReal_mul_I_re, hc])
      (by simp [Complex.exp_ofReal_mul_I_im, h]))
  · rintro (h | h) <;>
      simpa [Complex.exp_ofReal_mul_I_im] using congrArg (fun z : Circle => (z : ℂ).im) h

/-- The great sphere `x₁ = 0` with a collar. -/
theorem exists_collar_great :
    ∃ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding c ∧
        {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | y.1 1 = 0} = c '' {x | x.2 = 0} := by
  simpa [EuclideanSpace.inner_single_left] using
    exists_collar (e := EuclideanSpace.single 1 1) (by simp) (a := 0) (by simp)

/-- The great sphere `x₁ = 0` meets the standard tube of the great circle over two points. -/
theorem tube_apply_one_eq_zero_iff (t : ℝ) (w : ℂ) :
    (Knot.SphereTube.tube 0 0 (t, w)).1 1 = 0 ↔ Circle.exp t = 1 ∨ Circle.exp t = -1 := by
  have h := inner_tube (EuclideanSpace.single 1 1) t w
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  simp [h, ← sin_eq_zero_iff, (Surgery.Unknot.hyp_pos w).ne']

end Published3.LevelSphere

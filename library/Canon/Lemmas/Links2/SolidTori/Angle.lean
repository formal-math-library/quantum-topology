/-
The angle about the core of a solid torus of revolution.
-/
import Canon.Lemmas.Links2.SolidTori.Revolution
import Canon.Lemmas.Surface.Circle
import Canon.Published2.SolidTori.Core

/-!
# The angle about the core of a solid torus

The complement of the core of a solid torus of revolution in three-space has a map to the circle,
the angle in the half-planes about the axis.  On the boundary of the solid torus it is the disc
coordinate.

## Main result

* `Published2.SolidTori.exists_angle`: the angle about the core.
-/

namespace Published2.SolidTori

/-- The complement of the core of the solid torus of revolution at the height `0` has a map to the
circle, the angle about the core, that sends the boundary point with the disc coordinate `u` to
`u`. -/
theorem exists_angle : ∃ a : C(coresComplement fun _ : Unit => revolution 0, Circle),
    ∀ (y : coresComplement fun _ : Unit => revolution 0) (z u : Circle),
      (y : ℂ × ℝ) = revolution 0 (z, Circle.toClosedBall u) → a y = u := by
  have hne (y : coresComplement fun _ : Unit => revolution 0) :
      (⟨‖(y : ℂ × ℝ).1‖ - 2, (y : ℂ × ℝ).2⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 : ‖(y : ℂ × ℝ).1‖ = 2 := by linarith [congrArg Complex.re h, Complex.zero_re]
    have h2 : (y : ℂ × ℝ).2 = 0 := (congrArg Complex.im h).trans Complex.zero_im
    refine y.2 (Set.mem_iUnion.2 ⟨(), ⟨(y : ℂ × ℝ).1 / 2, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩)
    · rw [norm_div, h1]
      norm_num
    · refine Prod.ext ?_ ?_
      · simp [revolution, mul_div_cancel₀]
      · simp [revolution, h2]
  refine ⟨Circle.ofNonzero.comp ⟨fun y => ⟨_, hne y⟩, Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp (f := fun y : coresComplement fun _ : Unit =>
      revolution 0 => (‖(y : ℂ × ℝ).1‖ - 2, (y : ℂ × ℝ).2)) (by fun_prop)) _⟩, fun y z u hy => ?_⟩
  have h : (⟨_, hne y⟩ : {w : ℂ // w ≠ 0}) = Circle.toNonzero u := by
    refine Subtype.ext (Complex.ext ?_ ?_)
    · show ‖(y : ℂ × ℝ).1‖ - 2 = (u : ℂ).re
      rw [hy, norm_revolution_fst]
      exact add_sub_cancel_left _ _
    · show (y : ℂ × ℝ).2 = (u : ℂ).im
      rw [hy]
      exact add_zero _
  exact (congrArg Circle.ofNonzero h).trans (Circle.ofNonzero_toNonzero u)

end Published2.SolidTori

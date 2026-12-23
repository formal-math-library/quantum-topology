/-
A round circle on the torus of two angles.
-/
import Canon.Lemmas.Links2.WindingTriple.Torus

/-!
# A round circle on the torus

The circle of radius `1/2` around the point of the torus with both angles `π` is smoothly embedded.
It misses the band around the circle `x = 0` and the circle `y = 0`.

## Main definitions

* `Published2.TorusWinding.roundCircle`: the circle.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis.TorusCircles

noncomputable section

namespace Published2.TorusWinding

attribute [local instance] SmoothEmbedding.isManifold_real

/-- The circle of radius `1/2` around the point with both angles `π`. -/
def roundCircle (u : Circle) : AngleTorus :=
  AngleTorus.mk (Circle.exp (π + (u : ℂ).re / 2)) (Circle.exp (π + (u : ℂ).im / 2))

/-- Angles that differ by less than a full turn are equal when their points are. -/
private theorem eq_of_exp_eq_exp {x y : ℝ} (h : Circle.exp x = Circle.exp y)
    (h' : |x - y| < 2 * π) : x = y := by
  by_contra hne
  exact FloerAnalysis.GenusOneDiagrams.exp_ne_exp hne h' h

/-- The coordinates of a point of the unit circle. -/
private theorem abs_re_le_one (u : Circle) : |(u : ℂ).re| ≤ 1 ∧ |(u : ℂ).im| ≤ 1 := by
  have := Circle.norm_coe u
  exact ⟨this ▸ Complex.abs_re_le_norm _, this ▸ Complex.abs_im_le_norm _⟩

/-- The circle has no double point. -/
theorem injective_roundCircle : Function.Injective roundCircle := fun u v h => by
  have hu := abs_re_le_one u
  have hv := abs_re_le_one v
  have hπ := Real.pi_gt_three
  simp only [abs_le] at hu hv
  have h1 := eq_of_exp_eq_exp (congrArg Prod.fst h) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := eq_of_exp_eq_exp (congrArg Prod.snd h) (by rw [abs_lt]; constructor <;> linarith)
  exact Circle.ext (Complex.ext (by linarith) (by linarith))

/-- The velocity of the circle. -/
theorem velocity_roundCircle (u : Circle) : velocity roundCircle u = Complex.I * u / 2 := by
  have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have h2 : HasDerivAt (fun θ : ℝ => π * (1 + Complex.I) + u * Complex.exp (θ * Complex.I) / 2)
      (Complex.I * u / 2) 0 := by
    simpa [mul_comm] using ((h1.const_mul (u : ℂ)).div_const 2).const_add (π * (1 + Complex.I))
  refine AngleTorus.deriv_chartAt_of_eq_proj (fun θ => ?_) h2
  rw [roundCircle, AngleTorus.proj]
  congr 2 <;> simp [Circle.coe_exp]

/-- The circle as the projection of a circle of the plane. -/
theorem roundCircle_exp (θ : ℝ) : roundCircle (Circle.exp θ) =
    AngleTorus.proj (π * (1 + Complex.I) + Complex.exp (θ * Complex.I) / 2) := by
  rw [roundCircle, AngleTorus.proj]
  congr 2 <;> simp [Circle.coe_exp]

/-- The circle is smoothly embedded. -/
theorem isSmoothEmbedding_roundCircle :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ roundCircle :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) injective_roundCircle
    (AngleTorus.contMDiff_of_eq_proj roundCircle_exp
      (contDiff_const.add ((Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.mul contDiff_const)).div_const 2)))
    fun s => by
      show velocity roundCircle s ≠ 0
      rw [velocity_roundCircle]
      simp

/-- The circle misses the band. -/
theorem disjoint_band_roundCircle : Disjoint (range band) (range roundCircle) :=
  disjoint_right.2 <| by
    rintro _ ⟨u, rfl⟩ h
    have hu := abs_re_le_one u
    simp only [abs_le] at hu
    obtain ⟨t, ht, h⟩ := mem_range_band.1 h
    have := eq_of_exp_eq_exp h (by
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, Real.pi_gt_three, Real.pi_lt_four])
    linarith [ht.2, Real.pi_gt_three]

/-- The circle misses the circle `y = 0`. -/
theorem disjoint_meridianCurve_roundCircle :
    Disjoint (range (meridianCurve 1 (0 : Fin 1))) (range roundCircle) :=
  disjoint_right.2 <| by
    rintro _ ⟨u, rfl⟩ h
    have hu := abs_re_le_one u
    simp only [abs_le] at hu
    have := eq_of_exp_eq_exp ((mem_range_meridianCurve.1 h).trans Circle.exp_zero.symm) (by
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three])
    linarith [Real.pi_gt_three]

end Published2.TorusWinding

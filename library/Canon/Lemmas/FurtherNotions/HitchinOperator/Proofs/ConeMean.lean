/-
The average of the density of homogeneous coordinates is a smooth function of the complex structure.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.PolarMean
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeMass
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.PolarDensity
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.ConeIntegrable
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.HolomorphicFrame
import Canon.Lemmas.FurtherNotions.HitchinOperator.Proofs.Separation

/-!
# The average of the density

The density of homogeneous coordinates of the moduli space for `(2, 2, 0)` is not bounded.  Its
average is nevertheless a smooth function of the point of Teichmüller space: in complex coordinates
of this space the density is, class by class, the logarithm of a determinant that is holomorphic in
two points, taken at equal points.

## Main result

* `FurtherNotions.HitchinOperator.contDiffAt_integral_coneDensity`
-/

open FurtherTheory.Faithful MeasureTheory FurtherNotions.HitchinFormula QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {N : ℕ} {Q : QuantumModuli 2 2 0} {C : TeichmullerCoordinates 2 N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin 4 → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ}

/-- **The average of the density** of homogeneous coordinates over the moduli space is a smooth
function of the point of Teichmüller space. -/
theorem contDiffAt_integral_coneDensity (hF : IsHitchinFrame Q C V Z q)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ V) [MeasurableSpace (irreducibleModuli 2 2 0)]
    [BorelSpace (irreducibleModuli 2 2 0)] :
    letI := Q.charted
    letI := Q.isManifold
    ∀ vol : Manifold.LiouvilleMeasure (𝓡 (moduliDim 2 2))
      fun m => (2 * Real.pi) • Q.symplecticForm m,
        ContDiffAt ℝ ∞ (fun y => ∫ m, coneDensity Z y m ∂vol.μ) y₀ := by
  let := Q.charted
  have := Q.isManifold
  intro vol
  have hX : ∀ {y}, y ∈ V → IsFiniteMeasure vol.μ ∧ Integrable (coneDensity Z y) vol.μ := fun hy =>
    integrable_coneDensity hF hy vol
  have := (hX hy₀).1
  obtain rfl := BorelSpace.measurable_eq (α := irreducibleModuli 2 2 0)
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  obtain ⟨K, hK⟩ := exists_lintegral_exp_coneDensity_le hF hy₀ vol
  have := nonempty_irrTotal Q
  obtain ⟨r, c, A, h₀, hcV, hc, hc', hA, hA', hZ⟩ := exists_holomorphic_frame hF rfl hy₀
    fun v hv => exists_sum_coordVariation_ne_zero Q C y₀ hv
  obtain ⟨R, B, F, hR, -, hFc, hFd, hF0, hFlog, hFB⟩ :=
    exists_polarDensity hF rfl h₀ hcV hc' hA hA' hZ
  have hs := c.open_source.mem_nhds h₀
  have hdet : ∀ y ∈ c.source, ‖(A y).det‖ ≠ 0 := fun y hy =>
    norm_ne_zero_iff.2 ((Matrix.isUnit_iff_isUnit_det _).1 (hA' y hy)).ne_zero
  refine contDiffAt_integral_of_polar (k := fun y => 2 * Real.log (‖(A y).det‖ / ‖(A y₀).det‖))
    h₀ (hc.contDiffAt hs) ?_ (by simp [div_self (hdet _ h₀)]) ?_ hK hR hFc hFd hF0 hFlog hFB
  · exact contDiffAt_const.mul ((((contDiffAt_det fun i j => (hA i j).contDiffAt hs).norm ℝ
      (norm_ne_zero_iff.1 (hdet _ h₀))).div_const _).log (div_ne_zero (hdet _ h₀) (hdet _ h₀)))
  · filter_upwards [hF.isOpen.mem_nhds hy₀] with y hy using (hX hy).2

end FurtherNotions.HitchinOperator

end

/-
The deformation equation for families of complex linear forms.
-/
import Canon.QuantumRep.SUn.Representation

/-!
# Families of complex linear forms

For a path of complex structures and linear forms that are complex linear for them, the derivative
satisfies the equation of Hitchin's connection.

## Main result

* `FurtherTheory.Faithful.satisfiesDeformationEquation_of_family`
-/

open Filter QuantumRep.SUn
open scoped Topology

namespace FurtherTheory.Faithful

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

/-- **The derivative of a path of complex linear forms** satisfies the equation obtained by
differentiating the condition that they are complex linear. -/
theorem satisfiesDeformationEquation_of_family {π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hπ : Function.Surjective π) {D : ℝ → E →ₗ[ℝ] ℂ} {D' : E → ℂ}
    {J : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {J' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {t : ℝ} (hJ0 : J t 0 = 0)
    (hD : ∀ v, HasDerivAt (fun τ => D τ v) (D' v) t)
    (hJ : ∀ X, HasDerivAt (fun τ => J τ X) (J' X) t)
    (h : ∀ᶠ τ in 𝓝 t, IsComplexLinearOver π (J τ) (D τ)) :
    SatisfiesDeformationEquation π (J t) J' (D t) D' := by
  intro w w' w'' hw' hw''
  obtain ⟨L, hL⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have hL' : ∀ X, π (L X) = X := fun X => LinearMap.congr_fun hL X
  let b : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i 1
  have hexp : ∀ τ Y, D τ (L Y) = ∑ i, (Y i : ℂ) * D τ (L (b i)) := by
    intro τ Y
    have hY : Y = ∑ i, Y i • b i := by
      ext j
      simp [b, Pi.single_apply]
    have h1 := congrArg (fun Y => D τ (L Y)) hY
    simp only [map_sum, map_smul, Complex.real_smul] at h1
    exact h1
  have hδ : HasDerivAt (fun τ => J τ (π w) - J t (π w)) (J' (π w)) t := (hJ (π w)).sub_const _
  have h1 : HasDerivAt (fun τ => D τ (L (J τ (π w) - J t (π w)))) (D t (L (J' (π w)))) t := by
    rw [hexp t, funext fun τ => hexp τ (J τ (π w) - J t (π w))]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h2 := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      hδ).ofReal_comp).mul (hD (L (b i)))
    refine h2.congr_deriv ?_
    simp
  have h3 : D' w' + D t (L (J' (π w))) = Complex.I * D' w := by
    refine ((hD w').add h1).unique (((hD w).const_mul Complex.I).congr_of_eventuallyEq ?_)
    filter_upwards [h] with τ hτ
    have h4 := hτ w (w' + L (J τ (π w) - J t (π w))) (by rw [map_add, hL', hw', add_sub_cancel])
    rwa [map_add] at h4
  have h5 : D t w'' = D t (L (J' (π w))) := by
    have h6 := h.self_of_nhds 0 (w'' - L (J' (π w))) (by
      rw [map_sub, hw'', hL', sub_self, map_zero, hJ0])
    rwa [map_zero, mul_zero, map_sub, sub_eq_zero] at h6
  rw [h5]
  linear_combination h3

end FurtherTheory.Faithful

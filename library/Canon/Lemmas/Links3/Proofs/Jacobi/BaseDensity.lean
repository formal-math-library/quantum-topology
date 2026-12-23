import Canon.Lemmas.Jacobi.Ring.BaseSeries

/-!
# The integrand of a Jacobi diagram on a closed curve

`Jacobi.ThinRing.baseDensity` is the official density `Jacobi.Diagram.knotConfigurationDensity` on
the configurations of a diagram on the curve, continued by zero to all families of points. So its
integral over all families of points is the official configuration space integral.

## Main result

* `Published3.Links.BaseDensity.baseDensity_agreement`: the two densities agree.
-/

open MeasureTheory

namespace Published3.Links.BaseDensity

/-- **The integrands of a Jacobi diagram on a closed curve agree.** The density of the proofs is the
official one at the configurations on the curve and zero elsewhere, and its integral is the official
configuration space integral. -/
theorem baseDensity_agreement {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ) {t s : ℕ}
    (D : Jacobi.Diagram (Fin t) (Fin s)) :
    Set.EqOn (Jacobi.ThinRing.baseDensity γ t s D) (D.knotConfigurationDensity D.edgeTails γ)
        (D.knotConfigurationDomain γ) ∧
      (∀ c ∉ D.knotConfigurationDomain γ, Jacobi.ThinRing.baseDensity γ t s D c = 0) ∧
      ∫ c, Jacobi.ThinRing.baseDensity γ t s D c = D.knotConfigurationIntegral γ :=
  ⟨fun _ hc => Set.indicator_of_mem hc _, fun _ hc => Set.indicator_of_notMem hc _,
    integral_indicator (Jacobi.Universality.measurableSet_domain D hγ)⟩

end Published3.Links.BaseDensity

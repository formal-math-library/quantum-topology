import Canon.Geometry.SkeinCount.KnotLagrangian
import Canon.Lemmas.Geometry.Conifold.KnotTorus

/-!
# Every knot has a Lagrangian in the resolved conifold

## Main result

* `ConifoldTransition.exists_isKnotLagrangian`: every knot of the three-sphere has a Lagrangian off
  the zero section, for every Kähler form with the form of the cone at infinity.
-/

open scoped Manifold

namespace ConifoldTransition

/-- **Every knot `K` of the three-sphere has a Lagrangian `L_K` in the resolved conifold**, off the
zero section, whatever Kähler form `η` with the form of the cone at infinity one takes; so the zero
section may have any positive area. -/
theorem exists_isKnotLagrangian {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ i, IsKnotLagrangian η (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) i := by
  obtain ⟨i, iM, T, F, h1, h2, h3, h4, h5, h⟩ := exists_knotTorus hη hinf K
  exact ⟨i, h1, h2, h3, h4, h5, iM, T, F, h⟩

end ConifoldTransition

import Canon.KashiwaraVergne.Ass
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Level

/-!
# The power series of a tower of group extensions

The proof about cyclic surgery builds a tower of groups from the power series in non-commuting
variables with rational coefficients, `Manifold3.CyclicSurgery.Tower.Series`.  They are the official
formal series `KV.Ass` over the rational numbers.
-/

namespace Published3.Links.TowerSeries

open Manifold3.CyclicSurgery

/-- **The series agree.**  The isomorphism of rational algebras from the power series of the tower
to the official ones that keeps every series. -/
noncomputable def seriesEquiv (Λ : Type*) : Tower.Series Λ ≃ₐ[ℚ] KV.Ass ℚ Λ :=
  AlgEquiv.refl

/-- The isomorphism keeps the power series over the free algebra that underlies a series. -/
theorem coe_seriesEquiv {Λ : Type*} (x : Tower.Series Λ) :
    (seriesEquiv Λ x : PowerSeries (FreeAlgebra ℚ Λ)) = x :=
  rfl

end Published3.Links.TowerSeries

/-
The vacua of a point of Teichmüller space as the vacua of a compact Riemann surface.
-/
import Canon.Lemmas.FurtherNotions.VacuumPoint
import Canon.Lemmas.FurtherNotions.VacuumVerlinde

/-!
# The vacua of a point of Teichmüller space

The half-plane covers a compact Riemann surface of the genus of the marking. The vacua of the
marking are those of this surface with any one point and any coordinate at it.

## Main results

* `FurtherNotions.exists_surface_vacua_equiv`: the vacua of a point of Teichmüller space.
-/

noncomputable section

open CFT FlatConnection LaszloLoops QuantumRep.SUn
open scoped MatrixGroups

namespace FurtherNotions

/-- **The vacua of a point of Teichmüller space** are those of the compact Riemann surface that the
half-plane covers, for any point of it and any coordinate. -/
theorem exists_surface_vacua_equiv {g : ℕ} (hg : 2 ≤ g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) {N : ℕ} (hN : 2 ≤ N)
    (K : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (P : ℂ → X),
      IsUniformisation h P ∧ Surface.IsOfType X g 0 0 ∧ ∀ Q : InsertionData X Unit,
        Nonempty (vacua hN K h ≃ₗ[ℂ] slVacua hN Q fun _ => vacuumWeight hN K) := by
  obtain ⟨hfree, C, hC, hcov⟩ := LaszloRoute.isTeichmullerPoint_action hg hh
  have := hh.2.2.1
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation hfree hC hcov
  exact ⟨X, _, _, ‹_›, ‹_›, ‹_›, P, hP, isOfType_of_isUniformisation hg hh hP,
    nonempty_vacua_equiv hP hh.1 hN K⟩

end FurtherNotions

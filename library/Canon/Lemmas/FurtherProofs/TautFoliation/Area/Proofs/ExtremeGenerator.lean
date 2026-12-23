/-
The generator of a system of orbits with the least integral.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitSystem

/-!
# The system of orbits with the least integral

Let the integral of a one-form be less over one system of orbits between the saddles of a flow than
over every other.  Then the generator which consists of these orbits has the least action.

## Main results

* `FurtherProofs.TautFoliation.FlowReading.tupleSum_lt_of_isOrbitSystem`
-/

noncomputable section

open Set Filter Topology Function
open Canon (LinearZeroFlow)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Canon.ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- The integral along an orbit does not depend on the point. -/
theorem orbitIntegral_flow (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (x : M.carrier) (s : ℝ) : orbitIntegral H l (H.flow s x) = orbitIntegral H l x := by
  rw [orbitIntegral, orbitIntegral, ← MeasureTheory.integral_add_right_eq_self
    (μ := MeasureTheory.volume) (fun t => l (H.flow t x) ![H.field (H.flow t x)]) s]
  exact congrArg _ (funext fun t => by rw [H.isFlow.map_add])

namespace FlowReading

variable {D : PointedDiagram} (R : FlowReading H D)

/-- **The system of orbits with the least integral** is the generator of least action. -/
theorem tupleSum_lt_of_isOrbitSystem {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {A B : D.Surface → ℝ} (hAB : ∀ p ∈ H.zeros 1, ∀ q ∈ H.zeros 2, ∀ z ∈ comingFrom R.collar p,
      z ∈ goingTo R.collar q → A z - B z = orbitIntegral H l (R.collar (z, 0)))
    {σ u : M.carrier → M.carrier} (hu : IsOrbitSystem H σ u)
    (h : ∀ τ y, IsOrbitSystem H τ y → (∀ q ∈ H.zeros 1, ∃ t, H.flow t (y q) = u q) ∨
      ∑ q ∈ H.zeros 1, orbitIntegral H l (u q) < ∑ q ∈ H.zeros 1, orbitIntegral H l (y q))
    {x : D.Generator} (hx : ∀ q ∈ H.zeros 1, R.foot (u q) ∈ SymmetricProductSpace.points x.1)
    {y : D.Generator} (hy : y ≠ x) :
    tupleSum A x.1 - tupleSum B x.1 < tupleSum A y.1 - tupleSum B y.1 := by
  have hr : ∀ {σ u : M.carrier → M.carrier}, IsOrbitSystem H σ u → ∀ q ∈ H.zeros 1,
      u q ∈ range R.collar := fun hu q hq => R.isFlowCollar.mem_range_of_tendsto hq le_rfl
    (hu.bijOn.mapsTo hq) le_rfl (hu.tendsto_atBot q hq) (hu.tendsto_atTop q hq)
  -- the action of a system of orbits
  have key : ∀ {σ u : M.carrier → M.carrier} {x : D.Generator}, IsOrbitSystem H σ u →
      SymmetricProductSpace.points x.1 = (H.zeros 1).val.map (fun q => R.foot (u q)) →
      tupleSum A x.1 - tupleSum B x.1 = ∑ q ∈ H.zeros 1, orbitIntegral H l (u q) :=
    fun {σ u x} hu hx => by
      rw [R.tupleSum_eq hx, R.tupleSum_eq hx, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨s, hs⟩ := R.exists_collar_foot (hr hu q hq)
      have h1 := hu.tendsto_atBot q hq
      have h2 := hu.tendsto_atTop q hq
      rw [← hs] at h1 h2
      rw [hAB q hq _ (hu.bijOn.mapsTo hq) _ (R.isFlowCollar.tendsto_atBot_iff.1 h1)
        (R.isFlowCollar.tendsto_atTop_iff.1 h2), ← orbitIntegral_flow l _ s,
        R.isFlowCollar.flow_eq, hs]
  obtain ⟨τ, v, hv, hv0, hvy⟩ := R.exists_isOrbitSystem y
  rw [key hu (R.points_eq hu hx), key hv hvy]
  refine (h τ v hv).resolve_left fun hsame => hy (Subtype.ext (Sym.coe_injective ?_))
  change SymmetricProductSpace.points y.1 = SymmetricProductSpace.points x.1
  rw [hvy, R.points_eq hu hx]
  exact Multiset.map_congr rfl fun q hq =>
    (R.foot_eq_iff (hr hv q hq) (hr hu q hq)).2 (hsame q hq)

end FlowReading

end FurtherProofs.TautFoliation

end

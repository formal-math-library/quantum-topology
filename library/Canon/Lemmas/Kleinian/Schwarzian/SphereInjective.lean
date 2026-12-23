/-
A local homeomorphism of the Riemann sphere to itself is injective.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Basic

/-!
# Local homeomorphisms of the Riemann sphere

The sphere is compact, so a local homeomorphism of it to itself is a covering map, and it is
simply connected, so the covering has a section, which is an inverse.

## Main results

* `Kleinian.Schwarzian.bijective_of_isLocalHomeomorph`
-/

open Function Metric

namespace Kleinian.Schwarzian

/-- A local homeomorphism from the Riemann sphere to itself is bijective. -/
theorem bijective_of_isLocalHomeomorph {G : OnePoint ℂ → OnePoint ℂ} (hG : IsLocalHomeomorph G) :
    Bijective G := by
  let e : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : LocallyPathConnectedSpace (OnePoint ℂ) :=
    e.symm.isQuotientMap.locallyPathConnectedSpace
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (OnePoint ℂ) := e.toHomotopyEquiv.simplyConnectedSpace
  have hcov := isLocalHomeomorph_iff_isCoveringMap.1 hG
  obtain ⟨s, ⟨hs0, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨id, continuous_id⟩ (G OnePoint.infty) OnePoint.infty rfl
  have hsG : ∀ y, G (s y) = y := fun y => congrFun hs y
  have hid : (fun x => s (G x)) = id :=
    hcov.eq_of_comp_eq (s.continuous.comp hcov.continuous) continuous_id
      (funext fun x => hsG (G x)) OnePoint.infty hs0
  exact ⟨(fun a b h => by exact ((congrFun hid a).symm.trans (congrArg s h)).trans (congrFun hid b) :
    Injective G), fun y => ⟨s y, hsG y⟩⟩

end Kleinian.Schwarzian

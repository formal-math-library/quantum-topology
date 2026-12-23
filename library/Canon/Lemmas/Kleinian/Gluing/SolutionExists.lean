/-
Gluing from the unique fixed point of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.NormalisedSetup
import Canon.Lemmas.Kleinian.Gluing.OrientedSolution
import Canon.Lemmas.Kleinian.Gluing.SetupFixedPoint

/-!
# Gluing, given the fixed point

Valid atoroidal gluing data, reversing elements allowed, become a setting of the gluing map with
gluing maps that come from the original discs.  Whenever the gluing map of every such setting has
exactly one fixed point, the data have a solution, with homeomorphisms isotopic to the identity
through homeomorphisms that conjugate the orientation-preserving elements into Möbius
transformations.  The gluing maps of the setting may be assumed to intertwine the stabilisers as
the pairing maps do.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_solution_of_unique_fixedPoint`: the solution.
-/

noncomputable section

open Function Hyperbolic Set Topology
open Kleinian.Deformation Kleinian.Teichmueller
open scoped MatrixGroups OnePoint

namespace Kleinian.Gluing.GluingData

variable {I J : Type*} {𝒢 : GluingData I J} [Finite 𝒢.OrientedDiscs]

/-- **Gluing from the fixed point.**  If in every valid setting of the oriented data, with discrete
groups and quasidiscs, the gluing map has exactly one fixed point, the gluing problem has a
solution whose homeomorphisms are isotopic to the identity. -/
theorem IsValid.exists_solution_of_unique_fixedPoint (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal)
    (h : ∀ (S : Setup 𝒢.OrientedPieces 𝒢.OrientedDiscs) (hS : S.IsValid)
      (n : 𝒢.OrientedPieces → SL(2, ℂ)) (Φ : 𝒢.OrientedDiscs → OnePoint ℂ ≃ₜ OnePoint ℂ),
      (∀ x, DiscreteTopology (S.frame x).group) →
      (∀ y, Nonempty (QuasidiscChart (S.disc y))) → S.IsNormalisation (𝒢.oriented hv) n Φ →
      (∀ y h h', h ∈ (𝒢.oriented hv).stab y → h' ∈ (𝒢.oriented hv).stab ((𝒢.oriented hv).τ y) →
        (𝒢.oriented hv).Carries y h h' → ∀ x, Φ y (sphereMap h x) = sphereMap h' (Φ y x)) →
        ∃! w, IsFixedPt (Setup.gluingMap hS) w) :
    ∃ sol : 𝒢.Solution, ∀ i, ∃ Ψ : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ,
      (∀ u, Continuous fun t => Ψ t u) ∧ Ψ 0 = Homeomorph.refl _ ∧ Ψ 1 = sol.ψ i ∧
      ∀ t, ∀ g ∈ 𝒢.G i, g ∈ orientationPreserving →
        ∃ B : SL(2, ℂ), ∀ u, Ψ t (sphereMap g u) = moebiusAtInfinity B (Ψ t u) := by
  obtain ⟨Φ, Θ, hΦ, S, n, hS, hdisc, hQ, hN⟩ := hv.exists_orientedSetting hat
  obtain ⟨x, z, hxz, hg, huniq⟩ :=
    Setup.exists_isGlued_unique hS (h S hS n _ hdisc hQ hN
      (hv.orientedGlue_sphereMap fun j => (hΦ j).2.2.2.2.2))
  exact hv.exists_solution_of_fixed hat Φ Θ (fun j => (hΦ j).2.2.2.2.2)
    (fun j => (hΦ j).2.2.2.1) (fun j => (hΦ j).2.2.2.2.1) hS hN hxz hg huniq

end Kleinian.Gluing.GluingData

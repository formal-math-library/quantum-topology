/-
The framings of the covers of elliptic orbits have evenly many equations.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.FloerApplications.Taubes.CarriedToComplex
import Canon.Lemmas.FloerApplications.Taubes.ScalarFraming

/-!
# Framings of covers of elliptic orbits

In orientation data for embedded contact homology the framing of a cover of an orbit that is not
hyperbolic is carried to a complex framing.  So it has evenly many equations.

## Main result

* `FarFloer.Taubes.OrientationData.even_n`
-/

universe u

open Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **The framings of covers of elliptic orbits** have evenly many equations. -/
theorem OrientationData.even_n (hn : IsNondegenerateReeb α) (d : OrientationData α J) {C : Set M}
    (hC : C ∈ reebOrbits α) (hh : ¬IsHyperbolicOrbit α C) {k : ℕ} (hk : 0 < k) :
    Even (d.framing C k).n := by
  obtain ⟨γ, -, -, hx⟩ := d.isReebOrbit C hC
  obtain ⟨φ, hφ, -⟩ := hn
  obtain ⟨P, -, _, ⟨a, b, _, _, _, rfl, -, -⟩, h⟩ := d.isCanonical C hC hh k hk φ hφ _ hx
  obtain ⟨-, ⟨m, hm⟩, -⟩ := d.isFraming C hC k ⟨hk, fun h => absurd h hh⟩ φ hφ _ hx
  have h1 : (d.framing C k).n + a * 2 = b * 2 + (d.framing C k).m :=
    (isFraming_ends_of_transportSign (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      one_ne_zero h).2
  rw [Nat.even_iff]
  omega

end FarFloer.Taubes

/-
The turning of a simple closed curve of the plane, told by the side of its exterior.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# The turning of a simple curve, with its sign

A regular simple closed curve of the plane has a tangent which turns once, forwards if the
exterior lies to the right of the curve.  At a lowest point the secants give one turn with the
sign of the velocity there, and just inside of such a point the curve goes around once, whereas
it goes around no point that is joined to infinity in the complement.
-/

open Set Metric Filter Function PoleDegree ComplexConjugate unitInterval
open scoped Real Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

namespace SpinClass

open _root_.FloerAnalysis.SpinClass

/-- Moving the start of a loop does not change its turns. -/
theorem winds_shift {g : ℝ → ℂ} (hg : Continuous g) (h0 : ∀ θ, g θ ≠ 0)
    (hp : Periodic g (2 * π)) (c : ℝ) {n : ℤ} (h : Winds (fun θ => g (θ + c)) n) : Winds g n := by
  have hc : Continuous fun θ => g (θ + c) := hg.comp (by fun_prop)
  obtain ⟨m, hm⟩ := exists_winds hg h0 hp
  have h' := winds_of_homotopy (G := fun τ θ => g (θ + τ * c))
    (hg.comp (by fun_prop)).continuousOn (fun τ _ θ => h0 _)
    (fun τ _ θ => by
      show g (θ + 2 * π + τ * c) = _
      rw [show θ + 2 * π + τ * c = θ + τ * c + 2 * π by ring, hp]) (n := m) (by simpa using hm)
  have e : m = n := Winds.unique (by simpa using h') h
  exact e ▸ hm

end SpinClass

end FurtherProofs.RationalSurgery.FloerAnalysis

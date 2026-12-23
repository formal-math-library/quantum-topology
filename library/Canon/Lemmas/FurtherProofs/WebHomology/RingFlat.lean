/-
Flat connections over the product of the circle and the two-sphere with three cone points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingConnection
import Canon.Lemmas.FurtherProofs.WebHomology.GluedBundle
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFlat
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFourfold

/-!
# Flat connections on a ring

The product of the circle and the two-sphere with three cone points has two classes of flat
connections on a twisted bundle.  They are non-degenerate and irreducible, and the automorphism dual
to the sphere exchanges them.

## Main result

* `FurtherProofs.WebHomology.Turnover.exists_isCritical_ring`
-/

open scoped Manifold ContDiff Quaternion Real
open Set

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace Orbifold.Join

variable {TS : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle TS}
  (hG : ∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
    G.cylinder.IsTwistedAt z)
  {ξ : Turnover → ℍ[ℝ]} (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
include hG hξ h1

/-- **The flat connections on a ring** are non-degenerate and irreducible over half of the ring.
There are two classes, and the automorphism dual to the sphere exchanges them. -/
theorem exists_isCritical_ring [OrbifoldSpace (𝓡 3) (Turnover × Circle)]
    [MeasurableSpace (Turnover × Circle)] [BorelSpace (Turnover × Circle)]
    {T : MetricFrame (𝓡 3) (Turnover × Circle) 3} {F : QuaternionBundle T}
    (hF : ∀ p, G.cylinder.AgreesAt F.toMetricBundle
      (fun p => (p.2, Circle.exp (-(2 * π * p.1)))) p) :
    (0 : SliceTerm F).IsRegular ∧
      (∀ a, (0 : SliceTerm F).IsCritical a →
        F.IsIrreducibleOver {p | 0 < (p.2 : ℂ).im} a) ∧
      ∃ a, (0 : SliceTerm F).IsCritical a ∧ ∀ {U b} (h : F.IsTurn F U b),
        (∀ x q, U x q = ringRotor ξ x * q * (ringRotor ξ x)⁻¹) →
          ¬F.IsGaugeEquivalent (h.carry a) a ∧ ∀ a', (0 : SliceTerm F).IsCritical a' →
            F.IsGaugeEquivalent a' a ∨ F.IsGaugeEquivalent a' (h.carry a) := by
  have : Nonempty Turnover := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hR := isRigidRing hF (s := (Finset.univ : Finset (ℤˣ × ℤˣ))) (e := (1 : ℤˣ × ℤˣ))
    fun {T₁ F₁} h => isFourfold fun p hp => h.isTwistedAt_apply (mem_univ p) (hG p hp)
  obtain ⟨a₀, ha₀⟩ := exists_isFlat hG
  obtain ⟨a, ha⟩ := Join.exists_isFlat hF ha₀
  exact ⟨isRegular_zero_ring hR, fun _ => isIrreducibleOver_ring hR, a,
    SliceTerm.isCritical_zero_iff.2 ha, fun h hU =>
      (isGaugeEquivalent_ring hR hF hξ h1 ha h hU).imp_right fun h a' ha' =>
        h a' (SliceTerm.isCritical_zero_iff.1 ha')⟩

end FurtherProofs.WebHomology.Turnover

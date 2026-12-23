/-
A trivial cylinder over the elliptic axis glues with the sign one.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerApplications.Taubes.TwistOrientation
import Canon.Lemmas.FloerApplications.Taubes.TwistSections

/-!
# The elliptic spectator

For the twist form of speed one every deformed normal operator of the cylinder over the axis is
bijective and complex linear.  The framings of its ends are empty, so for every labelling and
every list of ends it glues with the sign one and with no other.

## Main results

* `FarFloer.Taubes.TwistCylinder.carriesWithSign_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 EmbeddedContact SingularInstanton

noncomputable section

namespace FarFloer.Taubes.TwistCylinder

open SaddleCylinder (cyl)

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- Every list of ends adds nothing to an empty border. -/
theorem withEnds_level {ι : Type*} {u : ι → Parametrisation SolidTube} (lab : EndLabels u)
    (L : List (Σ k, (u k).Domain)) {e : Border (SectionAlong u) (FormAlong u)}
    (he : e.m = 0 ∧ e.n = 0) (S : ℝ) :
    (lab.withEnds TwistModel.orientationData e L S).m = 0 ∧
      (lab.withEnds TwistModel.orientationData e L S).n = 0 := by
  induction L generalizing e with
  | nil => exact he
  | cons x L ih =>
    refine ih ?_
    obtain ⟨m, n, ψ, Q, M⟩ := e
    exact ⟨he.1, he.2⟩

/-- Example: the trivial cylinder over the elliptic axis glues with the sign one and with no other
non-zero sign. -/
theorem carriesWithSign_iff (lab : EndLabels cyl) (neg pos : List (Σ k, (cyl k).Domain)) {σ : ℤ}
    (hσ : σ ≠ 0) :
    lab.CarriesWithSign TwistModel.orientationData neg pos emptyAlong emptyAlong σ ↔ σ = 1 := by
  have hb : ∀ (L : List (Σ k, (cyl k).Domain)) (S : ℝ),
      lab.withEnds TwistModel.orientationData emptyAlong L S = emptyAlong := fun L S =>
    eq_of_level_zero (withEnds_level lab L ⟨rfl, rfl⟩ S) ⟨rfl, rfl⟩
  refine ⟨fun ⟨T₀, h⟩ => ?_, fun e => e ▸ ⟨0, fun T _ => ?_⟩⟩
  · have h1 := h T₀ le_rfl
    have h2 := transportSign_emptyAlong (lab.switchFunction T₀)
    rw [hb, hb] at h1
    obtain ⟨⟨E, hE, -⟩, E', hE'⟩ := isLinearOn_normalOperator (fun _ _ => (0 : ℝ)) 1
    rw [← hE, ← hE'] at h1 h2
    refine h1.unique (fun t _ => ?_) h2 hσ one_ne_zero
    obtain ⟨⟨E₁, hE₁, h₁⟩, -⟩ := isLinearOn_normalOperator (lab.switchFunction T₀ t) 1
    exact SetLike.coe_injective (hE₁.trans hE.symm) ▸ h₁
  · rw [hb, hb]
    exact transportSign_emptyAlong _

end FarFloer.Taubes.TwistCylinder

end

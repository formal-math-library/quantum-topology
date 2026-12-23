/-
The identity of the frames is an isomorphism in every enlarged gauge group.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# The identity is a twisted isomorphism

## Main results

* `GaugeAnalysis.TwistedOrientation.isTwistedIso_one`: the identity of the frames is an isomorphism in
  every enlarged gauge group.
-/

open scoped Manifold
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}

/-- The identity of the frames is an isomorphism in every enlarged gauge group. -/
theorem isTwistedIso_one {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    (c : MarkedConnection A univ X.curve) : IsTwistedIso φ c c fun _ _ => 1 :=
  ⟨isBundleIso_refl c.bundle, carries_refl c.form, 0, φ.zero_mem,
    fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ => isCompatible_refl c.spin⟩⟩

end GaugeAnalysis.TwistedOrientation

end

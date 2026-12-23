/-
Automorphisms of marked bundles at the ends of cobordisms of webs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnGroup
import Canon.Lemmas.FurtherProofs.Webs.CobordismEnds

/-!
# Automorphisms at the ends of cobordisms

Instantons on a cobordism of webs are counted up to isomorphism of marked bundles.  On the ends
these isomorphisms are automorphisms of the marked bundles there.

## Main definitions

* `InstantonWeb.CylinderCobordism.endAutomorphisms`: the automorphisms of the marked bundles.
* `InstantonWeb.CylinderCobordism.endGroup`: the same over the orbifolds.
* `InstantonWeb.CylinderCobordism.endOrbits`: the orbits of critical connections at the ends.
-/

open scoped Manifold ContDiff Quaternion
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (hb : ∀ i, Convex ℝ (b.atlas.domain i))
  (α : MarkedConnection a.atlas U w) (β : MarkedConnection b.atlas U' w')

/-- The automorphisms of the marked bundles at the two ends. -/
def endAutomorphisms : ∀ e, Set (FrameZeroForm (X.slices ha hb α β e).atlas)
  | .inl _ => {τ | α.bundle.IsBundleIso α.bundle τ ∧ α.spin.IsCompatible α.spin (U \ (S ∪ w)) τ}
  | .inr _ => {τ | β.bundle.IsBundleIso β.bundle τ ∧
      β.spin.IsCompatible β.spin (U' \ (S' ∪ w')) τ}

/-- The automorphisms of the marked bundles at the two ends over the orbifolds. -/
def endGroup (e : Fin 1 ⊕ Fin 1) :
    Subgroup ((X.slices ha hb α β e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  turnGroup (X.endAutomorphisms ha hb α β e)

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

variable {α β} {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}

/-- The orbits of classes of critical connections at the two ends. -/
def endOrbits (x : T.CriticalClass) (y : T'.CriticalClass) : ∀ e,
    ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).Orbit (X.endGroup ha hb α β e)
  | .inl _ => SliceDatum.orbit (N := (X.slices ha hb α β (.inl 0)).datum T) _ x
  | .inr _ => SliceDatum.orbit (N := (X.slices ha hb α β (.inr 0)).datum T') _ y

end InstantonWeb.CylinderCobordism

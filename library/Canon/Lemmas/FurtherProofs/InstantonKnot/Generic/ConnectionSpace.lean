/-
The uniform distance of the connections of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormNorm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The uniform distance of connections

The connections of a bundle form a separable space, with the uniform distance over finitely many
patches.

## Main definition

* `FurtherProofs.InstantonKnot.ConnectionSpace P s`: the connections of the bundle `P`, with the
  uniform distance over the patches in `s`.

## Main result

* `FurtherProofs.InstantonKnot.ConnectionSpace.dist_le_iff`: the distance in terms of bounds.
-/

open Filter Set InstantonWeb GaugeAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}

/-- The connections of the bundle, with the uniform distance over the patches. -/
def ConnectionSpace (P : BifoldBundle A) (_ : Finset (Patch A)) : Type _ :=
  {B : FrameOneForm A // P.IsConnection B}

namespace ConnectionSpace

variable {P : BifoldBundle A} {s : Finset (Patch A)}

/-- The components of a connection over the patches. -/
def read (B : ConnectionSpace P s) (a : s) : C(closure (cube 3 (1 / 2)), Fin 3 → End3) where
  toFun x := B.1 a.1.index (a.1.toFun x)
  continuous_toFun := continuousOn_iff_continuous_domRestrict.1 <|
    (continuousOn_pi.2 fun μ => (B.2.1 a.1.index μ).continuousOn).comp
      (a.1.contDiffOn_toFun.continuousOn.mono (closure_halfCube_subset a.1))
        fun _ hx => (a.1.mapsTo (closure_halfCube_subset a.1 hx)).1

instance : CompactSpace (closure (cube 3 (1 / 2))) :=
  isCompact_iff_compactSpace.1 (Patch.isCompact_closure_cube (1 / 2))

instance : PseudoMetricSpace (ConnectionSpace P s) := .induced read inferInstance

instance : SecondCountableTopology (ConnectionSpace P s) :=
  TopologicalSpace.secondCountableTopology_induced _ _ read

/-- **The distance in terms of bounds.** -/
theorem dist_le_iff {B B' : ConnectionSpace P s} {N : ℝ} (hN : 0 ≤ N) :
    dist B B' ≤ N ↔ IsFrameBound s (B.1 - B'.1) N := by
  refine (dist_pi_le_iff hN (f := read B) (g := read B')).trans ?_
  simp only [ContinuousMap.dist_le hN, dist_eq_norm, pi_norm_le_iff_of_nonneg hN]
  exact ⟨fun h a ha x hx => h ⟨a, ha⟩ ⟨x, hx⟩, fun h a x => h a.1 a.2 x.1 x.2⟩

end ConnectionSpace

end FurtherProofs.InstantonKnot

/-
Spin-c structures pulled back along local diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Union

/-!
# Spin-c structures pulled back

A spin-c structure is pulled back along a local diffeomorphism, with the metric.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.pull`: the structure.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_pull`: it is isomorphic to the given one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T : MetricFrame I M 4} {j : N → M}

/-- **A spin-c structure pulled back** along a local diffeomorphism. -/
def SpincBundle.pull (S : SpincBundle T) (hj : IsLocalDiffeomorph I' I ∞ j) :
    SpincBundle (T.pull hj) where
  plus := S.plus.pull hj
  minus := S.minus.pull hj
  isParallel_plus := ⟨fun hk p => S.isParallel_plus.turn hk p,
    fun hk i p => S.isParallel_plus.form hk i p⟩
  isParallelPairing_clifford := MetricBundle.isParallelPairing_of_forall
    (fun k x hk v p => S.isParallelPairing_clifford.turn hk v p) fun u v x hu hv i => by
      obtain ⟨e, hx, he⟩ := hj x
      have he : EqOn e.toOpenPartialHomeomorph j e.source := fun y hy => (he hy).symm
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.toOpenPartialHomeomorph.symm.source,
          e.toOpenPartialHomeomorph.symm y = x :=
        ⟨_, e.toOpenPartialHomeomorph.map_source hx, e.toOpenPartialHomeomorph.left_inv hx⟩
      exact deriv_clifford_comp (S.plus.isIdentification_pull hj he).symm
        (S.minus.isIdentification_pull hj he).symm hy hu hv i

/-- Where the local diffeomorphism is injective, it is an isomorphism. -/
theorem SpincBundle.isIso_pull (S : SpincBundle T) (hj : IsLocalDiffeomorph I' I ∞ j)
    {e : OpenPartialHomeomorph N M} (he : EqOn e j e.source) : (S.pull hj).IsIso S e 1 :=
  .of_isIdentification (S' := S.pull hj) (S.plus.isIdentification_pull hj he)

end FurtherProofs.MonopoleKnot

/-
Local diffeomorphisms over a space which identify bundles at the regular points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Lifts which identify bundles at the regular points

The moves of an orbifold and the lifts of identifications identify the bundles on the manifolds over
the orbifolds at the regular points.  The maps of the fibres extend smoothly to the other points.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isIdentificationOn_move`: the moves.
* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.exists_isIdentificationOn`: the lifts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **The moves** identify the bundle on the manifold with itself at the regular points. -/
theorem MetricBundle.isIdentificationOn_move (F : MetricBundle T V) (m : Move I X) :
    F.cover.IsIdentificationOn F.cover (move m) isOpen_regular := by
  refine .of_forall dense_regular (contMDiffOn_move m) (contMDiffOn_move_symm m)
    (F.isIdentification_move m) fun {k l x} hx hk hl => ?_
  refine ⟨F.cover.change k (T.carry m l) ∘ move m, (F.cover.contMDiffAt_change hk
    (T.mem_source_carry hx hl)).comp x ((contMDiffOn_move m).contMDiffAt
      ((move m).open_source.mem_nhds hx)), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((move m).open_source.inter (T.cover.isOpen_source l)).mem_nhds ⟨hx, hl⟩)] with z hz hz'
  rw [InstantonKnot.MetricBundle.transition, Function.comp_apply,
    InstantonKnot.MetricBundle.change, F.turn_carry ⟨hz'.1, .inl hz⟩ hz'.2]

omit [I.Boundaryless] in
/-- **Lifts of identifications** identify the bundles on the manifolds at the regular points. -/
theorem MetricBundle.IsIdentification.exists_isIdentificationOn {F : MetricBundle T V}
    {F' : MetricBundle T' V} {j : OpenPartialHomeomorph X' X} (h : F'.IsIdentification F j) {x : X'}
    (hx : x ∈ j.source) : ∃ e, OrbifoldSpace.IsLift j x e ∧
      F'.cover.IsIdentificationOn F.cover e isOpen_regular := by
  obtain ⟨e, he⟩ := h x hx
  obtain ⟨s, hs, W, hxs, h1⟩ := he.exists_isCoveredLift
  refine ⟨_, h1.toIsLift, h1.contMDiffOn, h1.contMDiffOn_symm, (he.isIdentification.restrOpen
    hs).of_eqOnSource ⟨inter_right_comm _ _ _, fun _ _ => rfl⟩, W, h1.isCovered, fun y hy => ?_⟩
  exact h1.apply_eq hy.1 (.inr hy.2)

end FurtherProofs.Orbifold

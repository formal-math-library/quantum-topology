/-
The solutions of lowest energy on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestAt
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Uniqueness

/-!
# Solutions of lowest energy

On a four-orbifold with a static part the energy of a solution is not negative.  If flat connections
are rigid off the static part, then a solution without energy is the only one with its limits, up to
gauge transformations.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.hasLowestAt`
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F}
  {Y : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice}
  {e : Bool → κ} {i : ∀ b, Y.Slice → (N (e b)).Slice}

/-- **A regular solution without curvature in the direction of the time** has the lowest energy. -/
theorem HasStaticPart.hasLowestAt (h : W.HasStaticPart P.toFun Y j O K e i) {μ : Type*}
    {Z : μ → Set M} (hZ : W.HasRigidParts j K (e true) Z) (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R) {A : M → FormSpace}
    (hA : F.theory.IsField A) (hAs : F.IsSolution P.toFun A)
    (hA0 : ∀ z, ∀ l : Fin 3, F.curvature A 0 l.succ z = 0) (hr : P.problem.IsRegular ((), A))
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) : W.HasLowestAt P.problem 0 x := by
  have hs {x z} (hz : z ∈ P.problem.solutions {z | z.2 ∈ W.withLimits x}) :
      F.IsSolution P.toFun z.2 :=
    (Perturbation.equation_problem_eq_zero_iff hz.1.isField.1).1 hz.1.equation_eq_zero
  have he {x A} (hx : A ∈ W.withLimits x) (hA : F.IsSolution P.toFun A) (c : ℝ) :=
    W.eventually_energy_le_iff hN hA.isConnection hx (e := c) fun k =>
      (hP k).imp fun R hR => hR.isSolutionAfter hA
  refine ⟨fun {y z} hz => ?_, ((), A), ⟨⟨hA, ?_, rfl⟩, hx⟩, ?_, hr, fun z hz hz' => ?_⟩
  · obtain ⟨R, h1, hR⟩ := (((he hz.2 (hs hz) _).2 le_rfl).and (eventually_gt_atTop 0)).exists
    exact (h.energy_nonneg (hs hz).isConnection hR fun x _ l =>
      (hs hz).selfDualCurvature_add l x).trans h1
  · exact (Perturbation.equation_problem_eq_zero_iff hAs.isConnection).2 hAs
  · refine (he hx hAs 0).1 ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [h.energy_eq hAs.isConnection hR fun x _ l => hAs.selfDualCurvature_add l x]
    simp [hA0]
  · exact h.isGaugeEquivalent hZ hAs (hs hz) hA0 (h.curvature_eq_zero hN hP (hs hz) hz.2 hz') hx
      hz.2 rfl

end FurtherProofs.Orbifold.QuaternionBundle.Ends

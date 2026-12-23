/-
Regular data on a four-orbifold have finitely many solutions of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.SmallWeights
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero

/-!
# Finitely many solutions of regular data

If the solutions of a datum on all bundles over a four-orbifold which are the same on its ends are
regular, then those of dimension zero on each bundle have finitely many classes.

## Main result

* `FurtherProofs.Orbifold.Family.IsRegularBelow.finite_quotient`
-/

open scoped Manifold
open Set Module
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends N ε} {C : Set M} {ν : ℕ}

/-- **The solutions of dimension zero** of regular data have finitely many classes. -/
theorem Family.IsRegularBelow.finite_quotient {P : Family F Unit} (h : P.IsRegularBelow W C univ 0)
    (hP : P.IsCylindrical W) (hν : HasIndexStep ν I M) (hν' : 0 < ν)
    (hM : OrbifoldSpace.IsSharp I M) (hM' : ∀ x : M, HasSignChart 4 I x)
    (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).IsMorse) (x : ∀ k, (N k).CriticalClass) :
    Finite (Quotient ((P.problem fun _ _ => ()).setoid
      (W.ofDimension (P.problem fun _ _ => ()) x 0))) := by
  have h1 := h.hasInnerLimits_univ hP hν hM hM' hI hW hWC hN
  have h2 : {z | z ∈ W.ofDimension (P.problem fun _ _ => ()) x 0 ∧ z.1 ∈ univ} =
      W.ofDimension (P.problem fun _ _ => ()) x 0 := ext fun z => and_iff_left (mem_univ z.1)
  rw [← closure_univ] at h1
  exact h2 ▸ (h.isRegularOver hP).finite_quotient le_rfl hN h1 hW
    (by rwa [finrank_zero_of_subsingleton]) x

end FurtherProofs.Orbifold

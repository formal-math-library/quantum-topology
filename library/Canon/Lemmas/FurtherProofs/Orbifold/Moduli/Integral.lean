/-
The solutions with given limits and given dimension are invariant, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension

/-!
# Solutions with given limits over orbifolds

The solutions with given limits at which the equation has a given index are invariant under gauge
transformations.  This is what is needed in order to integrate over their classes.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

variable [T2Space M] {W : F.Ends N ε} {P : Perturbation F}

/-- The solutions with given limits and given dimension are invariant. -/
instance (x : ∀ k, (N k).CriticalClass) (d : ℤ) :
    P.problem.IsInvariant (W.ofDimension P.problem x d) where
  mem_solutions {z _} hz hA h := by
    have hP := (P.family Unit).isGaugeInvariant_problem
      (F.theory.isCondition_of_contDiff (contDiff_const (c := ())))
    obtain ⟨A₀, R, hA₀, h0, hR⟩ := hz.2.1
    exact ⟨((hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      ⟨hz.1, trivial⟩ hA h).1, ⟨A₀, R, hA₀, h0.of_isGaugeEquivalent h, hR⟩,
        hz.2.2.of_isGaugeEquivalent hP hz.1.isField hA h⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold

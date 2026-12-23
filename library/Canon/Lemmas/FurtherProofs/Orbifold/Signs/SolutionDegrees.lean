/-
The degrees of the limits of regular solutions of a family of equations over a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# Degrees of the limits of regular solutions

The degrees of the limits at the ends of a four-orbifold add up to the parity of the index of the
linearised equations.  For a regular solution this is the number of parameters.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsOrientedBy.sum_degree_eq`
-/

open MeasureTheory Module
open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
  {w : F.TwoForm} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {o : ∀ x, P.Signs (W.withLimits x)}

/-- **The degrees of the limits of a regular solution** add up to the number of parameters. -/
theorem IsOrientedBy.sum_degree_eq (ho : W.IsOrientedBy D r w o) (hP : P.IsCylindrical W) {l : Λ}
    {A : M → PropertyP.FormSpace} (hA : F.theory.IsField A)
    {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : A ∈ W.near B)
    (hr : (P.problem fun _ _ => ()).IsRegular (l, A)) :
    ∑ k, (D k).degree (.inl (B k)) = finrank ℝ Λ := by
  obtain ⟨σ, hσ, -⟩ := ho
  obtain ⟨L, hL, hi⟩ := hr
  have h1 := hσ.hasParity (fun k => .inl (B k)) (hP.metricAt l) (S := InstantonKnot.bordered L)
    ((corner_bordered L).trans (hL.fieldOperator_eq hA).symm ▸ hP.operator_mem_labelClass hA hB)
      (isInvertible_bordered hi)
  rw [← h1, finrank_zero_of_subsingleton (M := Unit), add_zero]

end FurtherProofs.Orbifold.QuaternionBundle.Ends

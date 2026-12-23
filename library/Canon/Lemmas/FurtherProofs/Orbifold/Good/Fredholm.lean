/-
The linearised equation at an instanton over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.KernelFrame

/-!
# Instantons over an orbifold are Fredholm

Let the critical connections of a perturbation of the Chern-Simons function be non-degenerate.  Then
the linearised equation of anti-self-duality at an instanton is a Fredholm operator.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsInstanton.isFredholm_sliceDeriv`: the linearised equation.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

/-- The linearised equation at an instanton over the cylinder of a datum. -/
private theorem SliceDatum.isFredholm_sliceDeriv {N : SliceDatum J} [ConnectedSpace N.Slice]
    {A : ℝ × N.Slice → FormSpace} (hN : N.term.IsRegular) (hA : N.term.IsInstanton A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) :
    (N.perturbation.sliceDeriv hA.isConnection hb hC 0).IsFredholm := by
  obtain ⟨s, s', A₀, r, hA₀, hAA₀, hr⟩ := hA.exists_mem_withLimits hN
  have h0 : ((N.family Unit).problem fun _ _ => ()).equation ((), A) = 0 := funext fun p =>
    (SliceDatum.equation_family_eq_zero_iff hA.isConnection () p).2 fun i =>
      hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i
  obtain ⟨L, hL, h1, -⟩ := N.cylinder.hasDimension_of_memLp (N.isAdapted_family Unit)
    (fun k => by rcases k with k | k <;> exact hN) hA₀ hr (N.cylinder.exists_norm_le hA₀ hr) hC
      ⟨hA.isConnection, hb⟩ hAA₀ (fun _ => .one)
        (N.bundle.cylinder.theory.isCondition_of_subsingleton fun _ _ => ())
          (by rw [h0]; exact MemLp.zero)
  have h2 := Perturbation.linearization_apply (P := N.perturbation) hL hA.isConnection hb hC
  exact (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun J =>
    congrArg Prod.fst (h2 ((), J)))).mp (FloerAnalysis.isFredholm_equiv_comp h1
      (ContinuousLinearEquiv.uniqueProd ℝ _ Unit).symm
      (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1

/-- **The linearised equation at an instanton is a Fredholm operator.** -/
theorem SliceTerm.IsInstanton.isFredholm_sliceDeriv {N : Type} [TopologicalSpace N]
    [OrbifoldSpace J N] [IsNearlyDouble J N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
    [CompactSpace N] [SecondCountableTopology N] [ConnectedSpace N] {T : MetricFrame J N 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {B : ℝ × N → FormSpace} (hS : S.IsRegular)
    (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) :
    (S.line.sliceDeriv hB.isConnection hb hC 0).IsFredholm := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  exact SliceDatum.isFredholm_sliceDeriv (N := ⟨N, T, F, S⟩) hS hB hb hC

end FurtherProofs.Orbifold

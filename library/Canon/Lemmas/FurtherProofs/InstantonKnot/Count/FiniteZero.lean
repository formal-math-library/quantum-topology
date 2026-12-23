/-
Finitely many solutions of dimension zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.RegularFamilies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FiniteClasses

/-!
# Finitely many solutions of dimension zero

The solutions of dimension zero of a regular family have finitely many classes, as nothing is lost
in their limits.  So they can be counted.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsRegularOver.isCounted`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {U : Set Λ} {j : ℤ}
  {x : ∀ k, (N k).CriticalClass}

/-- **The solutions of dimension zero** of a regular family can be counted. -/
theorem Family.IsRegularOver.isCounted (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hΦ : finrank ℝ Φ ≤ 6)
    {o : P.Signs (W.withLimits x)} (ho : o.IsInvariant) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} fun z =>
      o.sgn z ((P.problem C).linearization z) := by
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  have := W.isInvariant_ofDimension (P := P) x h.isCondition 0 U
  let K := {z : Λ × (M → FormSpace) | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ U}
  have h1 := Family.hasSlices (P := P) h.isCondition hW (x := x) (fun k B _ _ hφ h0 =>
    (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩) h.isOpen 0
  have h2 : Finite (Quotient ((P.problem C).setoid K)) := by
    refine h1.finite_quotient (fun y => ?_) fun z hz => (h.isRegularTo x).isRegular
      ⟨hz.1, hz.2.1.1, subset_closure hz.2.2⟩ hz.2.1.2 hj
    obtain ⟨φ, hφ, z, hz, hzU, h3, h4⟩ := h.isRegularOn.exists_tendsto (by omega) hN hW hE hE' hΦ
      (z := fun n => ((y n).parameter, (y n).field)) fun n =>
        ⟨⟨(y n).isSolution, (y n).mem.1⟩, subset_closure (y n).mem.2⟩
    have h5 : z.1 ∈ U := by
      by_contra h5
      exact h.notMem_frontier x z hz ⟨hzU, by rwa [h.isOpen.interior_eq]⟩
    let z₀ : (P.problem C).SolutionSpace K := ⟨z, hz.1, hz.2, h5⟩
    obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y ∘ φ) (z := z₀) h3
      fun δ hδ => h4 δ hδ
    exact ⟨z₀, φ, g, hφ, hg⟩
  refine Problem.isCounted_of_finite (fun z hz w hw => ho.sgn_eq h.isCondition hz.1.isField
    hw.1.isField hz.2.1 hw.2.1) ?_
  have h3 (c : {c : Quotient ((P.problem C).setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}) //
      (P.problem C).IsRegular c.out.1}) : c.1.out.1 ∈ (P.problem C).solutions K :=
    ⟨c.1.out.2.1, ⟨c.1.out.2.2.1, c.2.hasDimension⟩, c.1.out.2.2.2⟩
  refine .of_injective (fun c => (⟦⟨_, h3 c⟩⟧ : Quotient ((P.problem C).setoid K)))
    fun c c' h => ?_
  refine Subtype.ext ?_
  rw [← c.1.out_eq, ← c'.1.out_eq]
  exact Quotient.sound (s := (P.problem C).setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U})
    (Quotient.exact (s := (P.problem C).setoid K) h)

end FurtherProofs.InstantonKnot

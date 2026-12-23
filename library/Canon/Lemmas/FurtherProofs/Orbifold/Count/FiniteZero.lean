/-
Finitely many solutions of dimension zero over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.InnerFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OldInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Count.BoundaryFormula
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FiniteClasses

/-!
# Finitely many solutions of dimension zero

The solutions of dimension zero of a regular family have finitely many classes, as nothing is lost
in their limits.  So they can be counted, with signs or without them.

## Main results

* `FurtherProofs.Orbifold.Family.IsRegularOver.finite_quotient`: there are finitely many classes.
* `FurtherProofs.Orbifold.Family.IsRegularOver.isCounted_of_hasInnerLimits`,
  `FurtherProofs.Orbifold.Family.IsRegularOver.isCounted`: the numbers with signs.
* `FurtherProofs.Orbifold.Family.IsRegularOver.isCounted_one_of_hasInnerLimits`,
  `FurtherProofs.Orbifold.Family.IsRegularOver.isCounted_one`: the numbers without signs.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {U : Set Λ} {j : ℤ}
  {x : ∀ k, (N k).CriticalClass} {ν : ℕ}

omit [SigmaCompactSpace M] in
/-- **The solutions of dimension zero** of a regular family have finitely many classes, if solutions
of small dimension have limits without bubbles. -/
theorem Family.IsRegularOver.finite_quotient (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W (closure U) ν)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν)
    (x : ∀ k, (N k).CriticalClass) :
    Finite (Quotient ((P.problem C).setoid
      {z | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ U})) := by
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  have := W.isInvariant_ofDimension (P := P) x h.isCondition 0 U
  have h1 := Family.hasSlices (P := P) h.isCondition hW (x := x) (fun k B _ _ hφ h0 =>
    (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩) h.isOpen 0
  refine h1.finite_quotient (fun y => ?_) fun z hz => (h.isRegularTo x).isRegular
    ⟨hz.1, hz.2.1.1, subset_closure hz.2.2⟩ hz.2.1.2 hj
  obtain ⟨φ, hφ, z, hz, hzU, h3, h4⟩ := h.isRegularOn.exists_tendsto_of_hasInnerLimits
    (by omega) hN hL hΦ (z := fun n => ((y n).parameter, (y n).field)) fun n =>
      ⟨⟨(y n).isSolution, (y n).mem.1⟩, subset_closure (y n).mem.2⟩
  have h5 : z.1 ∈ U := by
    by_contra h5
    exact h.notMem_frontier x z hz ⟨hzU, by rwa [h.isOpen.interior_eq]⟩
  let z₀ : (P.problem C).SolutionSpace {z | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ U} :=
    ⟨z, hz.1, hz.2, h5⟩
  obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y ∘ φ) (z := z₀) h3
    fun δ hδ => h4 δ hδ
  exact ⟨z₀, φ, g, hφ, hg⟩

omit [SigmaCompactSpace M] in
/-- The solutions of dimension zero of a regular family can be counted with the signs `σ`. -/
private theorem isCounted_of_forall (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W (closure U) ν)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν)
    {σ : Λ × (M → FormSpace) → ℤ}
    (hσ : ∀ z ∈ (P.problem C).solutions {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U},
      ∀ w ∈ (P.problem C).solutions {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}, z.1 = w.1 →
        F.IsGaugeEquivalent z.2 w.2 → (P.problem C).IsRegular z →
          (P.problem C).IsRegular w ∧ σ z = σ w) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} σ := by
  let K := {z : Λ × (M → FormSpace) | z ∈ W.ofDimension (P.problem C) x 0 ∧ z.1 ∈ U}
  have h2 : Finite (Quotient ((P.problem C).setoid K)) := h.finite_quotient hj hN hL hW hΦ x
  refine Problem.isCounted_of_finite hσ ?_
  have h3 (c : {c : Quotient ((P.problem C).setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}) //
      (P.problem C).IsRegular c.out.1}) : c.1.out.1 ∈ (P.problem C).solutions K :=
    ⟨c.1.out.2.1, ⟨c.1.out.2.2.1, c.2.hasDimension⟩, c.1.out.2.2.2⟩
  refine .of_injective (fun c => (⟦⟨_, h3 c⟩⟧ : Quotient ((P.problem C).setoid K)))
    fun c c' h => ?_
  refine Subtype.ext ?_
  rw [← c.1.out_eq, ← c'.1.out_eq]
  exact Quotient.sound (s := (P.problem C).setoid {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U})
    (Quotient.exact (s := (P.problem C).setoid K) h)

omit [SigmaCompactSpace M] in
/-- **The solutions of dimension zero** of a regular family can be counted, if solutions of small
dimension have limits without bubbles. -/
theorem Family.IsRegularOver.isCounted_of_hasInnerLimits (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W (closure U) ν)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν)
    {o : P.Signs (W.withLimits x)} (ho : o.IsInvariant) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} fun z =>
      o.sgn z ((P.problem C).linearization z) :=
  isCounted_of_forall h hj hN hL hW hΦ fun _ hz _ hw =>
    ho.sgn_eq h.isCondition hz.1.isField hw.1.isField hz.2.1 hw.2.1

/-- **The solutions of dimension zero** of a regular family can be counted. -/
theorem Family.IsRegularOver.isCounted (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hΦ : finrank ℝ Φ < ν)
    {o : P.Signs (W.withLimits x)} (ho : o.IsInvariant) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} fun z =>
      o.sgn z ((P.problem C).linearization z) :=
  h.isCounted_of_hasInnerLimits hj hN (h.isRegularOn.hasInnerLimits hN hM hW)
    (fun U hU => hW U (isClopenOnStrata hU)) hΦ ho

omit [SigmaCompactSpace M] in
/-- **The solutions of dimension zero** of a regular family can be counted without signs, if
solutions of small dimension have limits without bubbles. -/
theorem Family.IsRegularOver.isCounted_one_of_hasInnerLimits (h : P.IsRegularOver W C U j)
    (hj : 0 ≤ j) (hN : ∀ k, (N k).IsMorse) (hL : P.HasInnerLimits W (closure U) ν)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hΦ : finrank ℝ Φ < ν) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 1 := by
  refine isCounted_of_forall h hj hN hL hW hΦ fun z hz w hw h1 h2 hr => ⟨?_, rfl⟩
  obtain ⟨l, A⟩ := z
  obtain ⟨l', B⟩ := w
  obtain rfl : l = l' := h1
  exact hr.of_isGaugeEquivalent (P.isGaugeInvariant_problem h.isCondition) hz.1.isField
    hw.1.isField h2

/-- **The solutions of dimension zero** of a regular family can be counted without signs. -/
theorem Family.IsRegularOver.isCounted_one (h : P.IsRegularOver W C U j) (hj : 0 ≤ j)
    (hN : ∀ k, (N k).IsMorse) (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hΦ : finrank ℝ Φ < ν) :
    (P.problem C).IsCounted {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U} 1 :=
  h.isCounted_one_of_hasInnerLimits hj hN (h.isRegularOn.hasInnerLimits hN hM hW)
    (fun U hU => hW U (isClopenOnStrata hU)) hΦ

end FurtherProofs.Orbifold

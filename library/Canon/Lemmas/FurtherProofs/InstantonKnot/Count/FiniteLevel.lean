/-
Finitely many solutions over the boundary of a set of parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.BoundaryFormula

/-!
# Finitely many solutions on a level

The solutions of dimension one with `φ = 0` have finitely many classes if they are regular and if no
trajectory is lost near the level.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.BreaksAtMostOnce.finite_quotient_level`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass}

open Classical in
/-- **Finitely many solutions on a level** of a function of the parameters. -/
theorem BreaksAtMostOnce.finite_quotient_level (hC : F.theory.IsCondition C) {φ : Λ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    (hs : ∀ U : Set Λ, IsOpen U → haveI := W.isInvariant_ofDimension (P := P) x hC 1 U
      (P.problem C).HasSlices (F.sliceSpaces P.isSmoothFamily_metric P.isCompact_core
        fun l _ hx => P.metric_eq_one l hx) {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U}
          F.boundedGaugeGroup fun y : (P.problem C).SolutionSpace
            {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U} => (y.parameter, y.field))
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
    (hS : ∀ k, ∃ S, (N k).IsClock S (x k)) :
    Finite (Quotient (((P.problem C).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem C) x 1))) := by
  choose S hS using hS
  obtain ⟨δ, hδ, R, hR⟩ := hP.exists_forall_boundary hc hS (ρ := 3) (by norm_num) hφ h0
  obtain ⟨-, h1, h2⟩ := hR R le_rfl
  set Q := P.problem C
  let K : Set (Λ × (M → FormSpace)) := {z | z ∈ W.ofDimension Q x 1 ∧ z.1 ∈ {l | φ l < δ}}
  have : Q.IsInvariant K := W.isInvariant_ofDimension x hC 1 _
  have hφC : F.theory.IsCondition fun (l : Λ) (_ : M → FormSpace) => φ l :=
    F.theory.isCondition_of_contDiff hφ
  have h3 := hs {l | φ l < δ} (isOpen_lt hφ.continuous continuous_const)
  have h4 : Finite (Quotient ((Q.level (fun l _ => φ l) 0).setoid K)) := by
    refine h3.finite_quotient_level hφC (fun y hy => ?_) fun z hz => ?_
    · obtain ⟨ψ, hψ, z', hz', h4⟩ := h2 (fun n => ((y n).parameter, (y n).field)) fun n => by
        have h5 : φ (y n).parameter / δ = 0 := div_eq_zero_iff.2 (.inl (hy n))
        refine ⟨⟨(y n).isSolution, (y n).mem⟩, fun i => ?_⟩
        cases i with
        | none => exact h5.le
        | some k =>
          have h6 := h1 _ ⟨(y n).isSolution, (y n).mem⟩ none
            (show (0 : ℝ) - 1 ≤ φ (y n).parameter / δ by rw [h5]; norm_num) (some k) (by simp)
          exact h6.le.trans (sub_le_self _ zero_le_one)
      have h5 : φ z'.1 = 0 := tendsto_nhds_unique ((hφ.continuous.tendsto _).comp hz')
        (tendsto_const_nhds.congr fun n => (hy (ψ n)).symm)
      let z₀ : Q.SolutionSpace K := ⟨z', h4.mem.1, h4.mem.2, h5.trans_lt hδ⟩
      obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y ∘ ψ) (z := z₀) hz'
        fun δ hδ => h4.exists_isClose hδ
      exact ⟨z₀, ψ, g, hψ, hg⟩
    · exact hr.isRegular ⟨hz.1, hz.2.1.1⟩ (hz.2.1.2.level hz.1.isField hφC 0) le_rfl
  refine .of_injective (fun c => (⟦⟨c.out.1, c.out.2.1, c.out.2.2,
    ((Problem.mem_solutions_level.1 c.out.2).2.trans_lt hδ : φ c.out.1.1 < δ)⟩⟧ :
      Quotient ((Q.level (fun l _ => φ l) 0).setoid K))) fun c c' h => ?_
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound (s := (Q.level (fun l _ => φ l) 0).setoid (W.ofDimension Q x 1))
    (Quotient.exact (s := (Q.level (fun l _ => φ l) 0).setoid K) h)

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends

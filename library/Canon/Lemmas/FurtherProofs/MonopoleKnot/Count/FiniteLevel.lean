/-
Finitely many monopoles over the boundary of a set of parameters.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.BoundaryFormula

/-!
# Finitely many monopoles on a level

The monopoles on a level of a condition have finitely many classes if they are regular and compact
modulo gauge transformations.  For the monopoles of dimension one with `φ = 0` this is so if they
are regular and if no trajectory is lost near the level.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.finite_quotient_level`
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.BreaksAtMostOnce.finite_quotient_level`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Function Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {x : ∀ k, (N k).CriticalClass}

/-- **Finitely many monopoles on a level** of a condition, if they are regular and compact modulo
gauge transformations. -/
theorem finite_quotient_level (hE : finrank ℝ E = 4) (hP : P.HasRegularSlices W C)
    {K : Set (Λ × (M → PairSpace))} [(P.problem C).IsInvariant K]
    (hs : HasSecondSlices (P.problem C) K) {u : Λ → (M → PairSpace) → ℝ}
    (hu : S.theory.IsCondition u) {a : ℝ}
    (hcompact : ∀ z : ℕ → Λ × (M → PairSpace),
      (∀ n, z n ∈ (P.problem C).solutions K ∧ u (z n).1 (z n).2 = a) →
        ∃ z' ∈ (P.problem C).solutions K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
          Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
            ∃ v, IsGaugeEquivalent T (z (ψ n)).2 v ∧ S.distance v z'.2 ≤ δ)
    (hr : ∀ z ∈ ((P.problem C).level u a).solutions K, ((P.problem C).level u a).IsRegular z) :
    Finite (Quotient (((P.problem C).level u a).setoid K)) := by
  let K' := K ∩ {z | S.pairs.IsBounded z.2}
  have h1 : Finite (Quotient (((P.problem C).level u a).setoid K')) := by
    refine (hasSlices_problem hE hP hs).finite_quotient_level hu (fun y hy => ?_) fun z hz =>
      hr z ⟨hz.1, hz.2.1⟩
    obtain ⟨z, hz, ψ, hψ, hl, h1⟩ := hcompact (fun n => boundedPair (y n)) fun n =>
      ⟨⟨(y n).1.isSolution, (y n).1.mem⟩, hy n⟩
    obtain ⟨z', g, hg⟩ := exists_tendsto_boundedPair (y := y ∘ ψ) hE hP hs hz hl h1
    exact ⟨z', ψ, g, hψ, hg⟩
  have h2 (c : Quotient (((P.problem C).level u a).setoid K)) :
      ∃ w, IsGaugeEquivalent T c.out.1.2 w ∧
        (c.out.1.1, w) ∈ ((P.problem C).level u a).solutions K' := by
    obtain ⟨h3, h4⟩ := Problem.mem_solutions_level.1 c.out.2
    obtain ⟨w, hw, hwb⟩ := W.exists_isBounded hP h3.1
    have h5 := Problem.IsInvariant.mem_solutions h3
      ⟨hwb.isSmooth, hwb.exists_bound.imp fun C hC x => (hC x).1⟩ hw
    exact ⟨w, hw, Problem.mem_solutions_level.2 ⟨⟨h5.1, h5.2, hwb⟩,
      (hu.eq_of_isGaugeEquivalent c.out.1.1 h3.1.isField hw).symm.trans h4⟩⟩
  choose w hw hwK using h2
  refine .of_injective (fun c => (⟦⟨_, hwK c⟩⟧ :
    Quotient (((P.problem C).level u a).setoid K'))) fun c c' h => ?_
  obtain ⟨h3, h4⟩ := Quotient.exact (s := ((P.problem C).level u a).setoid K') h
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound (s := ((P.problem C).level u a).setoid K)
    ⟨h3, S.theory.equivalence.trans (S.theory.equivalence.trans (hw c) h4)
      (S.theory.equivalence.symm (hw c'))⟩

open Classical in
/-- **Finitely many monopoles on a level** of a function of the parameters. -/
theorem BreaksAtMostOnce.finite_quotient_level (hE : finrank ℝ E = 4) (hPW : P.HasRegularSlices W C)
    {φ : Λ → ℝ} (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (hP : W.BreaksAtMostOnce (P.problem C) {l | φ l ≤ c} x)
    (hs : ∀ U : Set Λ, IsOpen U → HasSecondSlices (P.problem C)
      {z | z ∈ W.ofDimension (P.problem C) x 1 ∧ z.1 ∈ U})
    (h0 : ∀ k s, ∀ z ∈ (P.problem C).solutions (W.ofDimension (P.problem C) (update x k s) 0),
      φ z.1 ≠ 0)
    (hr : ((P.problem C).level (fun l _ => φ l) 0).IsRegularTo
      {z | z.2 ∈ withLimits W.toEnd x} 0) :
    Finite (Quotient (((P.problem C).level (fun l _ => φ l) 0).setoid
      (W.ofDimension (P.problem C) x 1))) := by
  have hC := hPW.isCondition
  have hf (k : κ) : ∃ f, (N k).IsInvariantFunction f ∧ (N k).IsClock f (x k) :=
    have := (hPW.isRegular k).finite_criticalClass
    SliceDatum.exists_isClock (x k)
  choose f hf using hf
  obtain ⟨δ, hδ, R, hR⟩ := hP.exists_forall_boundary hc hf (ρ := 3) (by norm_num) hφ h0
  obtain ⟨-, h1, h2⟩ := hR R le_rfl
  set Q := P.problem C
  let K : Set (Λ × (M → PairSpace)) := {z | z ∈ W.ofDimension Q x 1 ∧ z.1 ∈ {l | φ l < δ}}
  have : Q.IsInvariant K := W.isInvariant_ofDimension hC x 1 _
  have hφC : S.theory.IsCondition fun (l : Λ) (_ : M → PairSpace) => φ l :=
    S.theory.isCondition_of_contDiff hφ
  have h3 := hs {l | φ l < δ} (isOpen_lt hφ.continuous continuous_const)
  have h4 : Finite (Quotient ((Q.level (fun l _ => φ l) 0).setoid K)) := by
    refine Ends.finite_quotient_level hE hPW h3 hφC (fun z hz => ?_) fun z hz =>
      hr.isRegular ⟨hz.1, hz.2.1.1⟩ (hz.2.1.2.level hz.1.isField hφC 0) le_rfl
    obtain ⟨ψ, hψ, z', hz', h4⟩ := h2 z fun n => by
      have h5 : φ (z n).1 / δ = 0 := div_eq_zero_iff.2 (.inl (hz n).2)
      refine ⟨(hz n).1, fun i => ?_⟩
      cases i with
      | none => exact h5.le
      | some k =>
        have h6 := h1 _ (hz n).1 none
          (show (0 : ℝ) - 1 ≤ φ (z n).1 / δ by rw [h5]; norm_num) (some k) (by simp)
        exact h6.le.trans (sub_le_self _ zero_le_one)
    have h5 : φ z'.1 = 0 := tendsto_nhds_unique ((hφ.continuous.tendsto _).comp hz')
      (tendsto_const_nhds.congr fun n => (hz (ψ n)).2.symm)
    exact ⟨z', ⟨h4.mem.1, h4.mem.2, h5.trans_lt hδ⟩, ψ, hψ, hz', fun δ hδ =>
      h4.exists_distance_le hδ⟩
  have h5 (c : Quotient ((Q.level (fun l _ => φ l) 0).setoid (W.ofDimension Q x 1))) :
      c.out.1 ∈ (Q.level (fun l _ => φ l) 0).solutions K := by
    obtain ⟨h5, h6⟩ := Problem.mem_solutions_level.1 c.out.2
    exact ⟨c.out.2.1, h5.2, h6.trans_lt hδ⟩
  refine .of_injective (fun c => (⟦⟨_, h5 c⟩⟧ :
    Quotient ((Q.level (fun l _ => φ l) 0).setoid K))) fun c c' h => ?_
  rw [← c.out_eq, ← c'.out_eq]
  exact Quotient.sound (s := (Q.level (fun l _ => φ l) 0).setoid (W.ofDimension Q x 1))
    (Quotient.exact (s := (Q.level (fun l _ => φ l) 0).setoid K) h)

end FurtherProofs.MonopoleKnot.SpincBundle.Ends

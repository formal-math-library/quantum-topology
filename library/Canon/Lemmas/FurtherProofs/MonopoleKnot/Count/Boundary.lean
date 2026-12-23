/-
The boundary of a family of monopoles of dimension one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceCondition

/-!
# The boundary of a family of dimension one

The monopoles of dimension one whose parameters satisfy `φ ≤ 0` form a curve.  Its ends are the
monopoles with `φ = 0` and those which lose a trajectory at an end of the four-manifold, at a given
late time.  Together they are the monopoles at which one of finitely many functions has a given
value.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.boundaryFunction`: the functions which have given
  values at the boundary.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.BreaksAtMostOnce.exists_forall_boundary`: the
  boundary.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  (W : S.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ} {x : ∀ k, (N k).CriticalClass}

/-- The functions of which one has a given value at the boundary of the family: the clocks and, on
the scale `δ`, the function `φ` of the parameters. -/
def boundaryFunction (f : ∀ k, MonopoleFloer.Field (N k).Slice → ℝ) (ρ R : ℝ) (φ : Λ → ℝ) (δ : ℝ) :
    Option κ → Λ → (M → PairSpace) → ℝ
  | none, l, _ => φ l / δ
  | some k, _, v => W.clock (f k) ρ R v

variable {W} {f : ∀ k, MonopoleFloer.Field (N k).Slice → ℝ} {φ : Λ → ℝ} {c ρ : ℝ}

open Classical in
/-- **The boundary of a family of dimension one**: the functions have their values at one place at a
time, and inside the family is compact. -/
theorem BreaksAtMostOnce.exists_forall_boundary [Finite κ]
    (h : W.BreaksAtMostOnce P {l | φ l ≤ c} x) (hc : 0 < c)
    (hf : ∀ k, (N k).IsInvariantFunction (f k) ∧ (N k).IsClock (f k) (x k)) (hρ : 2 < ρ)
    (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ k s, ∀ z ∈ P.solutions (W.ofDimension P (Function.update x k s) 0), φ z.1 ≠ 0) :
    ∃ δ > 0, ∃ R₀, ∀ R ≥ R₀, (∀ i, S.theory.IsCondition (W.boundaryFunction f ρ R φ δ i)) ∧
      (∀ z ∈ P.solutions {z | z ∈ W.ofDimension P x 1 ∧ φ z.1 < δ}, ∀ i,
        i.elim 0 (fun _ => ρ) - 1 ≤ W.boundaryFunction f ρ R φ δ i z.1 z.2 →
          ∀ j ≠ i, W.boundaryFunction f ρ R φ δ j z.1 z.2 < j.elim 0 (fun _ => ρ) - 1) ∧
      ∀ z : ℕ → Λ × (M → PairSpace),
        (∀ n, z n ∈ P.solutions {z | z ∈ W.ofDimension P x 1 ∧ φ z.1 < δ} ∧
          ∀ i, W.boundaryFunction f ρ R φ δ i (z n).1 (z n).2 ≤ i.elim 0 fun _ => ρ) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z' : Λ × (M → PairSpace),
          Tendsto (fun n => (z (ψ n)).1) atTop (𝓝 z'.1) ∧ W.IsConverging P x (z ∘ ψ) z' := by
  obtain ⟨R₀, δ, hδ, h1⟩ := h.exists_forall_clock (isClosed_le hφ.continuous continuous_const)
    (fun k => (hf k).2) hρ (c := 0) hφ.continuous fun k s z hz _ => h0 k s z hz
  have hm : 0 < min δ c := lt_min hδ hc
  refine ⟨min δ c, hm, max R₀ (ρ + 1), fun R hR => ⟨fun i => ?_, fun z hz i hi j hj => ?_,
    fun z hz => ?_⟩⟩
  · cases i with
    | none => exact S.theory.isCondition_of_contDiff (hφ.div_const _)
    | some k => exact W.isCondition_clock (hf k).1 (by linarith [le_max_right R₀ (ρ + 1)]) Λ
  · have hzU : φ z.1 ≤ c := hz.2.2.le.trans (min_le_right _ _)
    have h2 (k) (hk : ρ - 1 ≤ W.clock (f k) ρ R z.2) :=
      (h1 R ((le_max_left _ _).trans hR)).1 z ⟨hz.1, hz.2.1⟩ hzU k hk
    simp only [sub_zero] at h2
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hj
      | some k =>
        have h3 : -min δ c ≤ φ z.1 := by
          have := (le_div_iff₀ hm).1 hi
          simpa using this
        by_contra! h4
        exact (h2 k h4).1.not_ge (abs_le.2 ⟨(neg_le_neg (min_le_left _ _)).trans h3,
          hz.2.2.le.trans (min_le_left _ _)⟩)
    | some i =>
      cases j with
      | none =>
        change φ z.1 / min δ c < 0 - 1
        rw [div_lt_iff₀ hm]
        rcases lt_abs.1 (h2 i hi).1 with h3 | h3
        · exact absurd (h3.trans hz.2.2) (min_le_left _ _).not_gt
        · linarith [min_le_left δ c]
      | some j => exact (h2 i hi).2 j fun hij => hj (congrArg some hij)
  · exact (h1 R ((le_max_left _ _).trans hR)).2 z fun n => ⟨⟨(hz n).1.1, (hz n).1.2.1⟩,
      (hz n).1.2.2.le.trans (min_le_right _ _), fun k => (hz n).2 (some k)⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Ends

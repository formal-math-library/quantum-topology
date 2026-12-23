/-
Times near which the energy of a sequence of trajectories concentrates.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Marks

/-!
# Times with energy near them

The times where the energy of a sequence of functions concentrates can be chosen such that there is
more than the given energy near each of them.

## Main results

* `FurtherProofs.MonopoleKnot.exists_marks_lt`
-/

open Filter Set MeasureTheory Topology

namespace FurtherProofs.MonopoleKnot

/-- **Times where energy concentrates**, with more than the given energy near each of them. -/
theorem exists_marks_lt {η E : ℝ} (hη : 0 < η) {I : ℕ → Set ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hf0 : ∀ n t, 0 ≤ f n t)
    (hE : ∀ n, ∀ a ∈ I n, ∀ b ∈ I n, a ≤ b → ∫ t in (a - 2)..(b + 3), f n t ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (N : ℕ) (τ : Fin N → ℕ → ℝ), (∀ i n, τ i n ∈ I (φ n)) ∧
      (∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧ ∃ R : ℝ,
        (∀ i, ∀ᶠ n in atTop, ∃ s, |s - τ i n| < R ∧ η < ∫ t in (s - 2)..(s + 3), f (φ n) t) ∧
        ∀ n, ∀ s ∈ I (φ n), (∀ i, R ≤ |s - τ i n|) → ∫ t in (s - 2)..(s + 3), f (φ n) t ≤ η := by
  classical
  let P (N : ℕ) : Prop := ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ τ : Fin N → ℕ → ℝ,
    (∀ i n, τ i n ∈ I (φ n)) ∧ (∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧
      ∃ R : ℝ, ∀ n, ∀ s ∈ I (φ n), (∀ i, R ≤ |s - τ i n|) →
        ∫ t in (s - 2)..(s + 3), f (φ n) t ≤ η
  have hP : ∃ N, P N := by
    obtain ⟨φ, hφ, N, τ, h1, h2, -, h3⟩ := exists_marks (M := 0) (σ := Fin.elim0) hη hf hf0 hE
      (fun i => i.elim0) fun i => i.elim0
    exact ⟨N, φ, hφ, τ, h1, h2, h3⟩
  -- the smallest number of times
  obtain ⟨N, ⟨φ, hφ, τ, h1, h2, R, hR⟩, hN⟩ : ∃ N, P N ∧ ∀ M < N, ¬ P M :=
    ⟨Nat.find hP, Nat.find_spec hP, fun M => Nat.find_min hP⟩
  refine ⟨φ, hφ, N, τ, h1, h2, R, fun i => ?_, hR⟩
  by_contra h
  obtain ⟨ψ, hψ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.is_lt)
  refine hN M M.lt_succ_self ⟨φ ∘ ψ, hφ.comp hψ, fun j n => τ (i.succAbove j) (ψ n),
    fun j n => h1 _ _, fun j k hjk => (h2 _ _ (i.strictMono_succAbove hjk)).comp hψ.tendsto_atTop,
    R, fun n s hs hj => ?_⟩
  by_cases hi : |s - τ i (ψ n)| < R
  · exact not_lt.1 fun h3 => h n ⟨s, hi, h3⟩
  · refine hR _ s hs fun j => ?_
    rcases eq_or_ne j i with rfl | hji
    · exact not_lt.1 hi
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hji
      exact hj j

end FurtherProofs.MonopoleKnot

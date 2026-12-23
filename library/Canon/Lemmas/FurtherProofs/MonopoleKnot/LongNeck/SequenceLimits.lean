/-
Limits of monopoles of one dimension on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.DimensionEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.ExistsLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.LimitDimension

/-!
# Monopoles of one dimension on longer and longer necks

Monopoles of one dimension on four-manifolds with longer and longer necks have bounded energy.  So
after gauge transformations a subsequence has limits on both halves.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.exists_isStretchedLimit_of_mem`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass} {d : ℤ}

/-- **Limits of monopoles of one dimension** on longer and longer necks. -/
theorem IsStretching.exists_isStretchedLimit_of_mem
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    {z : ∀ n, (Λ × Λ') × (M n → PairSpace)}
    (hz : ∀ n, z n ∈ ((P n).problem (C n)).solutions ((W n).ofDimension ((P n).problem (C n))
      (fun | .inl k => c k | .inr k => c' k) d)) {l : Λ × Λ'}
    (hl : Tendsto (fun n => (z n).1) atTop (𝓝 l)) :
    ∃ (φ : ℕ → ℕ) (u : ∀ n, M (φ n) → PairSpace) (t₀ : ℝ) (a : L → PairSpace) (b : R → PairSpace)
      (j : K → ℕ) (j₁ : κ → ℕ) (j₂ : κ' → ℕ), StrictMono φ ∧
      (∀ n, IsGaugeEquivalent (T (φ n)) (z (φ n)).2 (u n)) ∧ (∀ n, (S (φ n)).pairs.IsSmooth (u n)) ∧
      IsStretchedLimit (fun n => X (φ n)) W' W'' t₀ u a b j j₁ j₂ ∧
      ∀ᶠ n in atTop, ((z (φ n)).1, u n) ∈ ((P (φ n)).problem (C (φ n))).solutions
        ((W (φ n)).ofDimension ((P (φ n)).problem (C (φ n)))
          (fun | .inl k => c k | .inr k => c' k) d) := by
  have hN₁ (k) : (N₁ k).IsRegular := hX.hasRegularEnds_left.isRegular (.inr k)
  have hN₂ (k) : (N₂ k).IsRegular := hX.hasRegularEnds_right.isRegular (.inr k)
  -- representatives with limits
  choose u hu hzu y hy huy using fun n => SpincBundle.Ends.exists_isAsymptotic_isRepresentedBy
    (hX.hasRegularEnds n).toHasRegularSlices (hz n).1 (hz n).2.1
  have hinv (n : ℕ) {v : M n → PairSpace} (hv : (S n).theory.IsField v)
      (h : IsGaugeEquivalent (T n) (z n).2 v) : ((z n).1, v) ∈ ((P n).problem (C n)).solutions
        ((W n).ofDimension ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d) :=
    have h1 := ((W n).isInvariant_ofDimension (hX.hasRegularEnds n).isCondition
      (fun | .inl k => c k | .inr k => c' k) d univ).mem_solutions
        ⟨(hz n).1, (hz n).2, trivial⟩ hv h
    ⟨h1.1, h1.2.1⟩
  -- their energy
  obtain ⟨t₁, ht₁⟩ := hX.exists_hasEnergyAtMost_of_hasDimension hl.isCompact_insert_range
    (fun | .inl k => c k | .inr k => c' k) d
  obtain ⟨φ, w, t₀, a, b, j, j₁, j₂, hφ, hw, h⟩ := hX.exists_isStretchedLimit hl
    (fun n => (hu n).1) (fun n x => congrFun (hinv _ (hu n) (hzu n)).1.equation_eq_zero x)
    (frequently_atTop.2 fun t => ⟨max t t₁, le_max_left _ _, by
      obtain ⟨B, hB⟩ := ht₁ (max t t₁) (le_max_right _ _)
      exact ⟨B, hB.mono fun n hn => hn _ (.inr ⟨n, rfl⟩) (u n) (y n) (hinv _ (hu n) (hzu n)).1
        (hinv _ (hu n) (hzu n)).2.2 (hy n) (huy n)⟩⟩)
  have hws (n : ℕ) := (hw n).isSmooth (hu (φ n)).1
  have hzw (n : ℕ) := (equivalence_isGaugeEquivalent _).trans (hzu (φ n)) (hw n)
  exact ⟨φ, w, t₀, a, b, j, j₁, j₂, hφ, hzw, hws, h,
    (h.eventually_isField (hX.comp hφ.tendsto_atTop).hasOuterEnds hN₁ hN₂ hws).mono fun n hn =>
      hinv _ hn (hzw n)⟩

end FurtherProofs.MonopoleKnot

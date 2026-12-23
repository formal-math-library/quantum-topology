/-
The energy of monopoles of a given dimension on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckLength
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Energy

/-!
# The energy and the dimension on long necks

The limits of monopoles on the outer ends of four-manifolds with longer and longer necks are given
up to gauge transformations.  The dimension of the monopoles determines the sum of the functionals
of their limits, since it does not depend on the length of the neck.  So it bounds the energy.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.exists_hasEnergyAtMost_of_hasDimension`: the bound.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Fintype K] [Fintype κ] [Fintype κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, BoundarylessManifold I (M n)] [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {Q : Set (Λ × Λ')}

/-- **The dimension bounds the energy** of monopoles on longer and longer necks with limits of given
classes on the outer ends. -/
theorem IsStretching.exists_hasEnergyAtMost_of_hasDimension
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'') (hQ : IsCompact Q)
    (c : ∀ k, (Sum.elim N₁ N₂ k).CriticalClass) (d : ℤ) :
    ∃ t₁, ∀ t₀ ≥ t₁, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ m ∈ Q, ∀ u y,
      ((P n).problem (C n)).IsSolution (m, u) → ((P n).problem (C n)).HasDimension (m, u) d →
      (∀ k, (c k).IsRepresentedBy (y k)) →
      SpincBundle.IsAsymptotic (W n).toEnd u y →
      W'.HasEnergyAtMost t₀ (r n + 3) B (u ∘ (X n).left) ∧
        W''.HasEnergyAtMost t₀ (r n + 3) B (u ∘ (X n).right) := by
  by_cases h0 : ∃ y₀ : ∀ k, MonopoleFloer.Field (Sum.elim N₁ N₂ k).Slice,
    ∀ k, (c k).IsRepresentedBy (y₀ k)
  swap
  · exact ⟨0, fun _ _ => ⟨0, .of_forall fun n m _ u y _ _ hy => absurd ⟨y, hy⟩ h0⟩⟩
  obtain ⟨y₀, hy₀⟩ := h0
  have hn {y : ∀ k, MonopoleFloer.Field (Sum.elim N₁ N₂ k).Slice}
      (hy : ∀ k, (c k).IsRepresentedBy (y k)) (k) :
      (Sum.elim N₁ N₂ k).IsNondegenerate (y k) :=
    ((hX.hasRegularEnds 0).isRegular k).isNondegenerate (hy k).isMonopole
  obtain ⟨d₀, hd₀⟩ := exists_forall_hasDimension hX.isNeckOf hX.hasOuterEnds
    (fun n => (hX.hasRegularEnds n).hasEnds.isAdapted) hX.hasRegularEnds_left.hasEnds.isAdapted
    hX.hasRegularEnds_right.hasEnds.isAdapted (fun n => (hX.hasRegularEnds n).posDef)
    (fun n => (hX.hasRegularEnds n).isCondition) (y := fun k => y₀ (.inl k))
    (z := fun k => y₀ (.inr k)) (fun k => hn hy₀ (.inl k)) fun k => hn hy₀ (.inr k)
  obtain ⟨t₁, ht₁⟩ := hX.exists_hasEnergyAtMost hQ
  refine ⟨t₁, fun t₀ ht₀ => ?_⟩
  obtain ⟨A, -, B, hB⟩ := ht₁ t₀ ht₀
  refine ⟨A * (B - (∑ k, Sum.elim ε₁ ε₂ k * (Sum.elim N₁ N₂ k).functional (y₀ k) +
    2 * Real.pi ^ 2 * (d - d₀ : ℤ))), ?_⟩
  filter_upwards [hB] with n hn' m hm u y hu hud hy huy
  have hP := hX.hasRegularEnds n
  -- the sum of the functionals is determined by the dimension
  have h1 : ∑ k, ((W n).toEnd k).flow (y₀ k) (y k) = d - d₀ := by
    have e : IsEndSystem (W n).time fun k => ((W n).toEnd k).toMetricEnd := (W n).isEndSystem
    obtain ⟨v, t, hv, hvy⟩ := (S n).exists_isSmooth_eq e fun k => (hn hy₀ k).1.smooth
    have hv₀ : SpincBundle.IsAsymptotic (W n).toEnd v y₀ :=
      ⟨hv, fun k => ⟨t, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hvy k) 1⟩⟩
    have h2 := hd₀ n m v ⟨hv, fun
      | .inl k => hv₀.2 (.inl k)
      | .inr k => hv₀.2 (.inr k)⟩
    obtain ⟨L, hL, -, h3⟩ := SpincBundle.Family.hasDimension_add_flow e (l := m) (l' := m)
      (C := C n) (C' := C n) (d := d₀ - finrank ℝ (Λ × Λ') + finrank ℝ (Φ × Φ'))
      hP.hasEnds.isAdapted (hP.posDef m) hP.hasEnds.isAdapted (hP.posDef m) hP.isCondition
      (hn hy₀) (hn hy) hv₀ huy (by convert h2 using 1; ring)
    obtain ⟨L', hL', -, h4⟩ := hud
    obtain rfl := hL.eq hL'
    linarith
  have h2 : ∑ k, Sum.elim ε₁ ε₂ k * (Sum.elim N₁ N₂ k).functional (y k) =
      ∑ k, Sum.elim ε₁ ε₂ k * (Sum.elim N₁ N₂ k).functional (y₀ k) +
        2 * Real.pi ^ 2 * (d - d₀ : ℤ) := by
    have h3 (k) := ((W n).toEnd k).flow_eq (hy₀ k) (hy k)
    have h4 : ∑ k, 2 * Real.pi ^ 2 * (((W n).toEnd k).flow (y₀ k) (y k) : ℝ) =
        2 * Real.pi ^ 2 * (d - d₀ : ℤ) := by
      rw [← Finset.mul_sum, ← Int.cast_sum, h1]
    simp only [h3, mul_sub, Finset.sum_sub_distrib] at h4
    exact (sub_eq_iff_eq_add'.1 h4)
  rw [← h2]
  exact hn' m hm u (fun k => (Sum.elim N₁ N₂ k).functional (y k)) huy.1
    (fun p => congrFun hu.equation_eq_zero p) fun k =>
      let ⟨_, _, hδ, h3⟩ := huy.2 k
      h3.tendsto_functional hδ huy.1 (hn hy k).1.smooth

end FurtherProofs.MonopoleKnot

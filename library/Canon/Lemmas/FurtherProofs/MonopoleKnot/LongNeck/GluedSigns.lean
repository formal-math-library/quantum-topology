/-
The signs of monopoles on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Splitting

/-!
# The signs of glued monopoles

On a long neck the sign of a monopole near a glued pair is the product of the signs on the halves,
up to a sign which only depends on the parameters and on the conditions, if the orientations are
compatible with glueing.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_sgn_eq`: the signs.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  [Finite K] [Finite κ] [Finite κ']
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [FiniteDimensional ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}
  {y : ∀ i, (Λ × Λ') × (M i → PairSpace)} {K' : Set (Λ × (L → PairSpace))}
  {K'' : Set (Λ' × (R → PairSpace))} {V : ∀ i, Set ((Λ × Λ') × (M i → PairSpace))}
  {o' : (P'.problem fun _ _ => ()).Signs K'} {o'' : (P''.problem fun _ _ => ()).Signs K''}
  {o : ∀ i, ((P i).problem fun _ _ => ()).Signs (V i)}

/-- **The signs of monopoles near a glued pair** are the products of the signs on the halves. -/
theorem IsStretching.eventually_sgn_eq (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    {χ : ι → T'.FieldSpace K' → T''.FieldSpace K'' → ℤ}
    (hχ : Orientation.IsGlued l (fun i => (X i).pieces PairSpace
      (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
      (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right)) χ o o' o'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z')
    (hzK : z ∈ K') (hzK' : z' ∈ K'')
    (hy : ∀ᶠ i in l, ((P i).problem (C i)).IsSolution (y i) ∧
      ((P i).problem (C i)).IsRegular (y i) ∧ y i ∈ V i)
    (hym : Tendsto (fun i => (y i).1) l (𝓝 (z.1, z'.1)))
    (hyd : ∀ d > 0, ∀ᶠ i in l, (S i).IsWithin d (y i).2 ((X i).glue z.2 z'.2)) :
    ∀ᶠ i in l, (o i).sgn (y i) (((P i).problem (C i)).linearization (y i)) =
      gluedSign Λ Λ' Φ Φ' * χ i ⟨z, hzK⟩ ⟨z', hzK'⟩ *
        (o'.sgn z ((P'.problem C').linearization z) *
          o''.sgn z' ((P''.problem C'').linearization z')) := by
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact .of_forall fun i => (h0.false i).elim
  obtain ⟨D', hD', hi'⟩ := hr
  obtain ⟨D'', hD'', hi''⟩ := hr'
  have hP := LongNeck.isExhausting_pieces PairSpace X h.tendsto
    (h.isNeckOf i₀).isEndTime_left.contMDiff.continuous.measurable
    (h.isNeckOf i₀).isEndTime_right.contMDiff.continuous.measurable
    (fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
    fun i => SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right
  have hD : ∀ᶠ i in l, ((P i).problem (C i)).IsLinearization (y i)
      (((P i).problem (C i)).linearization (y i)) := hy.mono fun i ⟨_, ⟨D, hD, _⟩, _⟩ =>
    hD.linearization_eq.symm ▸ hD
  have hsplit := h.isSplitting hz (hy.mono fun i hi => hi.1.isField) hym hyd hD hD' hD''
  have e1 := SpincBundle.Family.fst_comp_eq_fieldOperator hD' hz.left.isField
  have e2 := SpincBundle.Family.fst_comp_eq_fieldOperator hD'' hz.right.isField
  have h0 := hχ.eventually_signOf_eq hP (z₁ := ⟨z, hzK⟩) (z₂ := ⟨z', hzK'⟩) e1 e2 hi' hi'' hsplit
  filter_upwards [h0, hy, hD] with i h1 h2 h3
  have h4 : o'.sgn z D' = o'.signOf ⟨z, hzK⟩ D' := dif_pos hzK
  have h5 : o''.sgn z' D'' = o''.signOf ⟨z', hzK'⟩ D'' := dif_pos hzK'
  rw [hD'.linearization_eq, hD''.linearization_eq, h4, h5]
  exact (dif_pos h2.2.2).trans
    (h1 ⟨y i, h2.2.2⟩ (SpincBundle.Family.fst_comp_eq_fieldOperator h3 h2.1.isField))

end FurtherProofs.MonopoleKnot

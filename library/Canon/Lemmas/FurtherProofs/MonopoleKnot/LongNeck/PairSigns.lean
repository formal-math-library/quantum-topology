/-
The signs of monopoles near matched pairs on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NearLimits

/-!
# The signs near matched pairs

Let the orientations on longer and longer necks be glued from those on the halves, for all monopoles
of the slices as limits.  Then the sign of a monopole near a matched pair is the product of the two
signs.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_sgn_eq_of_isMatched`: the signs.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Manifold MonopoleFloer Set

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
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : ∀ i, (S i).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass}
  {c' : ∀ k, (N₂ k).CriticalClass} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}

/-- A matched pair and the glued pairs tend to monopoles of the slices. -/
private theorem IsStretching.exists_mem_near (hX : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z') :
    ∃ (B : ∀ k, (Sum.elim N N₁ k).Monopole) (B' : ∀ k, (Sum.elim N N₂ k).Monopole),
      (∀ k, B (.inl k) = B' (.inl k)) ∧ (∀ k, (B (.inr k)).toClass = c k) ∧
      (∀ k, (B' (.inr k)).toClass = c' k) ∧ z.2 ∈ W'.near B ∧ z'.2 ∈ W''.near B' ∧
      ∀ i, (∃ b, ∀ x, ‖(X i).glue z.2 z'.2 x‖ ≤ b) ∧ (X i).glue z.2 z'.2 ∈
        (W i).near (Sum.rec (fun k => B (.inr k)) fun k => B' (.inr k)) := by
  obtain ⟨x, a, b, hx, ha, hb, h1, h2⟩ := hz.exists_limits
  have h3 (i : ι) := (hX.isNeckOf i).isAsymptotic_glue (hX.hasOuterEnds i) h1 h2
  let B : ∀ k, (Sum.elim N N₁ k).Monopole :=
    Sum.rec (fun k => ⟨x k, hx k⟩) fun k => ⟨a k, (ha k).isGenerator⟩
  let B' : ∀ k, (Sum.elim N N₂ k).Monopole :=
    Sum.rec (fun k => ⟨x k, hx k⟩) fun k => ⟨b k, (hb k).isGenerator⟩
  refine ⟨B, B', fun _ => rfl, fun k => (B (.inr k)).isRepresentedBy.eq (ha k),
    fun k => (B' (.inr k)).isRepresentedBy.eq (hb k), ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact SpincBundle.IsAsymptotic.mem_near ((congrArg (SpincBundle.IsAsymptotic W'.toEnd z.2)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp h1)
  · exact SpincBundle.IsAsymptotic.mem_near ((congrArg (SpincBundle.IsAsymptotic W''.toEnd z'.2)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp h2)
  · exact SpincBundle.exists_norm_le_of_isAsymptotic (W i).isEndSystem (h3 i).1
      (Sum.rec (fun k => (ha k).isMonopole.smooth) fun k => (hb k).isMonopole.smooth) (h3 i).2
  · exact SpincBundle.IsAsymptotic.mem_near ((congrArg (SpincBundle.IsAsymptotic (W i).toEnd _)
      (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).mp (h3 i))

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ]
  [FiniteDimensional ℝ Φ'] {t : ∀ k, (N k).CriticalClass}
  {o : ∀ i x, (P i).Signs (withLimits (W i).toEnd x)} {o' : ∀ x, P'.Signs (withLimits W'.toEnd x)}
  {o'' : ∀ x, P''.Signs (withLimits W''.toEnd x)} {χ : ι → ℤ}
  {y : ∀ i, (Λ × Λ') × (M i → PairSpace)}

/-- **The signs of monopoles near a matched pair** are the products of the signs on the halves, up
to the signs of the glueing. -/
theorem IsStretching.eventually_sgn_eq_of_isMatched
    (hX : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hz : IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' z z')
    (hr : (P'.problem C').IsRegular z) (hr' : (P''.problem C'').IsRegular z')
    (ht : z.2 ∈ withLimits W'.toEnd (Sum.rec t c))
    (ht' : z'.2 ∈ withLimits W''.toEnd (Sum.rec t c'))
    (hχ : ∀ (B : ∀ k, (Sum.elim N N₁ k).Monopole) (B' : ∀ k, (Sum.elim N N₂ k).Monopole),
      (∀ k, B (.inl k) = B' (.inl k)) → (∀ k, (B (.inl k)).toClass = t k) →
      (∀ k, (B (.inr k)).toClass = c k) → (∀ k, (B' (.inr k)).toClass = c' k) →
      ∃ U ∈ 𝓝 z.1, ∃ U' ∈ 𝓝 z'.1, ∃ χ',
        Orientation.IsGlued l (fun i => (X i).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX.isNeckOf i).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX.isNeckOf i).isIdentification_plus_right)) χ'
          (fun i => (W i).nearSigns (o i) (U ×ˢ U')
            (Sum.rec (motive := fun k => (Sum.elim N₁ N₂ k).Monopole)
              (fun k => B (.inr k)) fun k => B' (.inr k)))
          (W'.nearSigns o' U B) (W''.nearSigns o'' U' B') ∧ ∀ i h h', χ' i ⟨z, h⟩ ⟨z', h'⟩ = χ i)
    (hy : ∀ᶠ i in l, ((P i).problem (C i)).IsSolution (y i) ∧
      ((P i).problem (C i)).IsRegular (y i) ∧ (S i).pairs.IsBounded (y i).2)
    (hyz : ∀ e > 0, ∀ᶠ i in l, ‖(y i).1 - (z.1, z'.1)‖ ≤ e ∧
      (S i).IsWithin e (y i).2 ((X i).glue z.2 z'.2)) :
    ∀ᶠ i in l, (o i (Sum.rec c c')).sgn (y i) (((P i).problem (C i)).linearization (y i)) =
      gluedSign Λ Λ' Φ Φ' * (χ i * ((o' (Sum.rec t c)).sgn z ((P'.problem C').linearization z) *
        (o'' (Sum.rec t c')).sgn z' ((P''.problem C'').linearization z'))) := by
  obtain ⟨B, B', h1, h2, h3, hB, hB', h4⟩ := hX.exists_mem_near hz
  have e1 : (fun k => (B k).toClass) = Sum.rec t c :=
    hX.hasRegularEnds_left.eq_of_mem_withLimits hz.left (W'.near_subset B hB) ht
  have e2 : (fun k => (B' k).toClass) = Sum.rec t c' :=
    hX.hasRegularEnds_right.eq_of_mem_withLimits hz.right (W''.near_subset B' hB') ht'
  obtain ⟨U, hU, U', hU', χ', h5, h6⟩ := hχ B B' h1 (fun k => congrFun e1 (.inl k)) h2 h3
  have h7 : Tendsto (fun i => (y i).1) l (𝓝 (z.1, z'.1)) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun e he =>
      (hyz e he).mono fun i hi => mem_closedBall_iff_norm.2 hi.1
  have h8 : ∀ᶠ i in l, y i ∈ ((P i).problem fun _ _ => ()).solutions {w | w.1 ∈ U ×ˢ U' ∧
      w.2 ∈ (W i).near (Sum.rec (fun k => B (.inr k)) fun k => B' (.inr k))} := by
    filter_upwards [h7 (prod_mem_nhds hU hU'), hy, hyz 1 one_pos] with i h9 h10 h11
    obtain ⟨J, hJ, -⟩ := h11.2
    obtain ⟨b, hb⟩ := h10.2.2.exists_bound
    obtain ⟨⟨b', hb'⟩, h12⟩ := h4 i
    exact ⟨⟨h10.1.isField, h10.1.equation_eq_zero, rfl⟩, h9, SpincBundle.Ends.mem_near_of_isNear
      ⟨(Lp.memLp _).ae_eq hJ.fst.fst_ae_eq, b + b',
        fun x => (norm_sub_le _ _).trans (add_le_add (hb x).1 (hb' x))⟩ h12⟩
  have hzU : z ∈ (P'.problem fun _ _ => ()).solutions {w | w.1 ∈ U ∧ w.2 ∈ W'.near B} :=
    ⟨⟨hz.left.isField, hz.left.equation_eq_zero, rfl⟩, mem_of_mem_nhds hU, hB⟩
  have hzU' : z' ∈ (P''.problem fun _ _ => ()).solutions {w | w.1 ∈ U' ∧ w.2 ∈ W''.near B'} :=
    ⟨⟨hz.right.isField, hz.right.equation_eq_zero, rfl⟩, mem_of_mem_nhds hU', hB'⟩
  have h9 := hX.eventually_sgn_eq h5 hz hr hr' hzU hzU' (y := y) (by
      filter_upwards [hy, h8] with i h9 h10
      exact ⟨h9.1, h9.2.1, h10⟩) h7 fun d hd => (hyz d hd).mono fun _ => And.right
  filter_upwards [h8, h9] with i h10 h11
  have k1 := SpincBundle.Ends.sgn_nearSigns (W := W i) (o := o i) (x := Sum.rec c c')
    (B := Sum.rec (fun k => B (.inr k)) fun k => B' (.inr k))
    (funext (Sum.rec h2 h3)) h10 (((P i).problem (C i)).linearization (y i))
  have k2 := SpincBundle.Ends.sgn_nearSigns (o := o') e1 hzU ((P'.problem C').linearization z)
  have k3 := SpincBundle.Ends.sgn_nearSigns (o := o'') e2 hzU' ((P''.problem C'').linearization z')
  exact k1.symm.trans (h11.trans ((mul_assoc _ _ _).trans (congrArg (gluedSign Λ Λ' Φ Φ' * ·)
    (congrArg₂ (· * ·) (h6 i _ _) (congrArg₂ (· * ·) k2 k3)))))

end FurtherProofs.MonopoleKnot

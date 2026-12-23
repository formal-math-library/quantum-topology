/-
The number of monopoles on a four-manifold one of whose ends is a long neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Pairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.CountedZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.AttachedCylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.PairSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionFormula

/-!
# Monopoles and trajectories on long necks

A cylinder is attached to an end of a four-manifold along longer and longer necks.  If the signs are
glued there, the number of monopoles of dimension zero is a sum over the classes on the neck.  The
terms are the products of the numbers of monopoles on the manifold and of trajectories on the
cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_number_eq_attached`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
  [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I L 4}
  {S' : SpincBundle T'} {s : L → ℝ} {D : SliceDatum} {δ : ℝ} {hδ : δ * δ = 1}
  {s' : ℝ × D.Slice → ℝ} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
  {W' : S'.Ends (Sum.elim (fun _ : Unit => D) N) (Sum.elim (fun _ => δ) ε)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s D.metric.cylinder s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N fun _ : Unit => D) (Sum.elim ε fun _ => δ)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {Q : D.spinc.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (ℝ × D.Slice → PairSpace) → Φ'} {U' : Set Λ} {U'' : Set Λ'}
  {c : ∀ k, (N k).CriticalClass} {c' : Unit → D.CriticalClass}
  {o : ∀ n x, (P n).Signs (withLimits (W n).toEnd x)} {o' : ∀ x, P'.Signs (withLimits W'.toEnd x)}
  {o'' : ∀ x, Q.Signs (withLimits (D.attached hδ).toEnd x)} {χ : (Unit → D.CriticalClass) → ℤ}

/-- Gauge transformations of a slice extend over the cylinder. -/
private theorem extendsGauge_attached : (D.attached hδ).ExtendsGauge := fun h hh =>
  ⟨fun p => h () p.2, 0, (hh ()).1.comp contMDiff_snd, fun p => (hh ()).2 p.2,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Monopoles on long necks near pairs of monopoles on the halves. -/
private theorem exists_solutions_attached {γ : Type*} [Fintype γ]
    {z : γ → (Λ × (L → PairSpace)) × (Λ' × (ℝ × D.Slice → PairSpace))} (hE : finrank ℝ E = 4)
    (hX : IsStretching atTop X W' (D.attached hδ) W P P' Q C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : Q.IsRegularOver (D.attached hδ) C'' U'' 0)
    (hz : IsPairSystem W' (D.attached hδ) (P'.problem C') (Q.problem C'') U' U'' c c' z)
    {V : ∀ n, Set (M n → PairSpace)} (hV : ∀ n, V n = withLimits (W n).toEnd (Sum.rec c c'))
    {o : ∀ n, (P n).Signs (V n)} (ho : ∀ n, (o n).IsInvariant) :
    ∃ y : γ → ∀ n, (Λ × Λ') × (M n → PairSpace),
      (∀ j, ∀ e > 0, ∀ᶠ n in atTop, ‖(y j n).1 - ((z j).1.1, (z j).2.1)‖ ≤ e ∧
        (S n).IsWithin e (y j n).2 ((X n).glue (z j).1.2 (z j).2.2)) ∧
      (∀ᶠ n in atTop, ∀ j, (y j n ∈ ((P n).problem (C n)).solutions
        {w | w.2 ∈ V n ∧ w.1 ∈ U' ×ˢ U''} ∧ ((P n).problem (C n)).IsRegular (y j n)) ∧
          (S n).pairs.IsBounded (y j n).2) ∧
      ∀ᶠ n in atTop, ((P n).problem (C n)).number {w | w.2 ∈ V n ∧ w.1 ∈ U' ×ˢ U''} (o n).sgn =
        ∑ j, (o n).sgn (y j n) (((P n).problem (C n)).linearization (y j n)) := by
  have hV' {n : ℕ} {a : ∀ k, (Sum.elim N (fun _ : Unit => D) k).CriticalClass}
      (ha : ∀ k, a (.inl k) = c k) (ha' : ∀ k, a (.inr k) = c' k) :
      withLimits (W n).toEnd a = V n :=
    (congrArg (withLimits (W n).toEnd) (funext (Sum.rec ha ha'))).trans (hV n).symm
  obtain ⟨y, h1, h2, h3⟩ := hX.exists_solutions hE h' h'' hz
  refine ⟨y, h1, h2.mono fun n hn j => ⟨⟨⟨(hn j).1.1, (hV' (fun _ => rfl) fun _ => rfl).subset
    (hn j).1.2.1, (hn j).1.2.2⟩, (hn j).2.1⟩, (hn j).2.2⟩, (h3 (fun n w => (o n).sgn w
      (((P n).problem (C n)).linearization w)) (.of_forall fun n w hw w' hw' => (ho n).sgn_eq
        (hX.hasRegularEnds n).isCondition ⟨⟨hw.1.isField, hw.1.equation_eq_zero, rfl⟩,
          (hV' (fun _ => rfl) fun _ => rfl).subset hw.2.1⟩
            ⟨⟨hw'.1.isField, hw'.1.equation_eq_zero, rfl⟩,
              (hV' (fun _ => rfl) fun _ => rfl).subset hw'.2.1⟩)).mono fun n hn =>
              (congrArg (fun V => ((P n).problem (C n)).count {w | w.2 ∈ V ∧ w.1 ∈ U' ×ˢ U''} _)
                (hV' (fun _ => rfl) fun _ => rfl).symm).trans hn⟩

/-- **The number of monopoles on long necks** at an end. -/
theorem IsStretching.eventually_number_eq_attached (hE : finrank ℝ E = 4)
    (hX : IsStretching atTop X W' (D.attached hδ) W P P' Q C C' C'')
    (h' : P'.IsRegularOver W' C' U' 0) (h'' : Q.IsRegularOver (D.attached hδ) C'' U'' 0)
    (ho : ∀ n x, (o n x).IsInvariant) (ho' : ∀ x, (o' x).IsInvariant)
    (ho'' : ∀ x, (o'' x).IsInvariant)
    (hχ : ∀ (l : Λ) (l' : Λ') (B : ∀ k, (Sum.elim (fun _ : Unit => D) N k).Monopole)
      (B' : ∀ k, (Sum.elim (fun _ : Unit => D) (fun _ : Unit => D) k).Monopole),
      (∀ k, B (.inl k) = B' (.inl k)) → (∀ k, (B (.inr k)).toClass = c k) →
      (∀ k, (B' (.inr k)).toClass = c' k) → ∃ U₁ ∈ 𝓝 l, ∃ U₂ ∈ 𝓝 l', ∃ χ',
        Orientation.IsGlued atTop (fun n => (X n).pieces PairSpace
          (SpincBundle.isIdentification_pairs (hX.isNeckOf n).isIdentification_plus_left)
          (SpincBundle.isIdentification_pairs (hX.isNeckOf n).isIdentification_plus_right)) χ'
          (fun n => (W n).nearSigns (o n) (U₁ ×ˢ U₂)
            (Sum.rec (motive := fun k => (Sum.elim N (fun _ => D) k).Monopole)
              (fun k => B (.inr k)) fun k => B' (.inr k)))
          (W'.nearSigns o' U₁ B) ((D.attached hδ).nearSigns o'' U₂ B') ∧
        ∀ n z z', (P'.problem C').IsSolution z.1 → (P'.problem C').IsRegular z.1 →
          (Q.problem C'').IsSolution z'.1 → (Q.problem C'').IsRegular z'.1 →
            χ' n z z' = χ fun k => (B (.inl k)).toClass) :
    ∀ᶠ n in atTop, ((P n).problem (C n)).number
      {w | w.2 ∈ withLimits (W n).toEnd (Sum.rec c c') ∧ w.1 ∈ U' ×ˢ U''} (o n (Sum.rec c c')).sgn =
        gluedSign Λ Λ' Φ Φ' * ∑ᶠ t, χ t * ((P'.problem C').number
          {z | z.2 ∈ withLimits W'.toEnd (Sum.rec t c) ∧ z.1 ∈ U'} (o' (Sum.rec t c)).sgn *
            (Q.problem C'').number {z | z.2 ∈ withLimits (D.attached hδ).toEnd (Sum.rec t c') ∧
              z.1 ∈ U''} (o'' (Sum.rec t c')).sgn) := by
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  have : CompleteSpace Λ' := FiniteDimensional.complete ℝ Λ'
  have : CompleteSpace Φ := FiniteDimensional.complete ℝ Φ
  have : CompleteSpace Φ' := FiniteDimensional.complete ℝ Φ'
  have hE' : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  obtain ⟨m, z, t, hz, hzt, hsum⟩ := extendsGauge_attached.exists_isPairSystem (c := c) (c' := c')
    h' h'' (fun _ => h'.isCounted hE (ho' _)) fun _ => h''.isCounted hE' (ho'' _)
  obtain ⟨y, hyz, hy, hcount⟩ := exists_solutions_attached hE hX h' h'' hz (fun _ => rfl)
    fun n => ho n _
  have h1 (j : Fin m) := by
    have hj := hz.isZeroPair j
    have hr := h'.isRegular hj.left hj.exists_mem_withLimits.1 hj.hasDimension_left hj.mem_left
    have hr' := h''.isRegular hj.right hj.exists_mem_withLimits.2 hj.hasDimension_right
      hj.mem_right
    exact hX.eventually_sgn_eq_of_isMatched hj.toIsMatched hr hr' (hzt j).1 (hzt j).2 (o := o)
      (χ := fun _ => χ (t j)) (fun B B' h1 h2 h3 h4 => by
        obtain ⟨U₁, hU₁, U₂, hU₂, χ', h5, h6⟩ := hχ (z j).1.1 (z j).2.1 B B' h1 h3 h4
        exact ⟨U₁, hU₁, U₂, hU₂, χ', h5, fun n h h' => (h6 n ⟨(z j).1, h⟩ ⟨(z j).2, h'⟩ hj.left hr
          hj.right hr').trans (congrArg χ (funext h2))⟩)
      (hy.mono fun n hn => ⟨(hn j).1.1.1, (hn j).1.2, (hn j).2⟩) (hyz j)
  filter_upwards [hcount, eventually_all.2 h1] with n h2 h3
  refine h2.trans ((Finset.sum_congr rfl fun j _ => h3 j).trans ?_)
  rw [← Finset.mul_sum, hsum χ]
  rfl

end FurtherProofs.MonopoleKnot

/-
The monopoles in a region on four-manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Restricted
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Conditions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.UnionFormula

/-!
# Monopoles in a region on long necks

On longer and longer necks the monopoles of dimension zero correspond to pairs of monopoles on the
halves.  A region of monopoles is given by a condition on the first half.  If none of the pairs lies
on its border, then the monopoles in the region are those whose pairs have their first member in the
region, and no monopole lies on its border.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretching.eventually_condition_ne_zero`: the border.
* `FurtherProofs.MonopoleKnot.IsStretching.eventually_number_eq_of_condition`: the number of
  monopoles in the region.
-/

open scoped ContDiff
open Set Filter Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsStretching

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
  {C'' : Λ' → (R → PairSpace) → Φ'} {U' : Set Λ} {U'' : Set Λ'}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass} {γ : Type*} [Fintype γ]
  {z : γ → (Λ × (L → PairSpace)) × (Λ' × (R → PairSpace))} {V : ∀ n, Set (M n → PairSpace)}
  (hV : ∀ n, V n = withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k)
  (hE : finrank ℝ E = 4) (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
  (h' : P'.IsRegularOver W' C' U' 0) (h'' : P''.IsRegularOver W'' C'' U'' 0)
  (hz : IsPairSystem W' W'' (P'.problem C') (P''.problem C'') U' U'' c c' z)
  {e : (L → PairSpace) → ℝ} (he : S'.theory.IsCondition fun _ : Unit => e)
  (h0 : ∀ j, e (z j).1.2 ≠ 0) {b : ∀ n, (M n → PairSpace) → ℝ}
  (hb : ∀ n, (S n).theory.IsCondition fun _ : Unit => b n) {R₀ : ℝ}
  (hbe : ∀ n v u, (S n).theory.IsField v → S'.theory.IsField u →
    (∀ x, s x < R₀ → v ((X n).left x) = u x) → b n v = e u)
include hV hE hX h' h'' hz he h0 hb hbe

/-- **Regular monopoles on long necks** do not lie on the border of the region `b n < 0`, if `b n`
is the condition `e` on the first half. -/
theorem eventually_condition_ne_zero : ∀ᶠ n in atTop,
    ∀ w ∈ ((P n).problem (C n)).solutions {w | w.2 ∈ V n ∧ w.1 ∈ U' ×ˢ U''},
      ((P n).problem (C n)).IsRegular w → b n w.2 ≠ 0 := by
  classical
  obtain rfl : V = fun n => withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k := funext hV
  obtain ⟨y, hyz, hy, hcount⟩ := hX.exists_solutions hE h' h'' hz
  have h1 (j : γ) := (tendsto_condition hX.tendsto
    (fun n => SpincBundle.isIdentification_pairs (hX.isNeckOf n).isIdentification_plus_left) he
    hbe (hz.isZeroPair j).left.isField (hy.mono fun n hn => (hn j).1.1.isField)
    fun e he => (hyz j e he).mono fun n hn => hn.2).eventually_ne (h0 j)
  have hr (n : ℕ) {K : Set ((Λ × Λ') × (M n → PairSpace))} :
      ∀ w ∈ ((P n).problem (C n)).solutions K, ∀ w' ∈ ((P n).problem (C n)).solutions K,
        w.1 = w'.1 → IsGaugeEquivalent (T n) w.2 w'.2 →
          ((P n).problem (C n)).IsRegular w → ((P n).problem (C n)).IsRegular w' := by
    rintro ⟨l, v⟩ hv ⟨_, v'⟩ hv' rfl h h1
    exact ((P n).isGaugeInvariant_problem (hX.hasRegularEnds n).isCondition).isRegular
      hv.1.isField hv'.1.isField h h1
  -- the number of solutions equivalent to one on the border
  let q (n : ℕ) (w : (Λ × Λ') × (M n → PairSpace)) : Prop := w ∈ ((P n).problem (C n)).solutions
    {w | w.2 ∈ withLimits (W n).toEnd (fun | .inl k => c k | .inr k => c' k) ∧
      w.1 ∈ U' ×ˢ U''} ∧ ((P n).problem (C n)).IsRegular w ∧ b n w.2 = 0
  let w (n : ℕ) := Classical.epsilon (q n)
  filter_upwards [hcount (fun n u =>
    if u.1 = (w n).1 ∧ IsGaugeEquivalent (T n) u.2 (w n).2 then 1 else 0) (.of_forall
      fun n v hv v' hv' h h' hvr => ⟨hr n v hv v' hv' h h' hvr, if_congr (and_congr (by rw [h])
        ⟨(equivalence_isGaugeEquivalent _).trans ((equivalence_isGaugeEquivalent _).symm h'),
          (equivalence_isGaugeEquivalent _).trans h'⟩) rfl rfl⟩),
    hy, eventually_all.2 h1] with n h2 h3 h4 u hu hur hub
  have h5 : q n (w n) := Classical.epsilon_spec ⟨u, hu, hur, hub⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h2.symm.trans (Problem.count_eq_one (hr n) h5.1 h5.2.1)).trans_ne one_ne_zero)
  obtain ⟨-, h6⟩ := of_not_not fun h => hj (if_neg h)
  exact h4 j (((hb n).eq_of_isGaugeEquivalent () (h3 j).1.1.isField h6).trans h5.2.2)

variable {o : ∀ n, (P n).Signs (V n)} (ho : ∀ n, (o n).IsInvariant) {a : γ → ℤ}
  (ha : ∀ j (y : ∀ n, (Λ × Λ') × (M n → PairSpace)), (∀ᶠ n in atTop,
    y n ∈ ((P n).problem (C n)).solutions {w | w.2 ∈ V n} ∧
      ((P n).problem (C n)).IsRegular (y n) ∧ (S n).pairs.IsBounded (y n).2) →
    (∀ e > 0, ∀ᶠ n in atTop, (S n).IsWithin e (y n).2 ((X n).glue (z j).1.2 (z j).2.2)) →
      ∀ᶠ n in atTop, (o n).sgn (y n) (((P n).problem (C n)).linearization (y n)) = a j)
include ho ha

/-- **The number of monopoles in a region on long necks** is a sum over the pairs of monopoles on
the halves of which the first is in the region. -/
theorem eventually_number_eq_of_condition : ∀ᶠ n in atTop,
    ((P n).problem (C n)).number {w | (w.2 ∈ V n ∧ w.1 ∈ U' ×ˢ U'') ∧ b n w.2 < 0} (o n).sgn =
      ∑ j, if e (z j).1.2 < 0 then a j else 0 := by
  classical
  obtain rfl : V = fun n => withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k := funext hV
  obtain ⟨y, hyz, hy, hcount⟩ := hX.exists_solutions hE h' h'' hz
  have h1 (j : γ) : ∀ᶠ n in atTop, (b n (y j n).2 < 0 ↔ e (z j).1.2 < 0) := by
    have h1 := tendsto_condition hX.tendsto
      (fun n => SpincBundle.isIdentification_pairs (hX.isNeckOf n).isIdentification_plus_left) he
      hbe (hz.isZeroPair j).left.isField (hy.mono fun n hn => (hn j).1.1.isField)
      fun e he => (hyz j e he).mono fun n hn => hn.2
    rcases (h0 j).lt_or_gt with h | h
    · exact (h1.eventually_lt_const h).mono fun n hn => iff_of_true hn h
    · exact (h1.eventually_const_lt h).mono fun n hn => iff_of_false hn.not_gt h.not_gt
  have hs (n : ℕ) {w : (Λ × Λ') × (M n → PairSpace)} (hw : w ∈ ((P n).problem (C n)).solutions
      {w | w.2 ∈ withLimits (W n).toEnd (fun | .inl k => c k | .inr k => c' k) ∧
        w.1 ∈ U' ×ˢ U''}) := (⟨⟨hw.1.isField, hw.1.equation_eq_zero, rfl⟩, hw.2.1⟩ : w ∈
      (P n).solutions (withLimits (W n).toEnd fun | .inl k => c k | .inr k => c' k))
  have h2 (n : ℕ) := fun w hw w' hw' => (ho n).sgn_eq (hX.hasRegularEnds n).isCondition
    (hs n (w := w) hw) (hs n (w := w') hw')
  have h3 (n : ℕ) {u v : M n → PairSpace} (hu : (S n).theory.IsField u)
      (h : IsGaugeEquivalent (T n) u v) : b n u < 0 ↔ b n v < 0 := by
    rw [(hb n).eq_of_isGaugeEquivalent () hu h]
  filter_upwards [hcount (fun n w => if b n w.2 < 0 then
      (o n).sgn w (((P n).problem (C n)).linearization w) else 0) (.of_forall
        fun n v hv v' hv' h h' hvr => (h2 n v hv v' hv' h h' hvr).imp id fun h4 =>
          if_congr (h3 n hv.1.isField h') h4 rfl), eventually_all.2 h1, eventually_all.2 fun j =>
    ha j (y j) (hy.mono fun n hn => ⟨⟨(hn j).1.1, (hn j).1.2.1⟩, (hn j).2⟩)
      fun e he => (hyz j e he).mono fun n hn => hn.2] with n h4 h5 h6
  refine (Problem.count_sep (h2 n) fun v hv v' _ _ h => (h3 n hv.1.isField h).1).trans
    (h4.trans (Finset.sum_congr rfl fun j _ => if_congr (h5 j) (h6 j) rfl))

end FurtherProofs.MonopoleKnot.IsStretching

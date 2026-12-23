/-
Monopole equations on four-manifolds with longer and longer necks, joined from equations on their
halves.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedFamily

/-!
# Equations on longer and longer necks

Let the halves of four-manifolds with longer and longer necks have metrics and perturbations, which
are standard from some time on.  They are parts of metrics and perturbations on the whole manifolds.

## Main results

* `FurtherProofs.InstantonKnot.IsEndTime.neg`: the time on some of the ends is negative at first.
* `FurtherProofs.MonopoleKnot.exists_isStretching`: the equations on the whole manifolds.
-/

open scoped ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

open PropertyP (lateTime lateTime_of_nonpos lateTime_of_ge hasDerivAt_lateTime)

/-- The time on an end is negative at first. -/
theorem PropertyP.lateTime_neg {t : ℝ} (ht : t < 2) : lateTime t < 0 := by
  rcases le_total t 0 with h | h
  · rw [lateTime_of_nonpos h]
    exact neg_one_lt_zero
  · have h1 : StrictMonoOn lateTime (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        PropertyP.contDiff_lateTime.continuous.continuousOn fun t ht => ?_
      rw [interior_Ici, mem_Ioi] at ht
      rw [(hasDerivAt_lateTime t).deriv]
      exact Real.smoothTransition.pos_of_pos (half_pos ht)
    exact (h1 h (mem_Ici.2 zero_le_two) ht).trans_eq (by rw [lateTime_of_ge le_rfl, sub_self])

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ K : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- The time on some of the ends is negative at first. -/
theorem IsEndTime.neg {s : M → ℝ} {f : K → κ} (hs : IsEndTime (fun k => Φ (f k)) s)
    (h : IsEndSystem τ Φ) {x : M} (hx : τ x < 3) : s x < 0 := by
  by_cases hx' : x ∈ ⋃ k, (Φ (f k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
    have h1 := (Φ (f k)).map.map_target hk
    have h2 := hs.apply_map k _ h1
    have h3 := h.apply_map (f k) _ h1
    rw [(Φ (f k)).map.right_inv hk] at h2 h3
    exact h2.trans_lt (PropertyP.lateTime_neg (by linarith))
  · exact (hs.eq_neg_one x hx').trans_lt (by norm_num)

end InstantonKnot

namespace MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, T2Space (M n)] {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {X : ∀ n : ℕ, LongNeck T' s T'' s' (T n) (n + 1)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P' : S'.Family Unit}
  {P'' : S''.Family Unit}

/-- **Families on both halves** are joined on longer and longer necks.  On the left halves only
their own perturbations of slices act. -/
theorem exists_isStretching (hX : ∀ n, IsNeckOf (X n) (S n) W' W'')
    (hW : ∀ n, HasOuterEnds (X n) W' W'' (W n)) (h' : P'.IsOver W') (h'' : P''.IsOver W'')
    (hc' : ∀ x ∈ P'.core, W'.time x < 3) (hc'' : ∀ x ∈ P''.core, W''.time x < 3)
    (hA : (∀ k k', ε k = ε k') ∨ ∀ k, (N k).allowed = univ)
    (hA' : ∀ n (P : (S n).Family (Unit × Unit)), P.KeepsAllowed (W n))
    (hP' : P'.HasRegularEnds W' fun _ _ => ()) (hP'' : P''.HasRegularEnds W'' fun _ _ => ())
    (hM : ∀ n t (U : Set (M n)), IsClopen U → U.Nonempty → ∃ x ∈ U, t < (W n).time x) :
    ∃ P : ∀ n, (S n).Family (Unit × Unit), (∀ n, (P n).IsOver (W n)) ∧
      (∀ (n : ℕ) m x, s x < 2 * (n + 1) → (X n).left x ∈ ((P n).neckTerm m).support →
        ∃ m', x ∈ (P'.neckTerm m').support) ∧
      IsStretching atTop X W' W'' W P P' P'' (fun _ _ _ => ((), ())) (fun _ _ => ())
        fun _ _ => () := by
  choose P hP h1 h2 h3 using fun n => (hX n).exists_isOver (hW n) h' h'' le_rfl
    (fun x hx => IsEndTime.neg (f := Sum.inl) (hX n).isEndTime_left W'.isEndSystem (hc' x hx))
    fun x hx => IsEndTime.neg (f := Sum.inl) (hX n).isEndTime_right W''.isEndSystem (hc'' x hx)
  exact ⟨P, hP, h3, tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds, hX, hW, fun n =>
    (hP n).hasRegularEnds (Sum.rec (fun k => hP'.isRegular (.inr k)) fun k =>
      hP''.isRegular (.inr k)) (hA' n (P n)) (hM n)
        ((S n).theory.isCondition_of_contDiff contDiff_const), hP', hP'', hA, 0,
          fun n => ⟨h1 n, h2 n, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩

end MonopoleKnot

end FurtherProofs

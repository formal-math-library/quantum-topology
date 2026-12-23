/-
Pairs glued over a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family

/-!
# Glued pairs

Over a four-manifold with a long neck two pairs over the halves are glued to one pair.

## Main result

* `FurtherProofs.MonopoleKnot.IsNeckOf.isAsymptotic_glue`: glued pairs have the limits of the
  pairs on the halves.
-/

open scoped ContDiff
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The glued section on the left of the neck. -/
theorem glue_left (a : L → V) (b : R → V) {x : L} (hx : s x ≤ r / 2) :
    X.glue a b (X.left x) = a x := by
  have h0 := X.pos
  have h1 : s x < 2 * r := by linarith
  have h2 : x ∈ X.left.source := X.isNeckHalf_left.source_eq ▸ h1
  rw [X.glue_eq a b (by rw [X.isNeckHalf_left.apply_eq x h1]; linarith), X.left.left_inv h2]

/-- The glued section on the right of the neck. -/
theorem glue_right (a : L → V) (b : R → V) {x : R} (hx : s' x ≤ r / 2) :
    X.glue a b (X.right x) = b x :=
  (congrFun (X.swap_glue a b) _).symm.trans (X.swap.glue_left b a hx)

end FurtherProofs.InstantonKnot.LongNeck

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
  {a : L → PairSpace} {b : R → PairSpace}

/-- Fields which agree on a half cylinder have the same limit there. -/
private theorem asymptotic_congr {D : SliceDatum} {u v : ℝ × D.Slice → PairSpace} {σ : ℝ}
    (hσ : σ * σ = 1) (h : ∀ p, 0 < σ * p.1 → u p = v p) {x : MonopoleFloer.Field D.Slice} {ρ δ : ℝ}
    (h1 : ∀ t, ρ < σ * t → (D.pathEquiv.symm v).1 t = 0)
    (h2 : ∀ k, ∃ C, ∀ s > ρ, pathNormNat D.frame k
      (fun t => (D.pathEquiv.symm v).2 (σ * (s + t)) - x) ≤ C * Real.exp (-δ * s)) :
    (∀ t, max ρ 0 < σ * t → (D.pathEquiv.symm u).1 t = 0) ∧ ∀ k, ∃ C, ∀ s > max ρ 0,
      pathNormNat D.frame k (fun t => (D.pathEquiv.symm u).2 (σ * (s + t)) - x) ≤
        C * Real.exp (-δ * s) := by
  have h3 {t : ℝ} (ht : 0 < σ * t) : (D.pathEquiv.symm u).1 t = (D.pathEquiv.symm v).1 t ∧
      (D.pathEquiv.symm u).2 t = (D.pathEquiv.symm v).2 t := by
    have h4 (v : ℝ × D.Slice → PairSpace) : D.pathEquiv (fun _ => (D.pathEquiv.symm v).1 t,
        fun _ => (D.pathEquiv.symm v).2 t) = fun p => v (t, p.2) :=
      funext fun p => congrFun (D.pathEquiv.apply_symm_apply v) (t, p.2)
    have h5 := D.pathEquiv.injective
      ((h4 u).trans ((funext fun p : ℝ × D.Slice => h (t, p.2) ht).trans (h4 v).symm))
    exact ⟨congrFun (congrArg Prod.fst h5) 0, congrFun (congrArg Prod.snd h5) 0⟩
  refine ⟨fun t ht => ?_, fun k => ?_⟩
  · obtain ⟨h4, h5⟩ := max_lt_iff.1 ht
    rw [(h3 h5).1, h1 t h4]
  · obtain ⟨C, hC⟩ := h2 k
    refine ⟨C, fun s hs => (pathNormNat_congr k fun t ht => ?_).trans_le
      (hC s ((le_max_left _ _).trans_lt hs))⟩
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
    filter_upwards [lt_mem_nhds (show -s < t by linarith [ht.1])] with q hq
    rw [(h3 (by rw [← mul_assoc, hσ, one_mul]; linarith)).2]

/-- On the other ends the time is constant. -/
private theorem time_eq (h : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (k : κ)
    {p : ℝ × (N₁ k).Slice} (hp : p ∈ (W'.map (.inr k)).source) : s (W'.map (.inr k) p) = -1 := by
  refine h.eq_neg_one _ fun h1 => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  exact (W'.isEndSystem.disjoint (i := .inl i) (j := .inr k) Sum.inl_ne_inr).le_bot
    ⟨hi, (W'.map (.inr k)).map_source hp⟩

/-- **Glued pairs have the limits of the pairs on the halves.** -/
theorem IsNeckOf.isAsymptotic_glue (hX : IsNeckOf X S W' W'') (hO : HasOuterEnds X W' W'' W)
    {x x' : ∀ k, MonopoleFloer.Field (N k).Slice} {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice}
    {z : ∀ k, MonopoleFloer.Field (N₂ k).Slice}
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x' k | .inr k => z k) :
    SpincBundle.IsAsymptotic W.toEnd (X.glue a b) fun | .inl k => y k | .inr k => z k := by
  have h0 := X.pos
  refine ⟨X.isSmooth_glue (SpincBundle.isIdentification_pairs hX.isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs hX.isIdentification_plus_right) ha.1 hb.1, ?_⟩
  rintro (k | k)
  · have h1 (p : ℝ × (N₁ k).Slice) (hp : 0 < ε₁ k * p.1) :
        X.glue a b (W.map (.inl k) p) = a (W'.map (.inr k) p) := by
      rw [hO.apply_left k p ((W.mem_source_map (.inl k) p).2 hp), X.glue_left a b]
      rw [time_eq hX.isEndTime_left k ((W'.mem_source_map (.inr k) p).2 hp)]
      linarith
    obtain ⟨ρ, δ, hδ, h⟩ := ha.2 (.inr k)
    obtain ⟨h2, h3⟩ := asymptotic_congr (D := N₁ k) (W.sign_mul_self (.inl k)) h1 h.time_eq_zero
      h.pathNorm_le
    exact ⟨_, δ, hδ, h2, h3⟩
  · have h1 (p : ℝ × (N₂ k).Slice) (hp : 0 < ε₂ k * p.1) :
        X.glue a b (W.map (.inr k) p) = b (W''.map (.inr k) p) := by
      rw [hO.apply_right k p ((W.mem_source_map (.inr k) p).2 hp), X.glue_right a b]
      rw [time_eq hX.isEndTime_right k ((W''.mem_source_map (.inr k) p).2 hp)]
      linarith
    obtain ⟨ρ, δ, hδ, h⟩ := hb.2 (.inr k)
    obtain ⟨h2, h3⟩ := asymptotic_congr (D := N₂ k) (W.sign_mul_self (.inr k)) h1 h.time_eq_zero
      h.pathNorm_le
    exact ⟨_, δ, hδ, h2, h3⟩

end FurtherProofs.MonopoleKnot

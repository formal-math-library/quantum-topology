/-
The dimension of the limits of monopoles on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Phases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Neck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckPieces

/-!
# The dimension of limits on long necks

Solutions of one dimension on longer and longer necks tend to solutions on both halves.  Each
trajectory which is lost in a neck or at an end lowers the sum of the dimensions on the halves at
least by one.  So solutions of dimension zero lose nothing, if the solutions on the halves have no
negative dimension.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretchedLimit.exists_hasDimension`: the dimensions.
* `FurtherProofs.MonopoleKnot.IsMatched.exists_mem_withLimits`: the limits of matched solutions.
* `FurtherProofs.MonopoleKnot.IsStretchedLimit.isMatched_of_le`: solutions which lose nothing.
* `FurtherProofs.MonopoleKnot.IsStretchedLimit.isMatched`: solutions of dimension zero.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.End.IsBrokenLimit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {e : S.End}
  {t₀ : ℝ} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} {m : ℕ}
  {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
  {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}

/-- **The limits of the members of the sequence** are transforms of the last pair, and in the end
the flows to them are the same. -/
private theorem exists_limits (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
    (he : e.datum.IsRegular) : ∀ᶠ n in atTop, ∃ y,
      IsStationary e.datum.isLocalFrameOn e.datum.field e.datum.perturbation y ∧
      TendsToField e.datum.frame atTop (z n) y ∧ (∃ g ∈ gaugeGroup e.datum.Slice,
        gaugeField e.datum.isLocalFrameOn e.datum.field g y = x (Fin.last _)) ∧
      e.flow (x 1) y = e.flow (x 1) (x (Fin.last _)) := by
  obtain ⟨y, hy, hzy, hyx⟩ := h.exists_tendsto_limits he
  have hx := h.isSmoothField (Fin.last _)
  obtain ⟨-, h1⟩ := he.isMorse.exists_gaugeField_eq_of_tendsto e.datum.contMDiff_field
    e.datum.field_ne_zero e.datum.isTame hy (fun _ => mem_univ _) hx hyx
  obtain ⟨ε, hε, h2⟩ := SliceDatum.exists_abs_functional_sub_le_of_near hx (pow_pos Real.pi_pos 2)
  filter_upwards [hzy, h1, (hyx 3).eventually_le_const hε] with n hn ⟨g, hg, hgx⟩ h3
  refine ⟨y n, hy n, hn, ⟨g, hg, hgx⟩, ?_⟩
  have h4 := e.flow_gaugeField hg (hy n).smooth
  have h5 := h2 _ (hy n).smooth h3
  rw [hgx] at h4
  have h6 : |(e.flow (y n) (x (Fin.last _)) : ℝ)| < 1 := by
    have h6 := congrArg (|·|) h4
    have h7 : |e.sign| = 1 := by
      rcases mul_self_eq_one_iff.1 e.sign_mul_self with h7 | h7 <;> simp [h7]
    rw [abs_sub_comm] at h5
    simp only [abs_mul, h7, one_mul, abs_of_pos (pow_pos Real.pi_pos 2), Nat.abs_ofNat] at h6
    nlinarith [pow_pos Real.pi_pos 2]
  have h7 : e.flow (y n) (x (Fin.last _)) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [← flow_add (h.isSmoothField 1) (hy n).smooth hx, h7, add_zero]

end SpincBundle.End.IsBrokenLimit

section Outer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {u : ∀ n, M n → PairSpace} {t₀ : ℝ}
  {a : L → PairSpace} {j : κ → ℕ}

/-- **The outer ends of the left half.**  In the end the limits of the members of the sequence are
transforms of the last pairs, and the flows to them are the same. -/
private theorem eventually_outer (hW : ∀ n, HasOuterEnds (X n) W' W'' (W n)) (ht₀ : 0 < t₀)
    (hN : ∀ k, (N₁ k).IsRegular) [Finite κ]
    {z : ∀ k, ℕ → ℝ → MonopoleFloer.Field (N₁ k).Slice} {τ : ∀ k, Fin (j k + 1) → ℕ → ℝ}
    {w : ∀ k, Fin (j k + 1) → ℝ → MonopoleFloer.Field (N₁ k).Slice}
    {x : ∀ k, Fin (j k + 2) → MonopoleFloer.Field (N₁ k).Slice}
    (h : ∀ k, (W'.toEnd (.inr k)).IsBrokenLimit t₀ (fun _ => ⊤) (fun n => u n ∘ (X n).left) (z k)
      (τ k) (w k) (x k)) :
    ∀ᶠ n in atTop, ∃ y : ∀ k, MonopoleFloer.Field (N₁ k).Slice, ∀ k, IsSmoothField (y k) ∧
      (∃ δ > 0, ((W n).toEnd (.inl k)).IsAsymptotic (u n) (y k) t₀ δ) ∧
      (∃ g ∈ gaugeGroup (N₁ k).Slice,
        gaugeField (N₁ k).isLocalFrameOn (N₁ k).field g (y k) = x k (Fin.last _)) ∧
      (W'.toEnd (.inr k)).flow (x k 1) (y k) =
        (W'.toEnd (.inr k)).flow (x k 1) (x k (Fin.last _)) := by
  filter_upwards [eventually_all.2 fun k => (h k).exists_limits (hN k)] with n hn
  choose y hy hzy hyx hxy using hn
  refine ⟨y, fun k => ⟨(hy k).smooth, SpincBundle.End.exists_isAsymptotic
    (e := (W n).toEnd (.inl k)) (hN k) (b := t₀) (c := 0) ((h k).isSmoothFamily_path n)
      ⟨((h k).isFlowOn n).1, fun t ht => ((h k).isFlowOn n).2 t ⟨ht, le_top⟩⟩ (hy k) (hzy k)
        fun t ht => ?_, hyx k, hxy k⟩⟩
  have h1 := ((W n).toEnd (.inl k)).time_slice_eq (u := u n) (t := ε₁ k * t)
    (c := fun _ => (W'.toEnd (.inr k)).time (u n ∘ (X n).left) (ε₁ k * t))
    (z := fun _ => (W'.toEnd (.inr k)).slice (u n ∘ (X n).left) (ε₁ k * t)) fun q => by
      have h2 : ε₁ k * (ε₁ k * t) = t := by
        rw [← mul_assoc]
        exact (congrArg (· * t) (W'.sign_mul_self (.inr k))).trans (one_mul t)
      exact (congrArg (u n) ((hW n).apply_left k (ε₁ k * t, q) (((W n).mem_source_map _ _).2
        ((ht₀.trans_le ht).trans_eq h2.symm)))).trans
          ((W'.toEnd (.inr k)).toPath_time_slice (u n ∘ (X n).left) (ε₁ k * t, q)).symm
  exact ⟨h1.1.trans ((h k).time_eq_zero n t ht le_top),
    h1.2.trans (((h k).slice_eq n t ht le_top).trans (congrArg (z k n) (sub_zero t).symm))⟩

variable {b : R → PairSpace} {m : K → ℕ} {j' : κ' → ℕ}

/-- **Members of the sequence** are bounded in the end. -/
theorem IsStretchedLimit.eventually_isField [Finite κ] [Finite κ']
    (h : IsStretchedLimit X W' W'' t₀ u a b m j j') (hW : ∀ n, HasOuterEnds (X n) W' W'' (W n))
    (hN₁ : ∀ k, (N₁ k).IsRegular) (hN₂ : ∀ k, (N₂ k).IsRegular)
    (hu : ∀ n, (S n).pairs.IsSmooth (u n)) : ∀ᶠ n in atTop, (S n).theory.IsField (u n) := by
  choose _ _ _ _ h₁ using h.end_left
  choose _ _ _ _ h₂ using h.end_right
  filter_upwards [eventually_outer hW h.pos hN₁ h₁,
    eventually_outer (fun n => (hW n).swap) h.pos hN₂ h₂] with n ⟨p, hp⟩ ⟨q, hq⟩
  exact ⟨hu n, SpincBundle.exists_norm_le_of_isAsymptotic (Φ := (W n).toEnd)
    (x := fun | .inl k => p k | .inr k => q k) (W n).isEndSystem (hu n) (fun
      | .inl k => (hp k).1
      | .inr k => (hq k).1) fun
      | .inl k => ⟨t₀, (hp k).2.1⟩
      | .inr k => ⟨t₀, (hq k).2.1⟩⟩

end Outer

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ]
  {P : S.Family Λ} {C : Λ → (M → PairSpace) → Ψ}

/-- There are fields with other limits, and the dimension changes by the flows. -/
private theorem exists_hasDimension_flow (hP : P.HasRegularEnds W C) {a : M → PairSpace}
    {x x' : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, (N k).IsNondegenerate (x k))
    (hx' : ∀ k, (N k).IsNondegenerate (x' k)) (ha : SpincBundle.IsAsymptotic W.toEnd a x) (l : Λ) :
    ∃ (d : ℤ) (v : M → PairSpace), SpincBundle.IsAsymptotic W.toEnd v x' ∧
      (P.problem C).HasDimension (l, a) (d + finrank ℝ Λ - finrank ℝ Ψ) ∧
      (P.problem C).HasDimension (l, v)
        (d + ∑ k, (W.toEnd k).flow (x k) (x' k) + finrank ℝ Λ - finrank ℝ Ψ) := by
  have e : IsEndSystem W.time fun k => (W.toEnd k).toMetricEnd := W.isEndSystem
  have hA := hP.hasEnds.isAdapted
  obtain ⟨d, hd⟩ := SpincBundle.Family.exists_hasDimension (l := l) e (fun k => (hx k).1)
    (fun k => (hx k).2) hA (hP.posDef l) hP.isCondition ha.1 ha.2
  obtain ⟨v, R, hv, hvx⟩ := S.exists_isSmooth_eq e fun k => (hx' k).1.smooth
  have hv' : SpincBundle.IsAsymptotic W.toEnd v x' :=
    ⟨hv, fun k => ⟨R, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hvx k) 1⟩⟩
  have hd' : (P.problem C).HasDimension (l, a)
      (d - finrank ℝ Λ + finrank ℝ Ψ + finrank ℝ Λ - finrank ℝ Ψ) := by
    convert hd using 1
    ring
  exact ⟨_, v, hv', hd', SpincBundle.Family.hasDimension_add_flow e hA (hP.posDef l) hA
    (hP.posDef l) hP.isCondition hx hx' ha hv' hd'⟩

end Half

section Dimension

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
  {C'' : Λ' → (R → PairSpace) → Φ'} {u : ∀ n, M n → PairSpace} {t₀ : ℝ} {a : L → PairSpace}
  {b : R → PairSpace} {j : K → ℕ} {j₁ : κ → ℕ} {j₂ : κ' → ℕ}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass}

/-- **The dimensions of the limits.**  Each lost trajectory lowers their sum at least by one. -/
theorem IsStretchedLimit.exists_hasDimension
    (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h : IsStretchedLimit X W' W'' t₀ u a b j j₁ j₂) {d : ℤ}
    (hu : ∃ᶠ n in atTop, ∃ l, (l, u n) ∈ ((P n).problem (C n)).solutions ((W n).ofDimension
      ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d)) {l : Λ × Λ'}
    (ha : (P'.problem C').IsSolution (l.1, a)) (hb : (P''.problem C'').IsSolution (l.2, b)) :
    ∃ (x x' : ∀ k, MonopoleFloer.Field (N k).Slice) (y : ∀ k, MonopoleFloer.Field (N₁ k).Slice)
      (y' : ∀ k, MonopoleFloer.Field (N₂ k).Slice) (d' d'' : ℤ),
      (∀ k, (N k).IsGenerator (x k) ∧ (N k).IsGenerator (x' k) ∧ (j k = 0 → x k = x' k)) ∧
      (∀ k, (N₁ k).IsGenerator (y k) ∧ (j₁ k = 0 → (c k).IsRepresentedBy (y k))) ∧
      (∀ k, (N₂ k).IsGenerator (y' k) ∧ (j₂ k = 0 → (c' k).IsRepresentedBy (y' k))) ∧
      SpincBundle.IsAsymptotic W'.toEnd a (fun | .inl k => x k | .inr k => y k) ∧
      SpincBundle.IsAsymptotic W''.toEnd b (fun | .inl k => x' k | .inr k => y' k) ∧
      (P'.problem C').HasDimension (l.1, a) d' ∧ (P''.problem C'').HasDimension (l.2, b) d'' ∧
      d' + d'' + ∑ k, (j k : ℤ) + ∑ k, (j₁ k : ℤ) + ∑ k, (j₂ k : ℤ) ≤ d := by
  have hta := tendsto_apply_of_convergesSmoothly h.left
  have htb := tendsto_apply_of_convergesSmoothly h.right
  have hN (k) : (N k).IsRegular := hX.hasRegularEnds_left.isRegular (.inl k)
  have hN₁ (k) : (N₁ k).IsRegular := hX.hasRegularEnds_left.isRegular (.inr k)
  have hN₂ (k) : (N₂ k).IsRegular := hX.hasRegularEnds_right.isRegular (.inr k)
  have hε (k) : ε' k = -ε k := (hX.isNeckOf 0).sign_eq k
  -- the limits on the halves
  choose z τ w x hk using h.neck
  have hk' (k) := (hk k).swap (hε k)
  choose _ _ _ y hy using h.end_left
  choose _ _ _ y' hy' using h.end_right
  have ha' : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k 1 | .inr k => y k 1 :=
    ⟨h.isSmooth_left, fun
      | .inl k => ⟨t₀, (hk k).exists_isAsymptotic (hN k) hX.tendsto hta⟩
      | .inr k => ⟨t₀, (hy k).exists_isAsymptotic hta (hN₁ k)⟩⟩
  have hb' : SpincBundle.IsAsymptotic W''.toEnd b
      fun | .inl k => x k (Fin.rev 1) | .inr k => y' k 1 :=
    ⟨h.isSmooth_right, fun
      | .inl k => ⟨t₀, (hk' k).exists_isAsymptotic (hN k) hX.tendsto htb⟩
      | .inr k => ⟨t₀, (hy' k).exists_isAsymptotic htb (hN₂ k)⟩⟩
  -- the limits of one member of the sequence
  obtain ⟨n, ⟨l', hl'⟩, ⟨p, hp⟩, q, hq⟩ := (hu.and_eventually
    ((eventually_outer hX.hasOuterEnds h.pos hN₁ hy).and
      (eventually_outer (fun n => (hX.hasOuterEnds n).swap) h.pos hN₂ hy'))).exists
  have hP := hX.hasRegularEnds n
  have hun : SpincBundle.IsAsymptotic (W n).toEnd (u n) fun | .inl k => p k | .inr k => q k :=
    ⟨hl'.1.isField.1, fun
      | .inl k => ⟨t₀, (hp k).2.1⟩
      | .inr k => ⟨t₀, (hq k).2.1⟩⟩
  have hpc (k) : (c k).IsRepresentedBy (p k) :=
    let ⟨_, hδ, h1⟩ := (hp k).2.1
    SpincBundle.End.IsAsymptotic.isRepresentedBy (Φ := (W n).toEnd) (k := .inl k) h1 hδ (hp k).1
      hl'.1.isField.1 hl'.2.1
  have hqc (k) : (c' k).IsRepresentedBy (q k) :=
    let ⟨_, hδ, h1⟩ := (hq k).2.1
    SpincBundle.End.IsAsymptotic.isRepresentedBy (Φ := (W n).toEnd) (k := .inr k) h1 hδ (hq k).1
      hl'.1.isField.1 hl'.2.1
  have hyc (k) : (c k).IsRepresentedBy (y k (Fin.last _)) :=
    let ⟨_, hg, h1⟩ := (hp k).2.2.1
    h1 ▸ (hpc k).gaugeField hg
  have hyc' (k) : (c' k).IsRepresentedBy (y' k (Fin.last _)) :=
    let ⟨_, hg, h1⟩ := (hq k).2.2.1
    h1 ▸ (hqc k).gaugeField hg
  -- all limits are allowed
  have hl (h0 : ∀ k, ε k < 0 → x k 1 ∈ (N k).allowed) :=
    hX.hasRegularEnds_left.keepsAllowed l.1 a _ ⟨ha.isField, ha.equation_eq_zero, rfl⟩ ha' (fun
      | .inl k => (hk k).isStationary (hN k) Fin.last_pos.ne
      | .inr k => (hy k).isStationary (hN₁ k) 0) fun
      | .inl k => h0 k
      | .inr k => fun h1 => ((hy k).isGenerator (hN₁ k) (fun h2 => (h2.not_gt h1).elim)
        (fun _ => (hyc k).isGenerator.mem_allowed) 0).mem_allowed
  have hr (h0 : ∀ k, ε' k < 0 → x k (Fin.rev 1) ∈ (N k).allowed) :=
    hX.hasRegularEnds_right.keepsAllowed l.2 b _ ⟨hb.isField, hb.equation_eq_zero, rfl⟩ hb' (fun
      | .inl k => (hk' k).isStationary (hN k) Fin.last_pos.ne
      | .inr k => (hy' k).isStationary (hN₂ k) 0) fun
      | .inl k => h0 k
      | .inr k => fun h1 => ((hy' k).isGenerator (hN₂ k) (fun h2 => (h2.not_gt h1).elim)
        (fun _ => (hyc' k).isGenerator.mem_allowed) 0).mem_allowed
  have hj (k : K) : (Fin.last (j k)).castSucc.succ = Fin.rev 1 := Fin.ext (by simp)
  have hx (k) : x k 1 ∈ (N k).allowed ∧ x k (Fin.rev 1) ∈ (N k).allowed := by
    rcases hX.sign_eq_or with h1 | h1
    · rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one (W'.sign_mul_self (.inl k))) with h2 | h2
      · have h3 := hr (fun k' h3 => by linarith [hε k', h1 k k', show ε k < 0 from h2]) (.inl k)
        exact ⟨((hk k).isGenerator (hN k) (fun h4 => (h4.not_gt h2).elim) (fun _ => h3)
          0).mem_allowed, h3⟩
      · have h3 := hl (fun k' h3 => by linarith [h1 k k', show 0 < ε k from h2]) (.inl k)
        exact ⟨h3, hj k ▸ ((hk k).isGenerator (hN k) (fun _ => h3) (fun h4 => (h4.not_gt h2).elim)
          (Fin.last _)).mem_allowed⟩
    · rw [h1]
      exact ⟨mem_univ _, mem_univ _⟩
  have hxg (k) := (hk k).isGenerator (hN k) (fun _ => (hx k).1) fun _ => (hx k).2
  have hyg (k) := (hy k).isGenerator (hN₁ k) (fun _ => hl (fun k _ => (hx k).1) (.inr k))
    fun _ => (hyc k).isGenerator.mem_allowed
  have hyg' (k) := (hy' k).isGenerator (hN₂ k) (fun _ => hr (fun k _ => (hx k).2) (.inr k))
    fun _ => (hyc' k).isGenerator.mem_allowed
  have hx₁ (k) : (N k).IsGenerator (x k 1) := hxg k 0
  have hx₂ (k) : (N k).IsGenerator (x k (Fin.rev 1)) := hj k ▸ hxg k (Fin.last _)
  have hxn (k) := (hN k).isNondegenerate (hx₁ k).toIsMonopole
  -- fields with the limits of the sequence
  have hp' (k) := (hN₁ k).isNondegenerate (hpc k).isMonopole
  have hq' (k) := (hN₂ k).isNondegenerate (hqc k).isMonopole
  obtain ⟨d', v', hv', hd', hdv'⟩ := exists_hasDimension_flow hX.hasRegularEnds_left
    (x := fun | .inl k => x k 1 | .inr k => y k 1) (x' := fun | .inl k => x k 1 | .inr k => p k)
    (fun
      | .inl k => hxn k
      | .inr k => (hN₁ k).isNondegenerate (hyg k 0).toIsMonopole) (fun
      | .inl k => hxn k
      | .inr k => hp' k) ha' l.1
  obtain ⟨d'', v'', hv'', hd'', hdv''⟩ := exists_hasDimension_flow hX.hasRegularEnds_right
    (x := fun | .inl k => x k (Fin.rev 1) | .inr k => y' k 1)
    (x' := fun | .inl k => x k 1 | .inr k => q k) (fun
      | .inl k => (hN k).isNondegenerate (hx₂ k).toIsMonopole
      | .inr k => (hN₂ k).isNondegenerate (hyg' k 0).toIsMonopole) (fun
      | .inl k => hxn k
      | .inr k => hq' k) hb' l.2
  obtain ⟨D, hD, -, h3⟩ := (hX.isNeckOf n).hasDimension (l := l') (C := C n) (hX.hasOuterEnds n)
    hP.hasEnds.isAdapted hX.hasRegularEnds_left.hasEnds.isAdapted
    hX.hasRegularEnds_right.hasEnds.isAdapted (hP.posDef l') (hX.hasRegularEnds_left.posDef l.1)
    (hX.hasRegularEnds_right.posDef l.2) hP.isCondition hxn hp' hq' hun hv' hv'' hdv' hdv''
  obtain ⟨D', hD', -, h4⟩ := hl'.2.2
  obtain rfl := hD.eq hD'
  have h5 (k : K) : (j k : ℤ) ≤ (W''.toEnd (.inl k)).flow (x k (Fin.rev 1)) (x k 1) := by
    refine ((hk k).le_flow (hN k) (hxg k) (Fin.last (j k))).trans_eq ?_
    rw [hj]
    rcases mul_self_eq_one_iff.1 (W'.sign_mul_self (.inl k)) with h6 | h6 <;>
      have h6 : ε k = _ := h6
    · exact (if_pos (show 0 < ε k by rw [h6]; norm_num)).trans
        (if_neg (show ¬0 < ε' k by rw [hε, h6]; norm_num)).symm
    · exact (if_neg (show ¬0 < ε k by rw [h6]; norm_num)).trans
        (if_pos (show 0 < ε' k by rw [hε, h6]; norm_num)).symm
  refine ⟨fun k => x k 1, fun k => x k (Fin.rev 1), fun k => y k 1, fun k => y' k 1, _, _,
    fun k => ⟨hx₁ k, hx₂ k, fun hj => congrArg (x k) (Fin.ext (by simp [hj]))⟩,
    fun k => ⟨hyg k 0, fun hj => show (c k).IsRepresentedBy (y k 1) from
      (show Fin.last (j₁ k + 1) = 1 from Fin.ext (by simp [hj])) ▸ hyc k⟩,
    fun k => ⟨hyg' k 0, fun hj => show (c' k).IsRepresentedBy (y' k 1) from
      (show Fin.last (j₂ k + 1) = 1 from Fin.ext (by simp [hj])) ▸ hyc' k⟩, ha', hb', hd', hd'', ?_⟩
  have h6 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h5 k
  have h7 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    ((hy k).le_flow (hN₁ k) (hyg k) (Fin.last _)).trans_eq (hp k).2.2.2.symm
  have h8 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    ((hy' k).le_flow (hN₂ k) (hyg' k) (Fin.last _)).trans_eq (hq k).2.2.2.symm
  have h9 : ∑ k, (W'.toEnd (.inl k)).flow (x k 1) (x k 1) = 0 := Finset.sum_eq_zero fun k _ =>
    SpincBundle.End.flow_self (hx₁ k).smooth
  simp only [Fin.val_last] at h7 h8
  rw [h4, Fintype.sum_sum_type, Fintype.sum_sum_type, h9, finrank_prod, finrank_prod] at h3
  push_cast at h3
  linarith

end Dimension

section Matched

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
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
  [∀ n, BoundarylessManifold I (M n)] [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)]
  {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {u : ∀ n, M n → PairSpace} {t₀ : ℝ} {a : L → PairSpace}
  {b : R → PairSpace} {j : K → ℕ} {j₁ : κ → ℕ} {j₂ : κ' → ℕ}
  {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass} {l : ℕ → Λ × Λ'} {l₀ : Λ × Λ'}

private theorem eq_zero_of_sum_le_zero {κ : Type*} [Fintype κ] {j : κ → ℕ}
    (h : ∑ k, (j k : ℤ) ≤ 0) : j = 0 := by
  have h1 : ∑ k, j k = 0 := by
    rw [← Nat.cast_sum] at h
    omega
  exact funext fun k => Finset.sum_eq_zero_iff.1 h1 k (Finset.mem_univ k)

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedSpace ℝ Φ] [NormedSpace ℝ Φ'] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ']
  [FiniteDimensional ℝ Φ] [FiniteDimensional ℝ Φ'] in
/-- **Matched solutions** have limits at the ends. -/
theorem IsMatched.exists_mem_withLimits {P' : Problem S'.theory Λ Φ}
    {P'' : Problem S''.theory Λ' Φ'} {z : Λ × (L → PairSpace)} {z' : Λ' × (R → PairSpace)}
    (h : IsMatched W' W'' P' P'' c c' z z') :
    (∃ x, z.2 ∈ withLimits W'.toEnd x) ∧ ∃ x, z'.2 ∈ withLimits W''.toEnd x := by
  obtain ⟨x, y, w, hx, hy, hw, h1, h2⟩ := h.exists_limits
  exact ⟨h1.exists_mem_withLimits W'.isEndSystem fun
      | .inl k => hx k
      | .inr k => (hy k).isGenerator, h2.exists_mem_withLimits W''.isEndSystem fun
      | .inl k => hx k
      | .inr k => (hw k).isGenerator⟩

/-- **Solutions which lose nothing.**  If the dimensions of the limits are at least `d₁` and `d₂`,
and that of the solutions is at most their sum, then no trajectory is lost, and the limits are
matched. -/
theorem IsStretchedLimit.isMatched_of_le (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h : IsStretchedLimit X W' W'' t₀ u a b j j₁ j₂) (hl : Tendsto l atTop (𝓝 l₀)) {d d₁ d₂ : ℤ}
    (hd₀ : d ≤ d₁ + d₂) (hu : ∀ᶠ n in atTop, (l n, u n) ∈ ((P n).problem (C n)).solutions
      ((W n).ofDimension ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d))
    (h' : ∀ x d', (l₀.1, a) ∈ (P'.problem C').solutions (W'.ofDimension (P'.problem C') x d') →
      d₁ ≤ d')
    (h'' : ∀ x d', (l₀.2, b) ∈ (P''.problem C'').solutions
      (W''.ofDimension (P''.problem C'') x d') → d₂ ≤ d') :
    (j = 0 ∧ j₁ = 0 ∧ j₂ = 0) ∧
      (P'.problem C').HasDimension (l₀.1, a) d₁ ∧ (P''.problem C'').HasDimension (l₀.2, b) d₂ ∧
        IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' (l₀.1, a) (l₀.2, b) := by
  obtain ⟨ha, hb⟩ := h.isSolution hX (hu.mono fun n hn => hn.1) hl
  obtain ⟨x, x', y, y', d', d'', hx, hy, hy', hax, hbx, hd', hd'', hd⟩ :=
    h.exists_hasDimension hX (hu.frequently.mono fun n hn => ⟨l n, hn⟩) ha hb
  obtain ⟨s, hs⟩ := hax.exists_mem_withLimits W'.isEndSystem fun
    | .inl k => (hx k).1
    | .inr k => (hy k).1
  obtain ⟨s', hs'⟩ := hbx.exists_mem_withLimits W''.isEndSystem fun
    | .inl k => (hx k).2.1
    | .inr k => (hy' k).1
  have h1 := h' s d' ⟨ha, hs, hd'⟩
  have h2 := h'' s' d'' ⟨hb, hs', hd''⟩
  have h3 : 0 ≤ ∑ k, (j k : ℤ) := by positivity
  have h4 : 0 ≤ ∑ k, (j₁ k : ℤ) := by positivity
  have h5 : 0 ≤ ∑ k, (j₂ k : ℤ) := by positivity
  obtain rfl : d₁ = d' := by linarith
  obtain rfl : d₂ = d'' := by linarith
  obtain rfl : j = 0 := eq_zero_of_sum_le_zero (by linarith)
  obtain rfl : j₁ = 0 := eq_zero_of_sum_le_zero (by linarith)
  obtain rfl : j₂ = 0 := eq_zero_of_sum_le_zero (by linarith)
  obtain rfl : x = x' := funext fun k => (hx k).2.2 rfl
  exact ⟨⟨rfl, rfl, rfl⟩, hd', hd'', ha, hb, x, y, y', fun k => (hx k).1, fun k => (hy k).2 rfl,
    fun k => (hy' k).2 rfl, hax, hbx⟩

/-- **Solutions of dimension at most zero** lose nothing if those on both halves are regular.  The
limits have dimension zero, and they are matched. -/
theorem IsStretchedLimit.isMatched (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h : IsStretchedLimit X W' W'' t₀ u a b j j₁ j₂) (hl : Tendsto l atTop (𝓝 l₀)) {d : ℤ}
    (hd₀ : d ≤ 0) (hu : ∀ᶠ n in atTop, (l n, u n) ∈ ((P n).problem (C n)).solutions
      ((W n).ofDimension ((P n).problem (C n)) (fun | .inl k => c k | .inr k => c' k) d))
    (h' : ∀ x, (P'.problem C').IsRegularTo {z | z.2 ∈ withLimits W'.toEnd x ∧ z.1 = l₀.1} 0)
    (h'' : ∀ x, (P''.problem C'').IsRegularTo {z | z.2 ∈ withLimits W''.toEnd x ∧ z.1 = l₀.2} 0) :
    (j = 0 ∧ j₁ = 0 ∧ j₂ = 0) ∧
      (P'.problem C').HasDimension (l₀.1, a) 0 ∧ (P''.problem C'').HasDimension (l₀.2, b) 0 ∧
        IsMatched W' W'' (P'.problem C') (P''.problem C'') c c' (l₀.1, a) (l₀.2, b) :=
  h.isMatched_of_le hX hl hd₀ hu
    (fun x _ hz => not_lt.1 fun h0 => h0.not_ge
      ((h' x).nonneg ⟨hz.1, hz.2.1, rfl⟩ hz.2.2 h0.le))
    fun x _ hz => not_lt.1 fun h0 => h0.not_ge ((h'' x).nonneg ⟨hz.1, hz.2.1, rfl⟩ hz.2.2 h0.le)

end Matched

end FurtherProofs.MonopoleKnot

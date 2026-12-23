/-
Monopoles which lose nothing in a long neck decay from both sides.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SegmentPhases

/-!
# Monopoles which lose nothing in a long neck

Monopoles in longer and longer necks which lose no trajectory are near one monopole on the slices,
away from the ends of the neck.  After gauge transformations near one, which do not depend on the
time, they decay exponentially from both halves on, up to a time beyond the middle of the neck.

## Main results

* `FurtherProofs.MonopoleKnot.IsNeckLimit.exists_phase`: the gauge transformations.
* `FurtherProofs.MonopoleKnot.IsNeckLimit.time_slice_eq`: the slices on the whole neck, seen from
  the left half.
* `FurtherProofs.MonopoleKnot.IsNeckLimit.exists_decay`: their decay.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4} {r : ℕ → ℝ}
  {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {k : K} {t₀ : ℝ} {u : ∀ n, M n → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field (N k).Slice}

namespace IsNeckLimit

/-- **Monopoles which lose nothing in the neck** decay from both sides, after gauge transformations
near one, if the pair between the pieces is a monopole. -/
theorem exists_phase {τ : Fin 2 → ℕ → ℝ} {w : Fin 2 → ℝ → MonopoleFloer.Field (N k).Slice}
    {x : Fin 3 → MonopoleFloer.Field (N k).Slice}
    (h : IsNeckLimit (m := 0) X W' W'' k t₀ u z τ w x) (hr : Tendsto r atTop atTop)
    (hN : (N k).IsRegular) (h0 : (x 1).2 ≠ 0) :
    ∃ f : ℕ → (N k).Slice → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) ∧
      (∀ p, TendstoNearM (𝓡 3) atTop f (fun _ => 0) p) ∧ ∃ δ > 0, ∀ j, ∃ C R : ℝ, ∀ᶠ n in atTop,
        ∀ t ∈ Icc R (7 / 4 * r n),
          pathNormNat (N k).frame j (fun q => gaugeField (N k).isLocalFrameOn (N k).field
            (fun p => Complex.exp (f n p * Complex.I)) (z n (t + q)) - x 1) ≤
              C * Real.exp (-δ * t) ∧
          pathNormNat (N k).frame j (fun q => gaugeField (N k).isLocalFrameOn (N k).field
            (fun p => Complex.exp (f n p * Complex.I)) (z n (2 * r n + 6 - (t + q))) - x 1) ≤
              C * Real.exp (-δ * t) := by
  have hℓ : Tendsto (fun n => 2 * r n + 6) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hr.const_mul_atTop two_pos)
  have hz (j : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ R, ∀ᶠ n in atTop, ∀ t ∈ Icc R (2 * r n + 6 - R),
      fieldNorm (N k).frame j (z n t - x 1) ≤ ε := by
    obtain ⟨R, hR⟩ := h.tendsto_between j ε hε
    refine ⟨|R| + |t₀|, hR.mono fun n hn t ht => hn 1 t ⟨?_, ?_⟩ (fun i hi => ?_) fun i hi => ?_⟩
    · linarith [ht.1, le_abs_self t₀, abs_nonneg R]
    · linarith [ht.2, le_abs_self t₀, abs_nonneg R]
    · obtain rfl := (by decide : ∀ i : Fin 2, i.castSucc < 1 → i = 0) i hi
      linarith [ht.1, le_abs_self t₀, le_abs_self R, h.first n]
    · obtain rfl := (by decide : ∀ i : Fin 2, 1 ≤ i.castSucc → i = Fin.last _) i hi
      linarith [ht.2, le_abs_self t₀, le_abs_self R, h.last n]
  obtain ⟨f, hf, hf0, δ, hδ, h1⟩ := IsMonopole.exists_phase_segment (N k).contMDiff_field
    (N k).field_ne_zero (N k).isTame hN.isMorse ⟨h.isStationary hN (i := 0) (by decide), h0⟩ hz hℓ
      (W'.sign_mul_self (.inl k)) h.isFlowOn
  refine ⟨f, hf, hf0, δ / 7, by positivity, fun j => ?_⟩
  obtain ⟨C, R, hC⟩ := h1 j
  refine ⟨2 * |C|, max R 0, ?_⟩
  filter_upwards [hC, hr.eventually_ge_atTop (4 * R)] with n hn hrn t ht
  obtain ⟨htR, ht0⟩ := max_le_iff.1 ht.1
  have h2 : C * (Real.exp (-δ * t) + Real.exp (-δ * (2 * r n + 6 - t))) ≤
      2 * |C| * Real.exp (-(δ / 7) * t) := by
    have h3 : Real.exp (-δ * t) ≤ Real.exp (-(δ / 7) * t) := Real.exp_le_exp.2 (by nlinarith)
    have h4 : Real.exp (-δ * (2 * r n + 6 - t)) ≤ Real.exp (-(δ / 7) * t) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    refine (mul_le_mul (le_abs_self C) (add_le_add h3 h4) (by positivity)
      (abs_nonneg C)).trans_eq (by ring)
  obtain ⟨h3, h4⟩ := hn t ⟨htR, by linarith [ht.2]⟩
  exact ⟨h3.trans h2, h4.trans h2⟩

/-- **The slices on the whole neck**, seen from the left half. -/
theorem time_slice_eq [CompleteSpace E] {m : ℕ} {τ : Fin (m + 2) → ℕ → ℝ}
    {w : Fin (m + 2) → ℝ → MonopoleFloer.Field (N k).Slice}
    {x : Fin (m + 3) → MonopoleFloer.Field (N k).Slice} (h : IsNeckLimit X W' W'' k t₀ u z τ w x)
    {n : ℕ} {S : SpincBundle (T n)} (hX : IsNeckOf (X n) S W' W'') {v : L → PairSpace} {b : ℝ}
    (hv : ∀ x, s x ≤ b → v x = u n ((X n).left x)) {t : ℝ} (ht₀ : t₀ ≤ t) (ht : 3 < t)
    (htb : t ≤ b + 3) (htr : t < 2 * r n + 3) (ht' : t ≤ 2 * r n + 6 - t₀) :
    (W'.toEnd (.inl k)).time v (ε k * t) = 0 ∧
      (W'.toEnd (.inl k)).slice v (ε k * t) = z n t := by
  have h1 (y : (N k).Slice) : v (W'.map (.inl k) (ε k * t, y)) =
      u n ((X n).left (W'.map (.inl k) (ε k * t, y))) :=
    hv _ (by rw [SpincBundle.Ends.time_map_neck hX.isEndTime_left k ht.le]; linarith)
  rcases le_total t (r n + 3) with h2 | h2
  · obtain ⟨h3, h4⟩ := h.left n t ht₀ h2
    obtain ⟨h5, h6⟩ := (W'.toEnd (.inl k)).time_slice_eq (u := v) (t := ε k * t) fun y =>
      (h1 y).trans ((W'.toEnd (.inl k)).toPath_time_slice (u n ∘ (X n).left) _).symm
    exact ⟨h5.trans h3, h6.trans h4⟩
  · obtain ⟨h3, h4⟩ := h.right n (2 * r n + 6 - t) (by linarith) (by linarith)
    have h5 : ε' k * (2 * r n + 6 - t) = ε k * (t - (2 * r n + 6)) := by
      rw [hX.sign_eq k]
      ring
    have h6 (y : (N k).Slice) : v (W'.map (.inl k) (ε k * t, y)) =
        u n ((X n).right (W''.map (.inl k) (ε' k * (2 * r n + 6 - t), y))) := by
      rw [h1, hX.apply_neck k t y ⟨ht, htr⟩, h5]
    obtain ⟨h7, h8⟩ := (W'.toEnd (.inl k)).time_slice_eq (u := v) (t := ε k * t)
      (c := fun _ => (W''.toEnd (.inl k)).time (u n ∘ (X n).right) (ε' k * (2 * r n + 6 - t)))
      (z := fun _ => (W''.toEnd (.inl k)).slice (u n ∘ (X n).right) (ε' k * (2 * r n + 6 - t)))
      fun y => (h6 y).trans ((W''.toEnd (.inl k)).toPath_time_slice (u n ∘ (X n).right)
        (ε' k * (2 * r n + 6 - t), y)).symm
    rw [sub_sub_cancel] at h4
    exact ⟨h7.trans h3, h8.trans h4⟩

/-- **Decay in the neck**, seen from the left half. -/
theorem exists_decay [CompleteSpace E] {S : ∀ n, SpincBundle (T n)} {m : ℕ}
    {τ : Fin (m + 2) → ℕ → ℝ} {w : Fin (m + 2) → ℝ → MonopoleFloer.Field (N k).Slice}
    {x : Fin (m + 3) → MonopoleFloer.Field (N k).Slice} (h : IsNeckLimit X W' W'' k t₀ u z τ w x)
    (hX : ∀ n, IsNeckOf (X n) (S n) W' W'') (hr : Tendsto r atTop atTop) {v : ℕ → L → PairSpace}
    (hv : ∀ n x, s x ≤ 15 / 8 * r n → v n x = u n ((X n).left x)) {f : ℕ → (N k).Slice → ℝ}
    {y : MonopoleFloer.Field (N k).Slice} {δ C Q : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ n in atTop, ∀ t ∈ Icc Q (7 / 4 * r n),
      pathNormNat (N k).frame 6 (fun q => gaugeField (N k).isLocalFrameOn (N k).field
        (fun p => Complex.exp (f n p * Complex.I)) (z n (t + q)) - y) ≤ C * Real.exp (-δ * t)) :
    ∃ δ > 0, ∃ C R : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Icc R (7 / 4 * r n),
      (∀ q ∈ Icc t (t + 1), (W'.toEnd (.inl k)).time (v n) (ε k * q) = 0) ∧
        pathNormNat (N k).frame 6 (fun q => gaugeField (N k).isLocalFrameOn (N k).field
          (fun y => Complex.exp (f n y * Complex.I))
            ((W'.toEnd (.inl k)).slice (v n) (ε k * (t + q))) - y) ≤ C * Real.exp (-δ * t) := by
  refine ⟨δ, hδ, C, max Q (max t₀ 3 + 1), ?_⟩
  filter_upwards [hd, hr.eventually_ge_atTop (4 * |t₀| + 20)] with n hn hrn t ht
  obtain ⟨htQ, ht3⟩ := max_le_iff.1 ht.1
  have h0 := le_max_left t₀ 3
  have h1 := le_max_right t₀ 3
  have h2 := le_abs_self t₀
  have h3 := abs_nonneg t₀
  have h4 {q : ℝ} (hq : t - 1 < q) (hq' : q < t + 2) := h.time_slice_eq (hX n) (hv n) (t := q)
    (by linarith) (by linarith) (by linarith [ht.2]) (by linarith [ht.2]) (by linarith [ht.2])
  refine ⟨fun q hq => (h4 (by linarith [hq.1]) (by linarith [hq.2])).1,
    (pathNormNat_congr 6 fun q hq => ?_).trans_le (hn t ⟨htQ, ht.2⟩)⟩
  filter_upwards [Ioo_mem_nhds (show -1 < q by linarith [hq.1]) (show q < 2 by linarith [hq.2])]
    with q hq
  rw [(h4 (by linarith [hq.1]) (by linarith [hq.2])).2]

end IsNeckLimit

end FurtherProofs.MonopoleKnot

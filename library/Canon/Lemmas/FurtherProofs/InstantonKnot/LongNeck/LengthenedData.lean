/-
Metrics and perturbations on a neck which becomes longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened

/-!
# Data on longer necks

The metric and the perturbation of a manifold with a long neck are joined from those of its halves,
and on the neck they are those of the slices.  When the neck becomes longer, the halves carry the
same data as before: a perturbation of the slices does not see how fast the time runs.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.lengthened_left`: the left half.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.lengthened_right`: the right half.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace lateTime_of_ge)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Times

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  [IsManifold I ∞ L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I L (n + 1)}
  {K : Type*} {Φ : K → T.End J} {s : L → ℝ}

/-- The points with a time after zero. -/
private theorem IsEndTime.exists_map_eq (hs : IsEndTime Φ s) {x : L} (hx : 0 < s x) :
    ∃ k y, (Φ k).map ((Φ k).sign * (s x + 3), y) = x := by
  obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := Φ) (x := x) <| by
    by_contra hxe
    linarith [hs.eq_neg_one x hxe]
  rw [hs.apply_map_sign_mul k ht] at hx ⊢
  rw [PropertyP.lateTime_pos_iff] at hx
  rw [lateTime_of_ge hx.le]
  exact ⟨k, y, by ring_nf⟩

/-- Points do not move if their times do not change. -/
theorem moveEnds_eq_self (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target))
    (hs : IsEndTime Φ s) {κ : TimeChange} {x : L} (hx : κ.toFun (s x) = s x) :
    moveEnds Φ κ x = x := by
  rcases le_or_gt (s x) 0 with h | h
  · exact moveEnds_of_neg hΦ κ hs h
  · obtain ⟨k, y, hy⟩ := hs.exists_map_eq h
    rw [← hy, moveEnds_map hΦ κ k (((Φ k).mem_source_sign_mul y).2 (by linarith))]
    refine congrArg (Φ k).map (Prod.ext ?_ rfl)
    show (Φ k).sign * (κ.toFun ((Φ k).sign * ((Φ k).sign * (s x + 3)) - 3) + 3) = _
    rw [(Φ k).sign_mul, add_sub_cancel_right, hx]

end Times

namespace LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {s : L → ℝ} {s' : R → ℝ} {r a c : ℝ}
  {X : LongNeck T' s T'' s' T r} {Λ Λ₁ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {P : Family F Λ} {l : Λ} {Q : Family F Λ₁} {m : Λ₁} {P' : Family F' Λ'} {l' : Λ'}

section Half

variable {η : Type*} {e : η → F'.End J}
  (he : Pairwise (Function.onFun Disjoint fun k => (e k).toEnd.map.target))
  (hs : IsEndTime (fun k => (e k).toEnd) s) (κ : TimeChange) {b ℓ : ℝ} {G : T.Stretch}
  {C : Set M} (hC : IsCompact C) (hG : ∀ y ∉ C, G.toFun y = 1)

/-- **Data on one half of a neck** which becomes longer after the time `b`. -/
private theorem apply_longerHalf (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hc : 0 ≤ c) (hb : c ≤ b) (hκ : ∀ t ≤ b, κ.toFun t = t)
    (hℓ : κ.toFun (2 * r - c) = 2 * ℓ - c) (hG1 : ∀ x, s x ≤ b → G.toFun (X.left x) = 1)
    (hG2 : ∀ y, ∃ p : ℝ, G.toFun y = 1 + p • Matrix.single 0 0 1)
    (hQ : ∀ y, (Q.metric m).toFun y = G.toFun y * (P.metric l).toFun y)
    (hQ' : ∀ A, F.IsConnection A → Q.term m A = P.term l A) (h : X.IsHalfAt c P l P' l')
    (h1 : ∀ x, c < s x → (P'.metric l').toFun x = 1)
    (h2 : ∀ k, (e k).IsSliceTermAfter (P'.term l') c) {x : L} (hx : s x < 2 * ℓ - c) :
    ((Q.stretch hC hG).metric m).toFun (X.longerHalf he hs κ x) = (P'.metric l').toFun x ∧
      ∀ {A : M → FormSpace} {A' : L → FormSpace}, (F.stretch G).IsConnection A →
        F'.IsConnection A' → (∀ y, max c (s y) = max c (s x) →
          A (X.longerHalf he hs κ y) = A' y) →
            (Q.stretch hC hG).term m A (X.longerHalf he hs κ x) = P'.term l' A' x := by
  have h3 : s (moveEnds (fun k => (e k).toEnd) κ.symm x) = κ.invFun (s x) :=
    apply_moveEnds he κ.symm hs x
  have h4 : s (moveEnds (fun k => (e k).toEnd) κ.symm x) < 2 * r - c := by
    rw [h3, ← κ.strictMono.lt_iff_lt, κ.right_inv, hℓ]
    exact hx
  have h5 {y : L} (hy : s y ≤ b) : moveEnds (fun k => (e k).toEnd) κ.symm y = y :=
    moveEnds_eq_self he hs (by
      show κ.invFun (s y) = s y
      conv_lhs => rw [← hκ _ hy, κ.left_inv])
  have h6 (hxb : b < s x) : b < s (moveEnds (fun k => (e k).toEnd) κ.symm x) := by
    rw [h3, ← κ.strictMono.lt_iff_lt, κ.right_inv, hκ b le_rfl]
    exact hxb
  have h7 : ((Q.stretch hC hG).metric m).toFun (X.longerHalf he hs κ x) =
      G.toFun (X.longerHalf he hs κ x) * (P.metric l).toFun (X.longerHalf he hs κ x) *
        (G.toFun (X.longerHalf he hs κ x))⁻¹ := by
    rw [← hQ]
    rfl
  refine ⟨h7.trans ?_, fun {A A'} hA hA' hAA' => ?_⟩
  · rw [longerHalf_apply, h.metric_eq h4]
    rcases le_or_gt (s x) b with hxb | hxb
    · rw [h5 hxb, hG1 x hxb, one_mul, inv_one, mul_one]
    · rw [h1 _ (hb.trans_lt (h6 hxb)), h1 x (hb.trans_lt hxb), mul_one,
        Matrix.mul_nonsing_inv _ (G.det_pos _).ne'.isUnit]
  obtain ⟨A, rfl⟩ : ∃ A₀, G.components A₀ = A := ⟨_, G.components_components_inv A⟩
  rw [F.isConnection_components G] at hA
  rw [Q.term_stretch hC hG, hQ' A hA, longerHalf_apply]
  rcases le_or_gt (s x) b with hxb | hxb
  · rw [h5 hxb] at h4 ⊢
    refine h.term_eq hA hA' h4 fun y hy => ?_
    have hyb : s y ≤ b := (le_max_right c _).trans (hy.trans_le (max_le hb hxb))
    rw [← hAA' y hy, longerHalf_apply, h5 hyb]
    exact (MetricFrame.Stretch.components_of_eq_one _ _ (hG1 y hyb)).symm
  · have h8 := h6 hxb
    obtain ⟨B, hB, h9⟩ := exists_isConnection hX hA
      (c := s (moveEnds (fun k => (e k).toEnd) κ.symm x)) (by linarith)
    rw [h.term_eq hA hB h4 fun y hy => h9 y (le_of_eq ?_)]
    · obtain ⟨k, z, hz⟩ := hs.exists_map_eq (x := x) (by linarith)
      have h10 (y : (e k).toEnd.Slice) : moveEnds (fun k => (e k).toEnd) κ.symm
          ((e k).toEnd.map ((e k).toEnd.sign * (s x + 3), y)) =
            (e k).toEnd.map ((e k).toEnd.sign * (κ.invFun (s x) + 3), y) := by
        rw [moveEnds_map he κ.symm k (((e k).toEnd.mem_source_sign_mul y).2 (by linarith))]
        refine congrArg (e k).toEnd.map (Prod.ext ?_ rfl)
        show _ * (κ.invFun ((e k).toEnd.sign * ((e k).toEnd.sign * (s x + 3)) - 3) + 3) = _
        rw [(e k).toEnd.sign_mul, add_sub_cancel_right]
      have h11 (t : ℝ) (ht : 0 < t) (y : (e k).toEnd.Slice) :
          s ((e k).toEnd.map ((e k).toEnd.sign * (t + 3), y)) = t := by
        rw [hs.apply_map_sign_mul k (by linarith), lateTime_of_ge (by linarith)]
        ring
      have h12 := h10 z
      rw [hz] at h12
      rw [h12, h2 k B hB _ z (by rw [(e k).toEnd.sign_mul]; linarith)]
      conv_rhs => rw [← hz, h2 k A' hA' _ z (by rw [(e k).toEnd.sign_mul]; linarith)]
      refine congrArg (fun b => liftForm ((e k).term.toFun b z)) (funext fun y =>
        PiLp.ext fun i => ?_)
      have h13 := hAA' ((e k).toEnd.map ((e k).toEnd.sign * (s x + 3), y))
        (by rw [h11 _ (by linarith)])
      rw [longerHalf_apply, h10] at h13
      have h14 := h9 ((e k).toEnd.map ((e k).toEnd.sign * (κ.invFun (s x) + 3), y))
        (by rw [h11 _ (by linarith), h3])
      obtain ⟨p, hp⟩ := hG2 (X.left ((e k).toEnd.map ((e k).toEnd.sign * (κ.invFun (s x) + 3), y)))
      show B _ i.succ = A' _ i.succ
      rw [← h13, ← h14, G.components_apply, hp]
      simp [Matrix.one_apply, (Fin.succ_ne_zero i).symm]
    · rw [max_eq_right (hb.trans h8.le)] at hy
      rcases le_total c (s y) with h10 | h10
      · rwa [max_eq_right h10] at hy
      · rw [max_eq_left h10] at hy
        linarith

end Half

variable {F'' : QuaternionBundle T''} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} (hX : X.JoinsEnds F W' W'')
  (S : Slab r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
  (hQ : ∀ y, (Q.metric m).toFun y = (X.longer S a).toFun y * (P.metric l).toFun y)
  (hQ' : ∀ A, F.IsConnection A → Q.term m A = P.term l A) {C : Set M} (hC : IsCompact C)
  (hG : ∀ y ∉ C, (X.longer S a).toFun y = 1)
include hc hS hS' hQ hQ'

/-- **Data on the left half** of a neck which becomes longer. -/
theorem IsHalfAt.lengthened_left (h : X.IsHalfAt c P l P' l')
    (h1 : ∀ x, c < s x → (P'.metric l').toFun x = 1)
    (h2 : ∀ k, (W'.toEnd (.inl k)).IsSliceTermAfter (P'.term l') c) :
    (hX.lengthened S ha).IsHalfAt c (Q.stretch hC hG) m P' l' := by
  have h3 (x : L) (hx : s x ≤ S.lower) : (X.longer S a).toFun (X.left x) = 1 := by
    refine X.longer_eq_one S ha fun h4 => h4.1.not_ge ?_
    rwa [X.isNeckHalf_left.apply_eq x (hx.trans_lt (S.lt.trans_le S.le)), sub_add_cancel]
  have h4 : S.flow a (2 * r - c) = 2 * (r + a / 2) - c := by
    rw [S.flow_of_ge ha hS']
    ring
  have h5 {x : L} (hx : s x < 2 * (r + a / 2) - c) := apply_longerHalf W'.disjoint_inl
    hX.isEndTime_left (S.left a) hC hG hX.isIdentification_left hc hS (fun _ => S.flow_of_le) h4 h3
      (fun y => ⟨_, hX.longer_eq S ha y⟩) hQ hQ' h h1 h2 hx
  exact ⟨fun hx => (h5 hx).1, fun hA hA' hx => (h5 hx).2 hA hA'⟩

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [SigmaCompactSpace L] [T2Space L] in
/-- **Data on the right half** of a neck which becomes longer. -/
theorem IsHalfAt.lengthened_right [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R] {Λ'' : Type*}
    [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P'' : Family F'' Λ''} {l'' : Λ''}
    (h : X.swap.IsHalfAt c P l P'' l'') (h1 : ∀ x, c < s' x → (P''.metric l'').toFun x = 1)
    (h2 : ∀ k, (W''.toEnd (.inl k)).IsSliceTermAfter (P''.term l'') c) :
    (hX.lengthened S ha).swap.IsHalfAt c (Q.stretch hC hG) m P'' l'' := by
  have h3 (x : R) (hx : s' x ≤ 2 * r - S.upper) : (X.longer S a).toFun (X.right x) = 1 := by
    refine X.longer_eq_one S ha fun h4 => h4.2.not_ge ?_
    linarith [X.isNeckHalf_right.apply_eq x (by linarith [S.nonneg, S.lt])]
  have h4 (t : ℝ) (ht : t ≤ 2 * r - S.upper) : (S.right ha).toFun t = t := by
    rw [Slab.right_toFun, S.flow_of_ge ha (by linarith)]
    ring
  have h5 : (S.right ha).toFun (2 * r - c) = 2 * (r + a / 2) - c := by
    rw [Slab.right_toFun, sub_sub_cancel, S.flow_of_le hS]
    ring
  have h6 {x : R} (hx : s' x < 2 * (r + a / 2) - c) := apply_longerHalf (X := X.swap)
    W''.disjoint_inl hX.isEndTime_right (S.right ha) hC hG hX.isIdentification_right hc
      (by linarith) h4 h5 h3 (fun y => ⟨_, hX.longer_eq S ha y⟩) hQ hQ' h h1 h2 hx
  exact ⟨fun hx => (h6 hx).1, fun hA hA' hx => (h6 hx).2 hA hA'⟩

end LongNeck

end FurtherProofs.InstantonKnot

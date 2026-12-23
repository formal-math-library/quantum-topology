/-
Necks between four-manifolds with spin-c structures and the cylinders over their slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.FarParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.CommonEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic

/-!
# The ends of a manifold with a neck

A manifold with a neck has the outer ends in common with its halves.  The ends of the halves which
are joined in the neck are parts of cylinders.  The perturbed Seiberg-Witten equations on these
manifolds agree far out on the common ends.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.swap`: the ends in the other order.

## Main results

* `FurtherProofs.MonopoleKnot.IsNeckOf.hasEnds`: the ends which are joined.
* `FurtherProofs.MonopoleKnot.SpincBundle.shareEnds_cylinder`: an end and its cylinder.
* `FurtherProofs.MonopoleKnot.HasOuterEnds.shareEnds`: the outer ends.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- The neck seen from the other side. -/
theorem IsNeckOf.swap (hX : IsNeckOf X S W' W'') : IsNeckOf X.swap S W'' W' where
  isIdentification_plus_left := hX.isIdentification_plus_right
  isIdentification_minus_left := hX.isIdentification_minus_right
  isIdentification_plus_right := hX.isIdentification_plus_left
  isIdentification_minus_right := hX.isIdentification_minus_left
  isEndTime_left := hX.isEndTime_right
  isEndTime_right := hX.isEndTime_left
  sign_eq k := by rw [hX.sign_eq, neg_neg]
  apply_neck k t y ht := by
    have h := hX.apply_neck k (2 * r + 6 - t) y ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : ε k * (2 * r + 6 - t) = ε' k * (t - (2 * r + 6)) := by
      rw [hX.sign_eq]
      ring
    have h2 : ε k * (2 * r + 6 - t - (2 * r + 6)) = ε' k * t := by
      rw [hX.sign_eq]
      ring
    rw [h1, h2] at h
    exact h.symm

/-- The ends in the other order. -/
def SpincBundle.Ends.swap (W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)) :
    S.Ends (Sum.elim N₂ N₁) (Sum.elim ε₂ ε₁) where
  sign_mul_self
    | .inl k => W.sign_mul_self (.inr k)
    | .inr k => W.sign_mul_self (.inl k)
  map
    | .inl k => W.map (.inr k)
    | .inr k => W.map (.inl k)
  mem_source_map
    | .inl k => W.mem_source_map (.inr k)
    | .inr k => W.mem_source_map (.inl k)
  isIdentification
    | .inl k => W.isIdentification (.inr k)
    | .inr k => W.isIdentification (.inl k)
  time := W.time
  isEndSystem := by
    convert W.isEndSystem.comp (Equiv.sumComm κ' κ).bijective using 2 with k
    rcases k with k | k <;> rfl
  isIdentification_plus
    | .inl k => W.isIdentification_plus (.inr k)
    | .inr k => W.isIdentification_plus (.inl k)
  isIdentification_minus
    | .inl k => W.isIdentification_minus (.inr k)
    | .inr k => W.isIdentification_minus (.inl k)

variable {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}

theorem HasOuterEnds.swap (hW : HasOuterEnds X W' W'' W) : HasOuterEnds X.swap W'' W' W.swap where
  apply_left := hW.apply_right
  apply_right := hW.apply_left

/-- The ends of both halves run into the neck. -/
theorem IsNeckOf.hasEnds (hX : IsNeckOf X S W' W'') :
    X.HasEnds (fun k => (N k).metric.cylinder) (fun k p => ε k * p.1) (fun k p => ε' k * p.1)
      (fun k => W'.isEndSystem.farPart (.inl k) X.pos)
      (fun k => W''.isEndSystem.farPart (.inl k) X.pos)
      (fun k => lateTimeOn W'.time (fun k => (W'.toEnd k).toMetricEnd) {.inl k})
      fun k => lateTimeOn W''.time (fun k => (W''.toEnd k).toMetricEnd) {.inl k} where
  left := W'.isEndSystem.isEndFamily X.pos Sum.inl_injective hX.isEndTime_left
  right := W''.isEndSystem.isEndFamily X.pos Sum.inl_injective hX.isEndTime_right
  height_eq k p := by rw [hX.sign_eq, neg_mul]
  apply_eq k p hp := by
    have h1 : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
    obtain ⟨h2, h3⟩ := abs_lt.1 hp
    have h := hX.apply_neck k (ε k * p.1 + (r + 3)) p.2 ⟨by linarith, by linarith⟩
    have h4 : ε k * (ε k * p.1 + (r + 3)) = p.1 + ε k * (r + 3) := by
      linear_combination p.1 * h1
    have h5 : ε k * (ε k * p.1 + (r + 3) - (2 * r + 6)) = p.1 + ε' k * (r + 3) := by
      rw [hX.sign_eq]
      linear_combination p.1 * h1
    rw [h4, h5] at h
    exact (congrArg X.left (W'.isEndSystem.farPart_apply (.inl k) X.pos p)).trans
      (h.trans (congrArg X.right (W''.isEndSystem.farPart_apply (.inl k) X.pos p)).symm)

/-- A far part of an end is identified with a part of the cylinder. -/
theorem SpincBundle.Ends.isIdentification_farPart (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (hr : 0 < r) (k : K) :
    (N k).spinc.pairs.IsIdentification S'.pairs (W'.isEndSystem.farPart (.inl k) hr) :=
  ((N k).isIdentification_pairs _).trans (W'.isEndSystem.isIdentification_neck_right (.inl k) hr
    (N k).isIdentification_pairs (SpincBundle.isIdentification_pairs
      (W'.isIdentification_plus (.inl k))))

/-- The perturbation on a slice of a neck is that of the cylinder. -/
theorem SpincBundle.Neck.term_one_eq (B : S.Neck) {v : M → PairSpace}
    {w : ℝ × B.datum.Slice → PairSpace} {t a : ℝ} (ht : t ∈ B.times)
    (h : ∀ y, v (B.map (t, y)) = w (t + a, y)) (y : B.datum.Slice) :
    B.term 1 v (B.map (t, y)) = (B.datum.family ℝ).term 0 w (t + a, y) := by
  have h1 : B.slice v t = (B.datum.pathEquiv.symm w).2 (t + a) := by
    have h2 := B.datum.pathEquiv_symm_translate w a
    have h3 := (B.time_slice_eq (c := (B.datum.pathEquiv.symm fun p => w (translate _ a p)).1)
      (z := (B.datum.pathEquiv.symm fun p => w (translate _ a p)).2) fun y => (h y).trans
        (congrFun (B.datum.pathEquiv.apply_symm_apply fun p => w (translate _ a p)).symm
          (t, y))).2
    exact h3.trans (congrFun (congrArg Prod.snd h2) t)
  rw [SliceDatum.family_term, B.term_one_map v ht]
  show toPath _ _ _ _ _ _ = toPath _ _ _ _ _ _
  simp only [toPath, h1]
  rfl

/-- Compact parts of a cylinder. -/
theorem isCompact_abs_mul_fst_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {ε : ℝ}
    (hε : ε * ε = 1) (a : ℝ) : IsCompact {p : ℝ × Y | |ε * p.1| ≤ a} := by
  refine ((isCompact_Icc (a := -a) (b := a)).prod isCompact_univ).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun p hp => ⟨abs_le.1 ?_, trivial⟩
  have h1 : |ε| = 1 := (mul_self_inj (abs_nonneg _) zero_le_one).1
    ((abs_mul_abs_self ε).trans (hε.trans (mul_one 1).symm))
  have h2 : |ε * p.1| ≤ a := hp
  rwa [abs_mul, h1, one_mul] at h2

namespace SpincBundle

variable {τ : M → ℝ} {Φ : κ → S.End} {u : M → PairSpace} {a : K → κ} {σ : K → M → ℝ} {s₀ : M → ℝ}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (Φ (a k)).datum.Slice) M}

/-- **An end and the cylinder** have the end in common. -/
theorem shareEnds_cylinder (e : IsEndFamily T s₀ (fun k => (Φ (a k)).datum.metric.cylinder)
      (fun k p => (Φ (a k)).sign * p.1) c σ r) (hr : 0 < r)
    (hc : ∀ k p, c k p = (Φ (a k)).map (p.1 + (Φ (a k)).sign * (r + 3), p.2)) (k : K)
    {x : MonopoleFloer.Field (Φ (a k)).datum.Slice} {R₀ : ℝ} (hu : ∀ t, R₀ < (Φ (a k)).sign * t →
      (Φ (a k)).time u t = 0 ∧ (Φ (a k)).slice u t = x) :
    ShareEnds (c k).symm (fun z => neckLeft (1 - σ k z / r)) Φ {a k}
      ((Φ (a k)).datum.family ℝ) 0 ((Φ (a k)).datum.pathEquiv (0, fun _ => x)) u := by
  set ε := (Φ (a k)).sign
  have hε : ε * ε = 1 := (Φ (a k)).sign_mul_self
  have hs (t b : ℝ) : ε * (t + b * ε * (r + 3)) = ε * t + b * (r + 3) := by
    linear_combination b * (r + 3) * hε
  refine ⟨fun R => ⟨{p | |ε * p.1| ≤ max R r}, isCompact_abs_mul_fst_le hε _, fun x hx hxQ => ?_⟩,
    max R₀ (max 0 (2 * r + 3)), fun l hl t y ht => ?_⟩
  · have h1 : r / 2 < σ k x := by
      by_contra h1
      refine hx (neckLeft_eq_zero ?_)
      have h2 : σ k x / r ≤ 1 / 2 := by
        rw [div_le_iff₀ hr]
        linarith
      linarith
    have h2 := (e.mem_target_iff k x).2 (by linarith)
    set p := (c k).symm x
    have h3 : c k p = x := (c k).right_inv h2
    have h4 := e.time_apply k ((e.mem_source_iff k p).1 ((c k).map_target h2))
    rw [h3] at h4
    obtain ⟨h5, h6⟩ := max_lt_iff.1 (not_le.1 (show ¬|ε * p.1| ≤ max R r from hxQ))
    have h7 : 0 < ε * p.1 := by
      by_contra h7
      rw [abs_of_nonpos (not_lt.1 h7)] at h6
      linarith
    rw [abs_of_pos h7] at h5
    refine ⟨a k, rfl, p.1 + ε * (r + 3), p.2, ?_, (hc k p).symm.trans h3⟩
    have h8 := hs p.1 1
    rw [one_mul, one_mul] at h8
    rw [h8]
    linarith
  · obtain rfl : l = a k := hl
    obtain ⟨ht0, ht1, ht2⟩ : R₀ < ε * t ∧ 0 < ε * t ∧ 2 * r + 3 < ε * t := by
      simpa only [max_lt_iff] using ht
    have h0 := hs t (-1)
    have h1 : -r < ε * (t + -1 * ε * (r + 3)) := by linarith
    have h2 (y) : c k (t + -1 * ε * (r + 3), y) = (Φ (a k)).map (t, y) := by
      rw [hc]
      congr 2
      show t + -1 * ε * (r + 3) + ε * (r + 3) = t
      ring
    have h3 (y) : (c k).symm ((Φ (a k)).map (t, y)) = (t + -1 * ε * (r + 3), y) := by
      rw [← h2, (c k).left_inv ((e.mem_source_iff k _).2 h1)]
    have h4 : σ k ((Φ (a k)).map (t, y)) = ε * t - 3 := by
      rw [← h2, e.time_apply k h1]
      show ε * (t + -1 * ε * (r + 3)) + r = _
      linarith
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [h4]
      refine neckLeft_eq_one ?_
      have h5 : 2 ≤ (ε * t - 3) / r := by
        rw [le_div_iff₀ hr]
        linarith
      linarith
    · rw [h3, ← (Φ (a k)).toPath_time_slice u (t, y)]
      show toPath _ _ _ _ _ _ = toPath _ _ _ _ _ _
      simp only [toPath, (hu t ht0).1, (hu t ht0).2]
      rfl
    · rw [h3]
      exact ((Φ (a k)).term_one_eq (((Φ (a k)).mem_times t).2 ht1)
        (fun y => congrArg v (h3 y)) y).symm

end SpincBundle

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
  {u : M → PairSpace} {u' : L → PairSpace}
  {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice}

/-- The time of the neck is constant on the other ends. -/
theorem SpincBundle.Ends.time_eq_neg_one (W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁))
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toMetricEnd) s) (k : κ) {p : ℝ × (N₁ k).Slice}
    (hp : 0 < ε₁ k * p.1) : s (W'.map (.inr k) p) = -1 := by
  refine hs.eq_neg_one _ fun h1 => ?_
  obtain ⟨k', hk'⟩ := mem_iUnion.1 h1
  exact disjoint_left.1 (W'.isEndSystem.disjoint (Sum.inl_ne_inr (a := k') (b := k))) hk'
    ((W'.map (.inr k)).map_source ((W'.mem_source_map (.inr k) p).2 hp))

/-- **A manifold with a neck and its left half** have the outer ends in common. -/
theorem HasOuterEnds.shareEnds (hW : HasOuterEnds X W' W'' W) (hX : IsNeckOf X S W' W'')
    (hP : P.IsAdapted W.toEnd) {R₀ : ℝ}
    (hu : ∀ k t, R₀ < ε₁ k * t → (W.toEnd (.inl k)).time u t = 0 ∧
      (W.toEnd (.inl k)).slice u t = y k)
    (hu' : ∀ k t, R₀ < ε₁ k * t → (W'.toEnd (.inr k)).time u' t = 0 ∧
      (W'.toEnd (.inr k)).slice u' t = y k) :
    SpincBundle.ShareEnds X.left (fun x => neckLeft (s x / r - 1)) W'.toEnd (range .inr)
      P l u u' := by
  obtain ⟨R₁, hR₁⟩ := hP
  refine ⟨fun R => ⟨{y | W.time y ≤ max R 0}, W.isEndSystem.isCompact_le _, fun x hx hxQ => ?_⟩,
    max R₀ (max 0 R₁), ?_⟩
  · have h2 : s x < 3 / 2 * r := by
      by_contra h2
      refine hx (neckLeft_eq_zero ?_)
      have h3 : 3 / 2 ≤ s x / r := by
        rw [le_div_iff₀ X.pos]
        linarith
      linarith
    have h3 : s x < 2 * r := by linarith [X.pos]
    have h4 : x ∈ X.left.source := X.isNeckHalf_left.source_eq ▸ h3
    obtain ⟨h5, h6⟩ := max_lt_iff.1 (not_le.1 (show ¬W.time (X.left x) ≤ max R 0 from hxQ))
    obtain ⟨k, p, hp, hpx⟩ := W.isEndSystem.exists_map_eq h6
    have h7 := W.isEndSystem.apply_map k p hp
    rw [hpx] at h7
    rcases k with k | k
    · refine ⟨.inr k, ⟨k, rfl⟩, p.1, p.2, h5.trans_eq h7, ?_⟩
      refine X.left.injOn ?_ h4 ((hW.apply_left k p hp).symm.trans hpx)
      rw [X.isNeckHalf_left.source_eq]
      show s (W'.map (.inr k) p) < 2 * r
      linarith [W'.time_eq_neg_one hX.isEndTime_left k (p := p) (h6.trans_eq h7), X.pos]
    · have h8 := W''.time_eq_neg_one hX.isEndTime_right k (p := p) (h6.trans_eq h7)
      have h9 := X.isNeckHalf_right.apply_eq (W''.map (.inr k) p) (by linarith [X.pos])
      have h10 := X.isNeckHalf_left.apply_eq x h3
      rw [← hpx] at h10
      have h11 : X.time (W.map (.inr k) p) = X.time (X.right (W''.map (.inr k) p)) :=
        congrArg X.time (hW.apply_right k p hp)
      linarith [X.pos, h11.symm.trans h10]
  · rintro _ ⟨k, rfl⟩ t z ht
    have ht' : max R₀ (max 0 R₁) < ε₁ k * t := ht
    obtain ⟨ht0, ht1, ht2⟩ : R₀ < ε₁ k * t ∧ 0 < ε₁ k * t ∧ R₁ < ε₁ k * t := by
      simpa only [max_lt_iff] using ht'
    have h2 (z : (N₁ k).Slice) : X.left (W'.map (.inr k) (t, z)) = W.map (.inl k) (t, z) :=
      (hW.apply_left k (t, z) ((W.mem_source_map (.inl k) (t, z)).2 ht1)).symm
    refine ⟨?_, ?_, fun v => ?_⟩
    · refine neckLeft_eq_one ?_
      have h3 : s (W'.map (.inr k) (t, z)) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        ((W'.time_eq_neg_one hX.isEndTime_left k ht1).trans_le (by norm_num)) X.pos.le
      show s (W'.map (.inr k) (t, z)) / r - 1 ≤ -1 / 2
      linarith
    · refine (Eq.trans ?_ (congrArg u (h2 z)).symm)
      have h3 := (W'.toEnd (.inr k)).toPath_time_slice u' (t, z)
      have h4 := (W.toEnd (.inl k)).toPath_time_slice u (t, z)
      refine h3.symm.trans (Eq.trans ?_ h4)
      show toPath _ _ _ _ _ _ = toPath _ _ _ _ _ _
      simp only [toPath, (hu k t ht0).1, (hu k t ht0).2, (hu' k t ht0).1, (hu' k t ht0).2]
      rfl
    · have h0 (z : (N₁ k).Slice) : v (W.map (.inl k) (t, z)) = v (W.map (.inl k) (t + 0, z)) :=
        congrArg (fun t => v (W.map (.inl k) (t, z))) (add_zero t).symm
      have h3 := (W'.toEnd (.inr k)).term_one_eq (v := v ∘ X.left)
        (w := fun p => v (W.map (.inl k) p)) (a := 0) (((W'.toEnd (.inr k)).mem_times t).2 ht1)
        (fun z => (congrArg v (h2 z)).trans (h0 z)) z
      have h4 := (W.toEnd (.inl k)).term_one_eq (v := v) (w := fun p => v (W.map (.inl k) p))
        (a := 0) (((W.toEnd (.inl k)).mem_times t).2 ht1) h0 z
      exact (congrArg (P.term l v) (h2 z)).trans ((hR₁ (.inl k) l v t z ht2).trans
        (h4.trans h3.symm))

end FurtherProofs.MonopoleKnot

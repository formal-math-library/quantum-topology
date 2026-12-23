import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceLift
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# Homotopies of arcs through the interior

A homotopy of paths of a marked surface with fixed ends is called inner when all inner points of the
paths are unmarked points of the interior. Inner homotopies can be run backwards and composed.

## Main definitions

* `Published.Links.IntegerLamination.IsSingleArc`: a diagram with one curve, an irreducible arc.
* `Published.Links.IntegerLamination.IsInnerHomotopy`
-/

open Set
open scoped Manifold

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {γ γ' γ'' : ℝ → M.carrier} {H K : ℝ × ℝ → M.carrier}

/-- The diagram `D` consists of the irreducible arc `i`. -/
structure IsSingleArc (D : CurveDiagram M) (i : Fin D.numCurves) : Prop where
  /-- There is no other curve. -/
  eq : ∀ j, j = i
  /-- The curve is an arc. -/
  isArc : D.isArc i = true
  /-- The arc has no crossings and bounds no disc. -/
  isIrreducible : D.IsIrreducible

/-- The points of a diagram with one arc. -/
theorem IsSingleArc.image_eq {D : CurveDiagram M} {i : Fin D.numCurves} (h : IsSingleArc D i) :
    D.image = D.component i :=
  Subset.antisymm (iUnion_subset fun j ↦ by rw [h.eq j]) (subset_iUnion D.component i)

/-- A homotopy of paths with fixed ends in which all inner points are unmarked points of the
interior of the surface. -/
structure IsInnerHomotopy (γ γ' : ℝ → M.carrier) (H : ℝ × ℝ → M.carrier) : Prop where
  /-- The homotopy is continuous. -/
  continuousOn : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1)
  /-- It starts with the first path. -/
  zero : ∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t
  /-- It ends with the second path. -/
  one : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ' t
  /-- The ends are fixed. -/
  fixed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, H (s, endParam b) = γ (endParam b)
  /-- The inner points are unmarked interior points. -/
  free : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ M.freePoints

/-- The two paths have the same ends. -/
theorem IsInnerHomotopy.apply_endParam (h : IsInnerHomotopy γ γ' H) (b : Bool) :
    γ' (endParam b) = γ (endParam b) :=
  (h.one _ (endParam_mem_paramDomain b)).symm.trans (h.fixed 1 (right_mem_Icc.2 zero_le_one) b)

/-- An inner homotopy run backwards. -/
theorem IsInnerHomotopy.symm (h : IsInnerHomotopy γ γ' H) :
    IsInnerHomotopy γ' γ fun q ↦ H (1 - q.1, q.2) := by
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  refine ⟨h.continuousOn.comp (by fun_prop) fun q hq ↦ ⟨hI _ hq.1, hq.2⟩, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun s hs b ↦ ?_, fun s hs t ht ↦ h.free _ (hI s hs) t ht⟩
  · simpa using h.one t ht
  · simpa using h.zero t ht
  · rw [h.apply_endParam]
    exact h.fixed _ (hI s hs) b

/-- Inner homotopies compose. -/
theorem IsInnerHomotopy.trans (h : IsInnerHomotopy γ γ' H) (h' : IsInnerHomotopy γ' γ'' K) :
    IsInnerHomotopy γ γ'' fun q ↦
      if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else K (2 * q.1 - 1, q.2) := by
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs h ↦
    ⟨by linarith [hs.1], by linarith⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h ↦
    ⟨by linarith, by linarith [hs.2]⟩
  refine ⟨?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun s hs b ↦ ?_, fun s hs t ht ↦ ?_⟩
  · refine ContinuousOn.if (fun q hq ↦ ?_) ?_ ?_
    · have hq' : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
      rw [hq', show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h.one _ hq.1.2, h'.zero _ hq.1.2]
    · refine h.continuousOn.comp (by fun_prop) fun q hq ↦ ⟨hl _ hq.1.1 ?_, hq.1.2⟩
      exact (closure_le_eq continuous_fst continuous_const).subset hq.2
    · refine h'.continuousOn.comp (by fun_prop) fun q hq ↦ ⟨hr _ hq.1.1 ?_, hq.1.2⟩
      exact closure_minimal (fun q hq ↦ (not_le.1 hq).le)
        (isClosed_le (f := fun _ : ℝ × ℝ ↦ (1 / 2 : ℝ)) continuous_const continuous_fst) hq.2
  · simpa using h.zero t ht
  · rw [if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact h'.one t ht
  · split_ifs with hs'
    · exact h.fixed _ (hl s hs hs') b
    · exact (h'.fixed _ (hr s hs (not_le.1 hs').le) b).trans (h.apply_endParam b)
  · split_ifs with hs'
    · exact h.free _ (hl s hs hs') t ht
    · exact h'.free _ (hr s hs (not_le.1 hs').le) t ht

/-- An inner homotopy between paths which agree with the given ones on the interval. -/
theorem IsInnerHomotopy.congr (h : IsInnerHomotopy γ γ' H) {c c' : ℝ → M.carrier}
    (hc : EqOn c γ (Icc 0 1)) (hc' : EqOn c' γ' (Icc 0 1)) : IsInnerHomotopy c c' H :=
  ⟨h.continuousOn, fun t ht ↦ (h.zero t ht).trans (hc ht).symm,
    fun t ht ↦ (h.one t ht).trans (hc' ht).symm, fun s hs b ↦ (h.fixed s hs b).trans
      (hc (endParam_mem_paramDomain b)).symm, h.free⟩

/-- The pieces of the paths near the two ends can be replaced by others. -/
theorem IsInnerHomotopy.exists_replace (h : IsInnerHomotopy γ γ' H) {l : Bool → ℝ}
    (hl : ∀ b, l b ∈ Ioo (0 : ℝ) (1 / 2)) {z : Bool → ℝ × ℝ → M.carrier}
    (hz : ∀ b, ContinuousOn (z b) (Icc 0 1 ×ˢ Icc 0 (l b)))
    (hz0 : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, z b (s, 0) = γ (endParam b))
    (hzl : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, z b (s, l b) = H (s, orient (!b) (l b)))
    (hzf : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioc 0 (l b), z b (s, u) ∈ M.freePoints) :
    ∃ K : ℝ × ℝ → M.carrier,
      (∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b), K (s, orient (!b) u) = z b (s, u)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (∀ b, l b ≤ orient (!b) t) → K (s, t) = H (s, t)) ∧
      IsInnerHomotopy (fun t ↦ K (0, t)) (fun t ↦ K (1, t)) K := by
  let K : ℝ × ℝ → M.carrier := fun q ↦ if q.2 ≤ l false then z false q
    else if 1 - q.2 ≤ l true then z true (q.1, 1 - q.2) else H q
  have hf := hl false
  have ht := hl true
  have hK : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (l b), K (s, orient (!b) u) = z b (s, u) := by
    rintro (_ | _) s hs u hu
    · exact if_pos hu.2
    · have h1 : ¬1 - u ≤ l false := by linarith [hu.2, hf.2, ht.2]
      simp only [K, Bool.not_true, orient_false, if_neg h1, sub_sub_cancel, if_pos hu.2]
  have hKm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (∀ b, l b ≤ orient (!b) t) → K (s, t) = H (s, t) := by
    intro s hs t h'
    have hedge : ∀ b, l b = orient (!b) t → K (s, t) = H (s, t) := fun b hb ↦ by
      rw [← orient_orient (!b) t, ← hb, hK b s hs _ (right_mem_Icc.2 (hl b).1.le), hzl b s hs]
    rcases (h' false).eq_or_lt with h0 | h0
    · exact hedge false h0
    rcases (h' true).eq_or_lt with h1 | h1
    · exact hedge true h1
    · exact (if_neg (not_le.2 h0)).trans (if_neg (not_le.2 h1))
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, K (s, endParam b) = γ (endParam b) := fun s hs b ↦ by
    rw [← hz0 b s hs, ← hK b s hs 0 (left_mem_Icc.2 (hl b).1.le), orient_zero, Bool.not_not]
  refine ⟨K, hK, hKm, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun s hs b ↦ (hend s hs b).trans
    (hend 0 (left_mem_Icc.2 zero_le_one) b).symm, fun s hs t ht' ↦ ?_⟩
  · have hI : Icc (0 : ℝ) 1 =
        Icc 0 (l false) ∪ Icc (l false) (1 - l true) ∪ Icc (1 - l true) 1 := by
      rw [Icc_union_Icc_eq_Icc hf.1.le (by linarith [hf.2, ht.2]),
        Icc_union_Icc_eq_Icc (by linarith [ht.2]) (by linarith [ht.1])]
    have hc : ∀ a b : ℝ, IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc a b) := fun a b ↦
      isClosed_Icc.prod isClosed_Icc
    rw [hI, prod_union, prod_union, ← hI]
    refine (ContinuousOn.union_of_isClosed ?_ ?_ (hc _ _) (hc _ _)).union_of_isClosed ?_
      ((hc _ _).union (hc _ _)) (hc _ _)
    · exact (hz false).congr fun q hq ↦ hK false q.1 hq.1 q.2 hq.2
    · refine (h.continuousOn.mono (prod_mono_right (Icc_subset_Icc hf.1.le
        (by linarith [ht.1])))).congr fun q hq ↦ hKm q.1 hq.1 q.2 fun b ↦ ?_
      cases b
      · exact hq.2.1
      · exact le_sub_comm.1 hq.2.2
    · refine ((hz true).comp (f := fun q : ℝ × ℝ ↦ (q.1, 1 - q.2)) (by fun_prop)
        fun q hq ↦ ⟨hq.1, sub_nonneg.2 hq.2.2, sub_le_comm.1 hq.2.1⟩).congr fun q hq ↦ ?_
      have := hK true q.1 hq.1 (1 - q.2) ⟨sub_nonneg.2 hq.2.2, sub_le_comm.1 hq.2.1⟩
      simpa using this
  · by_cases hb : ∃ b, orient (!b) t ≤ l b
    · obtain ⟨b, hb⟩ := hb
      have h0 : 0 < orient (!b) t := by cases b <;> simp [ht'.1, ht'.2]
      rw [← orient_orient (!b) t, hK b s hs _ ⟨h0.le, hb⟩]
      exact hzf b s hs _ ⟨h0, hb⟩
    · push Not at hb
      rw [hKm s hs t fun b ↦ (hb b).le]
      exact h.free s hs t ht'

end Published.Links.IntegerLamination

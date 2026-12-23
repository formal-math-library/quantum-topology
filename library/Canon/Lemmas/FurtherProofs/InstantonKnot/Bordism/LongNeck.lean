/-
Metrics with long necks on bordisms which are cut in two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterEnds

/-!
# Long necks on composites

Let a bordism be cut into two parts along closed three-manifolds.  Metrics and connections on the
parts which are products on the ends give such a metric and a connection on the whole bordism, with
necks of any length between the parts.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.Model.leftEnds`,
  `FurtherProofs.InstantonKnot.Bordism.Model.rightEnds`: the ends of the parts, the joined ones
  first.
* `FurtherProofs.InstantonKnot.Bordism.Model.IsLongNeck`: metrics and connections with long necks.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsComposite.isJoin`: the bordism consists of its parts.
* `FurtherProofs.InstantonKnot.Bordism.IsComposite.exists_isLongNeck`: they exist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}

section Ends

variable [IsEmpty η']

/-- The ends of the first part of a composite.  Those which are joined come first. -/
def Model.leftEnds (m₁ : L.Model) :
    m₁.bundle.Ends (Sum.elim (fun k => (K k).datum) (slice N₁ N₁'))
      (Sum.elim (fun _ => 1) (endSign ι₁ κ₁)) where
  endAt := Sum.rec (fun k => m₁.ends.endAt (.inr (.inr k)))
    (Sum.rec (fun i => m₁.ends.endAt (.inl (.inl i))) fun k => m₁.ends.endAt (.inr (.inl k)))
  sign_mul_self := by rintro (k | i | k) <;> simp [endSign]
  time := m₁.ends.time
  isEndSystem := by
    have h1 : Bijective (Sum.elim (fun k => .inr (.inr k)) (Sum.map .inl .inl) :
        η ⊕ ι₁ ⊕ κ₁ → (ι₁ ⊕ η') ⊕ κ₁ ⊕ η) := by
      refine ⟨?_, ?_⟩
      · rintro (i | (i | i)) (k | (k | k)) hik <;> cases hik <;> rfl
      · rintro ((i | i) | (i | i))
        exacts [⟨.inr (.inl i), rfl⟩, (IsEmpty.false i).elim, ⟨.inr (.inr i), rfl⟩, ⟨.inl i, rfl⟩]
    convert m₁.ends.isEndSystem.comp h1 using 2 with k
    rcases k with k | k | k <;> rfl

/-- The ends of the second part of a composite.  Those which are joined come first. -/
def Model.rightEnds (m₂ : R.Model) :
    m₂.bundle.Ends (Sum.elim (fun k => (K k).datum) (slice N₂ N₂'))
      (Sum.elim (fun _ => -1) (endSign ι₂ κ₂)) where
  endAt := Sum.rec (fun k => m₂.ends.endAt (.inl (.inr k)))
    (Sum.rec (fun i => m₂.ends.endAt (.inl (.inl i))) fun k => m₂.ends.endAt (.inr (.inl k)))
  sign_mul_self := by rintro (k | i | k) <;> simp [endSign]
  time := m₂.ends.time
  isEndSystem := by
    have h1 : Bijective (Sum.elim (fun k => .inl (.inr k)) (Sum.map .inl .inl) :
        η ⊕ ι₂ ⊕ κ₂ → (ι₂ ⊕ η) ⊕ κ₂ ⊕ η') := by
      refine ⟨?_, ?_⟩
      · rintro (i | (i | i)) (k | (k | k)) hik <;> cases hik <;> rfl
      · rintro ((i | i) | (i | i))
        exacts [⟨.inr (.inl i), rfl⟩, ⟨.inl i, rfl⟩, ⟨.inr (.inr i), rfl⟩, (IsEmpty.false i).elim]
    convert m₂.ends.isEndSystem.comp h1 using 2 with k
    rcases k with k | k | k <;> rfl

end Ends

/-- The ends of a composite: first those of the first part, then those of the second one. -/
def Model.outerEnds (m : X.Model) :
    m.bundle.Ends (Sum.elim (slice N₁ N₁') (slice N₂ N₂'))
      (Sum.elim (endSign ι₁ κ₁) (endSign ι₂ κ₂)) where
  endAt := Sum.rec
    (Sum.rec (fun i => m.ends.endAt (.inl (.inl i))) fun k => m.ends.endAt (.inr (.inl k)))
    (Sum.rec (fun i => m.ends.endAt (.inl (.inr i))) fun k => m.ends.endAt (.inr (.inr k)))
  sign_mul_self := by rintro ((i | k) | (i | k)) <;> simp [endSign]
  time := m.ends.time
  isEndSystem := by
    convert m.ends.isEndSystem.comp (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂).bijective using 2 with k
    rcases k with (k | k) | (k | k) <;> rfl

/-- The metric and the connection `m` on a composite have a neck of the length `2 r`, whose halves
are those of the parts. -/
structure Model.IsLongNeck (m : X.Model) (m₁ : L.Model) (m₂ : R.Model) {s : L.Space → ℝ}
    {s' : R.Space → ℝ} {r : ℝ} (Y : LongNeck m₁.frame s m₂.frame s' m.frame r) : Prop where
  isIdentification_left : m₁.bundle.toMetricBundle.IsIdentification m.bundle.toMetricBundle Y.left
  isIdentification_right : m₂.bundle.toMetricBundle.IsIdentification m.bundle.toMetricBundle Y.right
  incoming_inl (i : ι₁) (p : ℝ × (N₁ i).Space) : p.1 < 0 →
    (m.ends.endAt (.inl (.inl i))).map p = Y.left ((m₁.ends.endAt (.inl (.inl i))).map p)
  incoming_inr (i : ι₂) (p : ℝ × (N₂ i).Space) : p.1 < 0 →
    (m.ends.endAt (.inl (.inr i))).map p = Y.right ((m₂.ends.endAt (.inl (.inl i))).map p)
  outgoing_inl (k : κ₁) (p : ℝ × (N₁' k).Space) : 0 < p.1 →
    (m.ends.endAt (.inr (.inl k))).map p = Y.left ((m₁.ends.endAt (.inr (.inl k))).map p)
  outgoing_inr (k : κ₂) (p : ℝ × (N₂' k).Space) : 0 < p.1 →
    (m.ends.endAt (.inr (.inr k))).map p = Y.right ((m₂.ends.endAt (.inr (.inl k))).map p)

variable {left : OpenPartialHomeomorph L.Space X.Space}
  {right : OpenPartialHomeomorph R.Space X.Space}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) X.Space}
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) X.Space}

/-- **A composite consists of its parts** with metrics and connections which are products on the
ends. -/
theorem IsComposite.isJoin [IsEmpty η'] (h : X.IsComposite L R left right c c') (m₁ : L.Model)
    (m₂ : R.Model) : IsJoin X.bundle m₁.leftEnds m₂.rightEnds left right c where
  source_left := h.source_left
  source_right := h.source_right
  agreesAlong_left := by
    have h1 := m₁.agreesAlong.symm.trans h.agreesAlong_left
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  agreesAlong_right := by
    have h1 := m₂.agreesAlong.symm.trans h.agreesAlong_right
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  disjoint := h.disjoint
  mem_source_neck k y := by
    rw [(h.isNeck k).source_eq]
    exact ⟨by norm_num, mem_univ y⟩
  agreesAlong_neck k := (h.isNeck k).agreesAlong
  exists_neck_left k := by
    obtain ⟨r, hr⟩ := m₁.exists_outgoing (.inr k)
    refine ⟨max r 0, fun t ht y => ?_⟩
    have h1 : 0 < t := (le_max_right r 0).trans_lt ht
    have h2 := (h.isNeck k).apply_neg (1 + t)⁻¹ y (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))
    rw [one_div, inv_inv, add_sub_cancel_left] at h2
    exact h2.trans (congrArg left (hr (t, y) ((le_max_left r 0).trans_lt ht)).symm)
  exists_neck_right k := by
    obtain ⟨r, hr⟩ := m₂.exists_incoming (.inr k)
    refine ⟨max r 0, fun t ht y => ?_⟩
    have h1 : 0 < t := (le_max_right r 0).trans_lt ht
    have h2 := (h.isNeck k).apply_pos (1 + t)⁻¹ y (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith))
    rw [one_div, inv_inv, sub_add_cancel_left] at h2
    exact h2.trans (congrArg right (hr (-t, y) (neg_lt_neg ((le_max_left r 0).trans_lt ht))).symm)
  injective_neck := by
    have h1 (k : η) (y : (K k).Space) : (0, y) ∈ (c k).source := by
      rw [(h.isNeck k).source_eq]
      exact ⟨by norm_num, mem_univ y⟩
    rintro ⟨k, y⟩ ⟨l, z⟩ (hyz : c k (0, y) = c l (0, z))
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (h.disjoint_neck fun h => hkl (Sum.inl_injective h))
        ((c k).map_source (h1 k y)) (hyz ▸ (c l).map_source (h1 l z))
    obtain rfl : y = z := congrArg Prod.snd ((c k).injOn (h1 k y) (h1 k z) hyz)
    rfl
  compl_eq := by
    have h1 : (⋃ k, range fun y => c' k (0, y)) = ∅ := iUnion_of_empty _
    rw [h.compl_eq, h1, union_empty]
    rfl

variable {s : L.Space → ℝ} {s' : R.Space → ℝ} {r : ℝ}

/-- **Long necks on composites**: the joined ends and the others. -/
theorem IsComposite.exists_joinsEnds [IsEmpty η'] [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c') (m₁ : L.Model) (m₂ : R.Model)
    (hs : IsEndTime (fun k => (m₁.ends.toEnd (.inr (.inr k))).toEnd) s)
    (hs' : IsEndTime (fun k => (m₂.ends.toEnd (.inl (.inr k))).toEnd) s') (hr : 0 < r) :
    ∃ (m : X.Model) (Y : LongNeck m₁.frame s m₂.frame s' m.frame r),
      Y.JoinsEnds m.bundle m₁.leftEnds m₂.rightEnds ∧
        Y.HasOuterEnds m₁.leftEnds m₂.rightEnds m.outerEnds := by
  obtain ⟨T, F, Y, hY, hF, hl, hr'⟩ := (h.isJoin m₁ m₂).exists_joinsEnds hs hs' hr
  obtain ⟨W, hW⟩ := hY.exists_hasOuterEnds
  let V : F.Ends (slice (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')) (endSign _ _) :=
    { endAt := Sum.rec
        (Sum.rec (fun i => W.endAt (.inl (.inl i))) fun i => W.endAt (.inr (.inl i)))
        (Sum.rec (fun k => W.endAt (.inl (.inr k))) fun k => W.endAt (.inr (.inr k)))
      sign_mul_self := by rintro ((i | i) | (k | k)) <;> simp [endSign]
      time := W.time
      isEndSystem := by
        convert W.isEndSystem.comp (Equiv.sumSumSumComm ι₁ ι₂ κ₁ κ₂).bijective using 2 with k
        rcases k with (k | k) | (k | k) <;> rfl }
  have h1 (a : ι₁ ⊕ κ₁) (p) (hp : 0 < endSign ι₁ κ₁ a * p.1) :
      (W.endAt (.inl a)).map p = left ((m₁.leftEnds.endAt (.inr a)).map p) := by
    refine (hW.apply_left a p hp).trans (hl _ fun hx => ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (m₁.leftEnds.isEndSystem.disjoint (i := .inl k) (j := .inr a) (by simp))
      hk ((m₁.leftEnds.endAt (.inr a)).map.map_source
        (((m₁.leftEnds.endAt (.inr a)).mem_source_map p).2 hp))
  have h2 (a : ι₂ ⊕ κ₂) (p) (hp : 0 < endSign ι₂ κ₂ a * p.1) :
      (W.endAt (.inr a)).map p = right ((m₂.rightEnds.endAt (.inr a)).map p) := by
    refine (hW.apply_right a p hp).trans (hr' _ fun hx => ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (m₂.rightEnds.isEndSystem.disjoint (i := .inl k) (j := .inr a) (by simp))
      hk ((m₂.rightEnds.endAt (.inr a)).map.map_source
        (((m₂.rightEnds.endAt (.inr a)).mem_source_map p).2 hp))
  refine ⟨⟨T, F, hF, V, ?_, ?_⟩, Y, hY, ⟨?_, ?_⟩⟩
  · rintro (i | i)
    · obtain ⟨q, hq⟩ := m₁.exists_incoming (.inl i)
      refine ⟨max q 0, fun p hp => ?_⟩
      have hp' : p.1 < 0 := hp.trans_le (neg_nonpos.2 (le_max_right q 0))
      exact (h1 (.inl i) p (by simpa [endSign] using hp')).trans <| (congrArg left (hq p
        (hp.trans_le (neg_le_neg (le_max_left q 0))))).trans (h.incoming_inl i p hp').symm
    · obtain ⟨q, hq⟩ := m₂.exists_incoming (.inl i)
      refine ⟨max q 0, fun p hp => ?_⟩
      have hp' : p.1 < 0 := hp.trans_le (neg_nonpos.2 (le_max_right q 0))
      exact (h2 (.inl i) p (by simpa [endSign] using hp')).trans <| (congrArg right (hq p
        (hp.trans_le (neg_le_neg (le_max_left q 0))))).trans (h.incoming_inr i p hp').symm
  · rintro (k | k)
    · obtain ⟨q, hq⟩ := m₁.exists_outgoing (.inl k)
      refine ⟨max q 0, fun p hp => ?_⟩
      have hp' : 0 < p.1 := (le_max_right q 0).trans_lt hp
      exact (h1 (.inr k) p (by simpa [endSign] using hp')).trans <| (congrArg left (hq p
        ((le_max_left q 0).trans_lt hp))).trans (h.outgoing_inl k p hp').symm
    · obtain ⟨q, hq⟩ := m₂.exists_outgoing (.inl k)
      refine ⟨max q 0, fun p hp => ?_⟩
      have hp' : 0 < p.1 := (le_max_right q 0).trans_lt hp
      exact (h2 (.inr k) p (by simpa [endSign] using hp')).trans <| (congrArg right (hq p
        ((le_max_left q 0).trans_lt hp))).trans (h.outgoing_inr k p hp').symm
  · rintro (i | k) p hp
    exacts [hW.apply_left (.inl i) p hp, hW.apply_left (.inr k) p hp]
  · rintro (i | k) p hp
    exacts [hW.apply_right (.inl i) p hp, hW.apply_right (.inr k) p hp]

/-- **Long necks on composites.** -/
theorem IsComposite.exists_isLongNeck [IsEmpty η'] [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c') (m₁ : L.Model) (m₂ : R.Model)
    (hs : IsEndTime (fun k => (m₁.ends.toEnd (.inr (.inr k))).toEnd) s)
    (hs' : IsEndTime (fun k => (m₂.ends.toEnd (.inl (.inr k))).toEnd) s') (hr : 0 < r) :
    ∃ (m : X.Model) (Y : LongNeck m₁.frame s m₂.frame s' m.frame r), m.IsLongNeck m₁ m₂ Y := by
  obtain ⟨m, Y, hY, hW⟩ := h.exists_joinsEnds m₁ m₂ hs hs' hr
  exact ⟨m, Y, hY.isIdentification_left, hY.isIdentification_right,
    fun i p hp => hW.apply_left (.inl i) p (by simpa [endSign] using hp),
    fun i p hp => hW.apply_right (.inl i) p (by simpa [endSign] using hp),
    fun k p hp => hW.apply_left (.inr k) p (by simpa [endSign] using hp),
    fun k p hp => hW.apply_right (.inr k) p (by simpa [endSign] using hp)⟩

end Bordism

end FurtherProofs.InstantonKnot

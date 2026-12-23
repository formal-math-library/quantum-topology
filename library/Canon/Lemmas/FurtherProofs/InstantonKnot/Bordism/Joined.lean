/-
Bordisms which follow each other in a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Datum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterEnds

/-!
# Bordisms which follow each other

The outgoing ends of a part of a four-manifold are the incoming ends of the next part.  Metrics and
connections on both parts which are products on the ends give such a metric and a connection on
their union, with necks of any length between the parts.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.outgoing`: the ends of a bordism, first the
  outgoing ones.
* `FurtherProofs.InstantonKnot.Bordism.AreAdjacent F c U V W`: the parts `U` and `V` of a
  four-manifold follow each other, and `W` is their union.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.isJoin`: the union consists of its parts.
* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.exists_joinsEnds`: the long necks.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

open Join

variable {ι κ η : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (W : F.Ends (slice N N') (endSign ι κ))

/-- The ends of a bordism in another order: the outgoing ones come first. -/
def _root_.FurtherProofs.InstantonKnot.QuaternionBundle.Ends.outgoing :
    F.Ends (Sum.elim (fun k => (N' k).datum) fun i => (N i).datum)
      (Sum.elim (fun _ => 1) fun _ => -1) where
  endAt := Sum.rec (fun k => W.endAt (.inr k)) fun i => W.endAt (.inl i)
  sign_mul_self := by rintro (k | i) <;> simp
  time := W.time
  isEndSystem := by
    convert W.isEndSystem.comp (Equiv.sumComm κ ι).bijective using 2 with k
    rcases k with k | k <;> rfl

theorem _root_.FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isReindexed_outgoing :
    W.outgoing.IsReindexed W (.sumComm κ ι) := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> rintro (k | i) <;> rfl

theorem _root_.FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isReindexed_swap_outgoing :
    W.outgoing.swap.IsReindexed W (.refl _) := by
  refine ⟨?_, ?_, rfl, ?_⟩ <;> rintro (k | i) <;> rfl

end Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {X : Bordism N N'} {L : Bordism N K} {R : Bordism K N'}
  {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M} {W U V : Set M}
  {a : OpenPartialHomeomorph X.Space M} {b : OpenPartialHomeomorph L.Space M}
  {b' : OpenPartialHomeomorph R.Space M}

/-- The parts `U` and `V` of a four-manifold follow each other, and `W` consists of them and of the
middle slices of the necks `c` between them. -/
structure AreAdjacent (F : QuaternionBundle T)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M) (U V W : Set M) : Prop where
  disjoint : Disjoint U V
  left_subset : U ⊆ W
  right_subset : V ⊆ W
  sdiff_eq : W \ (U ∪ V) = ⋃ k, range fun y => c k (0, y)
  source_eq (k : η) : (c k).source = Ioo (-1) 1 ×ˢ univ
  agreesAlong (k : η) : (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k)
  pairwise_disjoint : Pairwise (onFun Disjoint fun k => (c k).target)

/-- **The union of two parts** which follow each other consists of them, with metrics and
connections which are products on the ends. -/
theorem IsEmbedded.isJoin (hX : X.IsEmbedded F W e e' a)
    (hL : L.IsEmbedded F U e (fun k => lateEnd (c k)) b)
    (hR : R.IsEmbedded F V (fun k => earlyEnd (c k)) e' b') (h : AreAdjacent F c U V W)
    (m₁ : L.Model) (m₂ : R.Model) :
    IsJoin X.bundle m₁.ends.outgoing m₂.ends.outgoing.swap (b.trans a.symm) (b'.trans a.symm)
      fun k => (c k).trans a.symm := by
  have hb (x : L.Space) : b x ∈ U := hL.target_eq ▸ b.map_source (hL.source_eq ▸ mem_univ x)
  have hb' (x : R.Space) : b' x ∈ V := hR.target_eq ▸ b'.map_source (hR.source_eq ▸ mem_univ x)
  have hau (x : X.Space) : x ∈ a.source := hX.source_eq ▸ mem_univ x
  have hs0 (k : η) (y : (K k).Space) : (0, y) ∈ (c k).source :=
    h.source_eq k ▸ ⟨by norm_num, mem_univ y⟩
  have hW0 (k : η) (y : (K k).Space) : c k (0, y) ∈ a.target := by
    rw [hX.target_eq]
    exact (h.sdiff_eq.ge (mem_iUnion.2 ⟨k, y, rfl⟩)).1
  have htarget {Q : Type} [TopologicalSpace Q] (f : OpenPartialHomeomorph Q M) :
      (f.trans a.symm).target = a ⁻¹' f.target := by
    show a.source ∩ a ⁻¹' f.target = _
    rw [hX.source_eq, univ_inter]
  have h2 (x : X.Space) (z : M) (hz : z ∈ a.target) : a.symm z = x ↔ z = a x :=
    ⟨fun h => h ▸ (a.right_inv hz).symm, fun h => h ▸ a.left_inv (hau x)⟩
  have ha := hX.agreesAlong.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, fun k y => ⟨hs0 k y, hW0 k y⟩, fun k => (h.agreesAlong k).trans ha,
    fun k => ?_, fun k => ?_, ?_, ?_⟩
  · exact eq_univ_of_forall fun x =>
      ⟨hL.source_eq.ge trivial, hX.target_eq.ge (h.left_subset (hb x))⟩
  · exact eq_univ_of_forall fun x =>
      ⟨hR.source_eq.ge trivial, hX.target_eq.ge (h.right_subset (hb' x))⟩
  · have h1 := m₁.agreesAlong.symm.trans (hL.agreesAlong.trans ha)
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  · have h1 := m₂.agreesAlong.symm.trans (hR.agreesAlong.trans ha)
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  · rw [htarget, htarget, hL.target_eq, hR.target_eq]
    exact h.disjoint.preimage a
  · obtain ⟨q, hq⟩ := m₁.exists_outgoing k
    refine ⟨max q 0, fun t ht y => congrArg a.symm ?_⟩
    exact (hL.outgoing k (t, y) ((le_max_right q 0).trans_lt ht)).symm.trans
      (congrArg b (hq (t, y) ((le_max_left q 0).trans_lt ht)).symm)
  · obtain ⟨q, hq⟩ := m₂.exists_incoming k
    refine ⟨max q 0, fun t ht y => congrArg a.symm ?_⟩
    have h1 := hR.incoming k (-t, y) (neg_neg_of_pos ((le_max_right q 0).trans_lt ht))
    rw [earlyEnd_apply, sub_neg_eq_add] at h1
    exact h1.symm.trans (congrArg b' (hq (-t, y) (neg_lt_neg ((le_max_left q 0).trans_lt ht))).symm)
  · rintro ⟨k, y⟩ ⟨l, z⟩ (hyz : a.symm (c k (0, y)) = a.symm (c l (0, z)))
    replace hyz := a.symm.injOn (hW0 k y) (hW0 l z) hyz
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (h.pairwise_disjoint hkl) ((c k).map_source (hs0 k y))
        (hyz ▸ (c l).map_source (hs0 l z))
    obtain rfl : y = z := congrArg Prod.snd ((c k).injOn (hs0 k y) (hs0 k z) hyz)
    rfl
  · rw [htarget, htarget, hL.target_eq, hR.target_eq]
    ext x
    have h1 : a x ∈ W := hX.target_eq ▸ a.map_source (hau x)
    have h5 := congrArg (a x ∈ ·) h.sdiff_eq
    simp only [mem_sdiff, h1, true_and, mem_union, mem_iUnion, mem_range, eq_iff_iff] at h5
    simp only [mem_compl_iff, mem_union, mem_preimage, mem_iUnion, mem_range, h5]
    exact exists_congr fun k => exists_congr fun y => (h2 x _ (hW0 k y)).symm

/-- **Long necks between parts** which follow each other.  Off the joined ends the parts lie in the
four-manifold where they were. -/
theorem IsEmbedded.exists_joinsEnds [Nonempty L.Space] [Nonempty R.Space]
    (hX : X.IsEmbedded F W e e' a) (hL : L.IsEmbedded F U e (fun k => lateEnd (c k)) b)
    (hR : R.IsEmbedded F V (fun k => earlyEnd (c k)) e' b') (h : AreAdjacent F c U V W)
    (m₁ : L.Model) (m₂ : R.Model) {s : L.Space → ℝ} {s' : R.Space → ℝ} {r : ℝ}
    (h₁ : IsEndTime (fun k => (m₁.ends.outgoing.toEnd (.inl k)).toEnd) s)
    (h₂ : IsEndTime (fun k => (m₂.ends.outgoing.swap.toEnd (.inl k)).toEnd) s') (hr : 0 < r) :
    ∃ (m : X.Model) (Y : LongNeck m₁.frame s m₂.frame s' m.frame r),
      Y.JoinsEnds m.bundle m₁.ends.outgoing m₂.ends.outgoing.swap ∧
      Y.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m.ends.outgoing.swap ∧
      (∀ x ∉ ⋃ k, (m₁.ends.endAt (.inr k)).map.target, a (Y.left x) = b x) ∧
        ∀ x ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target, a (Y.right x) = b' x := by
  obtain ⟨T, F, Y, hY, hF, hl, hr'⟩ :=
    (hX.isJoin hL hR h m₁ m₂).exists_joinsEnds h₁ h₂ hr
  obtain ⟨V, hV⟩ := hY.exists_hasOuterEnds
  have hau (x : X.Space) : x ∈ a.source := hX.source_eq ▸ mem_univ x
  have ha {z : M} (hz : z ∈ W) : a (a.symm z) = z := a.right_inv (hX.target_eq ▸ hz)
  have hl' (x) (hx : x ∉ ⋃ k, (m₁.ends.endAt (.inr k)).map.target) : a (Y.left x) = b x :=
    (congrArg a (hl x hx)).trans
      (ha (h.left_subset (hL.target_eq ▸ b.map_source (hL.source_eq ▸ trivial))))
  have hr₁ (x) (hx : x ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target) : a (Y.right x) = b' x :=
    (congrArg a (hr' x hx)).trans
      (ha (h.right_subset (hR.target_eq ▸ b'.map_source (hR.source_eq ▸ trivial))))
  refine ⟨⟨T, F, hF,
    { endAt := Sum.rec (fun i => V.endAt (.inl i)) fun k => V.endAt (.inr k)
      sign_mul_self := by rintro (i | k) <;> simp [endSign]
      time := V.time
      isEndSystem := by
        refine Eq.mp (congrArg _ (funext ?_)) V.isEndSystem
        rintro (i | k) <;> rfl }, fun i => ?_, fun k => ?_⟩, Y, hY,
    ⟨fun i p hp => hV.apply_left i p hp, fun k p hp => hV.apply_right k p hp⟩, hl', hr₁⟩
  · obtain ⟨q, hq⟩ := m₁.exists_incoming i
    refine ⟨max q 0, fun p hp => ?_⟩
    have hp' : p.1 < 0 := hp.trans_le (neg_nonpos.2 (le_max_right q 0))
    refine (hV.apply_left i p (by simpa using hp')).trans (a.injOn (hau _) (hau _)
      ((hl' _ fun h => ?_).trans ((congrArg b (hq p
        (hp.trans_le (neg_le_neg (le_max_left q 0))))).trans
          ((hL.incoming i p hp').trans (hX.incoming i p hp').symm))))
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (m₁.ends.isEndSystem.disjoint (i := .inr k) (j := .inl i) (by simp)) hk
      ((m₁.ends.endAt (.inl i)).map.map_source (((m₁.ends.endAt (.inl i)).mem_source_map p).2
        (by simpa [endSign] using hp')))
  · obtain ⟨q, hq⟩ := m₂.exists_outgoing k
    refine ⟨max q 0, fun p hp => ?_⟩
    have hp' : 0 < p.1 := (le_max_right q 0).trans_lt hp
    refine (hV.apply_right k p (by simpa using hp')).trans (a.injOn (hau _) (hau _)
      ((hr₁ _ fun h => ?_).trans ((congrArg b' (hq p ((le_max_left q 0).trans_lt hp))).trans
        ((hR.outgoing k p hp').trans (hX.outgoing k p hp').symm))))
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (m₂.ends.isEndSystem.disjoint (i := .inl i) (j := .inr k) (by simp)) hi
      ((m₂.ends.endAt (.inr k)).map.map_source (((m₂.ends.endAt (.inr k)).mem_source_map p).2
        (by simpa [endSign] using hp')))

end FurtherProofs.InstantonKnot.Bordism

/-
Bordisms cut along closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Part
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks

/-!
# Cutting a bordism

A bordism is cut along the slices in the middle of necks.  Both parts are bordisms, with new ends in
place of the halves of the necks.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.IsCut X c c' U V`: a bordism with necks, and its parts.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsEmbedded.isComposite`: two parts of a four-manifold which
  meet in necks make up a composite.
* `FurtherProofs.InstantonKnot.Bordism.IsCut.exists_isComposite`: a bordism with necks is a
  composite.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Join

/-! ### The bundle at the new ends -/

private theorem contDiffOn_inv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s : Set ℝ}
    (h : ∀ t ∈ s, f t ≠ 0) : ContDiffOn ℝ ∞ (fun t => (f t)⁻¹) s := hf.contDiffOn.inv h

private theorem agreesAlong_lateTime (K : FloerSlice) : K.bundle.cylinder.AgreesAlong
    K.bundle.cylinder.toMetricBundle (lateTime.prod (.refl K.Space)) := by
  have h0 (t : ℝ) (ht : t ∈ lateTime.source) : 1 + t ≠ 0 := by
    have : 0 < t := ht
    positivity
  have h1 (s : ℝ) (hs : s ∈ lateTime.target) : s ≠ 0 := hs.2.ne
  refine (MetricBundle.AgreesAlong.refl K.bundle.toMetricBundle).prod
    (contDiffOn_inv (contDiff_const.add contDiff_id) h0).neg
    ((contDiffOn_inv contDiff_id h1).neg.sub contDiffOn_const) fun t ht => ?_
  have h2 : HasDerivAt lateTime (- -(1 / (1 + t) ^ 2)) t := by
    have h3 := (((hasDerivAt_id t).const_add 1).inv (h0 t ht)).neg
    exact h3.congr_deriv (by simp [neg_div])
  rw [h2.deriv, neg_neg]
  have := sq_pos_of_ne_zero (h0 t ht)
  positivity

private theorem agreesAlong_earlyTime (K : FloerSlice) : K.bundle.cylinder.AgreesAlong
    K.bundle.cylinder.toMetricBundle (earlyTime.prod (.refl K.Space)) := by
  have h0 (t : ℝ) (ht : t ∈ earlyTime.source) : 1 - t ≠ 0 := by
    have : t < 0 := ht
    exact (by linarith : 0 < 1 - t).ne'
  have h1 (s : ℝ) (hs : s ∈ earlyTime.target) : s ≠ 0 := hs.1.ne'
  refine (MetricBundle.AgreesAlong.refl K.bundle.toMetricBundle).prod
    (contDiffOn_inv (contDiff_const.sub contDiff_id) h0)
    (contDiffOn_const.sub (contDiffOn_inv contDiff_id h1)) fun t ht => ?_
  have h2 : HasDerivAt earlyTime (1 / (1 - t) ^ 2) t :=
    (((hasDerivAt_id t).const_sub 1).inv (h0 t ht)).congr_deriv (by simp)
  rw [h2.deriv]
  have := sq_pos_of_ne_zero (h0 t ht)
  positivity

section Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

theorem agreesAlong_lateEnd {K : FloerSlice} {c : OpenPartialHomeomorph (ℝ × K.Space) M}
    (h : K.bundle.cylinder.AgreesAlong F.toMetricBundle c) :
    K.bundle.cylinder.AgreesAlong F.toMetricBundle (lateEnd c) :=
  (agreesAlong_lateTime K).trans h

theorem agreesAlong_earlyEnd {K : FloerSlice} {c : OpenPartialHomeomorph (ℝ × K.Space) M}
    (h : K.bundle.cylinder.AgreesAlong F.toMetricBundle c) :
    K.bundle.cylinder.AgreesAlong F.toMetricBundle (earlyEnd c) :=
  (agreesAlong_earlyTime K).trans h

/-! ### Composites -/

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}

/-- **Two parts of a four-manifold which meet in necks** make up a composite. -/
theorem Bordism.IsEmbedded.isComposite {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (Sum.elim N₁ N₂ i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (Sum.elim N₁' N₂' k).Space) M}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) M} {W U V : Set M}
    {a : OpenPartialHomeomorph X.Space M} {b : OpenPartialHomeomorph L.Space M}
    {b' : OpenPartialHomeomorph R.Space M} (hX : X.IsEmbedded F W e e' a)
    (hL : L.IsEmbedded F U (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd (c' k))
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) b)
    (hR : R.IsEmbedded F V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd (c' k)) b')
    (hUV : Disjoint U V) (hUW : U ⊆ W) (hVW : V ⊆ W)
    (hW : W \ (U ∪ V) = (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y))
    (hs : ∀ k, (c k).source = Ioo (-1) 1 ×ˢ univ) (hs' : ∀ k, (c' k).source = Ioo (-1) 1 ×ˢ univ)
    (hc : ∀ k, (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k))
    (hc' : ∀ k, (K' k).bundle.cylinder.AgreesAlong F.toMetricBundle (c' k))
    (hd : Pairwise (onFun Disjoint (Sum.elim (fun k => (c k).target) fun k => (c' k).target))) :
    X.IsComposite L R (b.trans a.symm) (b'.trans a.symm) (fun k => (c k).trans a.symm)
      fun k => (c' k).trans a.symm := by
  have hb (x : L.Space) : b x ∈ U := hL.target_eq ▸ b.map_source (hL.source_eq ▸ mem_univ x)
  have hb' (x : R.Space) : b' x ∈ V := hR.target_eq ▸ b'.map_source (hR.source_eq ▸ mem_univ x)
  have hlate {K : FloerSlice} {d : OpenPartialHomeomorph (ℝ × K.Space) M} (t : ℝ)
      (y : K.Space) : d (-t, y) = lateEnd d (1 / t - 1, y) := by simp [lateEnd_apply]
  have hearly {K : FloerSlice} {d : OpenPartialHomeomorph (ℝ × K.Space) M} (t : ℝ)
      (y : K.Space) : d (t, y) = earlyEnd d (1 - 1 / t, y) := by simp [earlyEnd_apply]
  have hleft (k : η) (t : ℝ) (y : (K k).Space) (h0 : 0 < t) (h1 : t < 1) :
      c k (-t, y) = b (L.outgoing (.inr k) (1 / t - 1, y)) :=
    (hlate t y).trans (hL.outgoing (.inr k) _ (sub_pos.2 (one_lt_one_div h0 h1))).symm
  have hright (k : η) (t : ℝ) (y : (K k).Space) (h0 : 0 < t) (h1 : t < 1) :
      c k (t, y) = b' (R.incoming (.inr k) (1 - 1 / t, y)) :=
    (hearly t y).trans (hR.incoming (.inr k) _ (sub_neg.2 (one_lt_one_div h0 h1))).symm
  have hright' (k : η') (t : ℝ) (y : (K' k).Space) (h0 : 0 < t) (h1 : t < 1) :
      c' k (-t, y) = b' (R.outgoing (.inr k) (1 / t - 1, y)) :=
    (hlate t y).trans (hR.outgoing (.inr k) _ (sub_pos.2 (one_lt_one_div h0 h1))).symm
  have hleft' (k : η') (t : ℝ) (y : (K' k).Space) (h0 : 0 < t) (h1 : t < 1) :
      c' k (t, y) = b (L.incoming (.inr k) (1 - 1 / t, y)) :=
    (hearly t y).trans (hL.incoming (.inr k) _ (sub_neg.2 (one_lt_one_div h0 h1))).symm
  have hcW (k : η) (p : ℝ × (K k).Space) (hp : p ∈ (c k).source) : c k p ∈ a.target := by
    obtain ⟨t, y⟩ := p
    rw [hs] at hp
    rw [hX.target_eq]
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [← neg_neg t, hleft k _ y (neg_pos.2 h) (neg_lt.1 hp.1.1)]
      exact hUW (hb _)
    · exact (hW.ge (.inl (mem_iUnion.2 ⟨k, y, rfl⟩))).1
    · rw [hright k t y h hp.1.2]
      exact hVW (hb' _)
  have hcW' (k : η') (p : ℝ × (K' k).Space) (hp : p ∈ (c' k).source) : c' k p ∈ a.target := by
    obtain ⟨t, y⟩ := p
    rw [hs'] at hp
    rw [hX.target_eq]
    rcases lt_trichotomy t 0 with h | rfl | h
    · rw [← neg_neg t, hright' k _ y (neg_pos.2 h) (neg_lt.1 hp.1.1)]
      exact hVW (hb' _)
    · exact (hW.ge (.inr (mem_iUnion.2 ⟨k, y, rfl⟩))).1
    · rw [hleft' k t y h hp.1.2]
      exact hUW (hb _)
  have hau (x : X.Space) : x ∈ a.source := hX.source_eq ▸ mem_univ x
  have htarget {Q : Type} [TopologicalSpace Q] (f : OpenPartialHomeomorph Q M) :
      (f.trans a.symm).target = a ⁻¹' f.target := by
    show a.source ∩ a ⁻¹' f.target = _
    rw [hX.source_eq, univ_inter]
  have ha := hX.agreesAlong.symm
  refine ⟨?_, ?_, hL.agreesAlong.trans ha, hR.agreesAlong.trans ha, ?_,
    fun k => ⟨?_, (hc k).trans ha, fun t y h0 h1 => ?_, fun t y h0 h1 => ?_⟩,
    fun k => ⟨?_, (hc' k).trans ha, fun t y h0 h1 => ?_, fun t y h0 h1 => ?_⟩,
    fun i j hij => ?_, ?_, fun i p hp => ?_, fun i p hp => ?_, fun k p hp => ?_, fun k p hp => ?_⟩
  · exact eq_univ_of_forall fun x => ⟨hL.source_eq.ge trivial, hX.target_eq.ge (hUW (hb x))⟩
  · exact eq_univ_of_forall fun x => ⟨hR.source_eq.ge trivial, hX.target_eq.ge (hVW (hb' x))⟩
  · rw [htarget, htarget, hL.target_eq, hR.target_eq]
    exact hUV.preimage a
  · exact (inter_eq_left.2 (hcW k)).trans (hs k)
  · exact congrArg a.symm (hleft k t y h0 h1)
  · exact congrArg a.symm (hright k t y h0 h1)
  · exact (inter_eq_left.2 (hcW' k)).trans (hs' k)
  · exact congrArg a.symm (hright' k t y h0 h1)
  · exact congrArg a.symm (hleft' k t y h0 h1)
  · have h1 := (hd hij).preimage a
    rcases i with i | i <;> rcases j with j | j <;> simpa only [onFun, Sum.elim_inl,
      Sum.elim_inr, htarget] using h1
  · rw [htarget, htarget, hL.target_eq, hR.target_eq]
    ext x
    have h1 : a x ∈ W := hX.target_eq ▸ a.map_source (hau x)
    have h2 (z : M) (hz : z ∈ a.target) : a.symm z = x ↔ z = a x :=
      ⟨fun h => h ▸ (a.right_inv hz).symm, fun h => h ▸ a.left_inv (hau x)⟩
    have h3 (k : η) (y : (K k).Space) : a.symm (c k (0, y)) = x ↔ c k (0, y) = a x :=
      h2 _ (hcW k _ (by simp [hs]))
    have h4 (k : η') (y : (K' k).Space) : a.symm (c' k (0, y)) = x ↔ c' k (0, y) = a x :=
      h2 _ (hcW' k _ (by simp [hs']))
    have h5 := congrArg (a x ∈ ·) hW
    simp only [mem_sdiff, h1, true_and, mem_union, mem_iUnion, mem_range, eq_iff_iff] at h5
    simp only [mem_compl_iff, mem_union, mem_preimage, mem_iUnion, mem_range, h5,
      OpenPartialHomeomorph.coe_trans, comp_apply, h3, h4]
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.incoming (.inl i) p hp).trans (hL.incoming (.inl i) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.incoming (.inr i) p hp).trans (hR.incoming (.inl i) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.outgoing (.inl k) p hp).trans (hL.outgoing (.inl k) p hp).symm))
  · exact (a.left_inv (hau _)).symm.trans (congrArg a.symm
      ((hX.outgoing (.inr k) p hp).trans (hR.outgoing (.inl k) p hp).symm))

end Composite

/-! ### The parts -/

section Side

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {ι κ η η' : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {K' : η' → FloerSlice}

/-- The old ends `e` and `e'` of the open part `U` of a four-manifold with necks. -/
private structure IsSide (F : QuaternionBundle T) (U : Set M)
    (e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M)
    (e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M)
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) M) : Prop where
  source_incoming (i : ι) : (e i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (e' k).source = {p | 0 < p.1}
  agreesAlong_incoming (i : ι) : (N i).bundle.cylinder.AgreesAlong F.toMetricBundle (e i)
  agreesAlong_outgoing (k : κ) : (N' k).bundle.cylinder.AgreesAlong F.toMetricBundle (e' k)
  target_incoming (i : ι) : (e i).target ⊆ U
  target_outgoing (k : κ) : (e' k).target ⊆ U
  isClosed_incoming (i : ι) : IsClosed (e i '' {p | p.1 ≤ -1})
  isClosed_outgoing (k : κ) : IsClosed (e' k '' {p | 1 ≤ p.1})
  agreesAlong (k : η) : (K k).bundle.cylinder.AgreesAlong F.toMetricBundle (c k)
  agreesAlong' (k : η') : (K' k).bundle.cylinder.AgreesAlong F.toMetricBundle (c' k)
  disjoint_end : Pairwise (onFun Disjoint (Sum.elim
    (Sum.elim (fun i => (e i).target) fun k => (c' k).target)
    (Sum.elim (fun k => (e' k).target) fun k => (c k).target)))
  exists_isCompact (r : ℝ) : 0 ≤ r → ∃ D, IsCompact D ∧ ∀ x ∈ U, x ∈ D ↔
    x ∉ (⋃ i, e i '' {p | p.1 < -r}) ∪ ⋃ k, e' k '' {p | r < p.1}
  exists_mem (x : M) : connectedComponent x ⊆ U → ∃ y ∈ connectedComponent x,
    (∃ i, y ∈ (e i).target) ∨ ∃ k, y ∈ (e' k).target

/-- The ends of the part `U`. -/
private theorem IsSide.isPart [T2Space M] {F : QuaternionBundle T} {U V : Set M}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) M} (h : IsSide F U e e' c c')
    (hc : Join.IsCut c c' U V) : IsFragment F U (N := Sum.elim N K') (N' := Sum.elim N' K)
      (Sum.rec e fun k => earlyEnd (c' k)) (Sum.rec e' fun k => lateEnd (c k)) where
  isOpen := hc.isOpen_left
  source_incoming := Sum.rec h.source_incoming fun k => source_earlyEnd (hc.source_eq' k)
  source_outgoing := Sum.rec h.source_outgoing fun k => source_lateEnd (hc.source_eq k)
  agreesAlong_incoming := Sum.rec h.agreesAlong_incoming fun k =>
    agreesAlong_earlyEnd (h.agreesAlong' k)
  agreesAlong_outgoing := Sum.rec h.agreesAlong_outgoing fun k =>
    agreesAlong_lateEnd (h.agreesAlong k)
  target_incoming := Sum.rec h.target_incoming fun k x hx => by
    obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_earlyEnd (hc.source_eq' k)).1 hx
    exact hc.mem_left' k t y h1 h2
  target_outgoing := Sum.rec h.target_outgoing fun k x hx => by
    obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_lateEnd (hc.source_eq k)).1 hx
    exact hc.mem_left k t y h1 h2
  isClosed_incoming := Sum.rec (fun i => (h.isClosed_incoming i).preimage continuous_subtype_val)
    fun k => hc.isClosed_early k
  isClosed_outgoing := Sum.rec (fun k => (h.isClosed_outgoing k).preimage continuous_subtype_val)
    fun k => hc.isClosed_late k
  disjoint := by
    have h1 (i : (ι ⊕ η') ⊕ (κ ⊕ η)) : Sum.elim
        (fun i : ι ⊕ η' => (Sum.rec e (fun k => earlyEnd (c' k)) i :
          OpenPartialHomeomorph (ℝ × (Sum.elim N K' i).Space) M).target)
        (fun k : κ ⊕ η => (Sum.rec e' (fun k => lateEnd (c k)) k :
          OpenPartialHomeomorph (ℝ × (Sum.elim N' K k).Space) M).target) i ⊆
        Sum.elim (Sum.elim (fun i => (e i).target) fun k => (c' k).target)
          (Sum.elim (fun k => (e' k).target) fun k => (c k).target) i := by
      rcases i with (i | i) | (i | i)
      exacts [subset_rfl, inter_subset_left, subset_rfl, inter_subset_left]
    exact fun i j hij => (h.disjoint_end hij).mono (h1 i) (h1 j)
  isCompact r hr := by
    obtain ⟨D, hD, h1⟩ := h.exists_isCompact r hr
    convert hc.isCompact hD hr using 1
    ext x
    rw [iUnion_sum, iUnion_sum]
    constructor
    · rintro ⟨hx, h2⟩
      exact ⟨⟨(h1 x hx).2 fun h3 => h2 (h3.imp .inl .inl), hx⟩, fun h3 => h2 (h3.imp .inr .inr)⟩
    · rintro ⟨⟨hxD, hx⟩, h2⟩
      refine ⟨hx, fun h3 => ?_⟩
      rcases h3 with (h3 | h3) | h3 | h3
      exacts [(h1 x hx).1 hxD (.inl h3), h2 (.inl h3), (h1 x hx).1 hxD (.inr h3), h2 (.inr h3)]
  exists_mem_target x hx := by
    have : LocallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
      inferInstanceAs (LocallyConnectedSpace (ℝ × EuclideanSpace ℝ (Fin 3)))
    have := ChartedSpace.locallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M
    rcases hc.exists_mem hx with h1 | ⟨y, hy, ⟨k, h1⟩ | ⟨k, h1⟩⟩
    · obtain ⟨y, hy, ⟨i, h2⟩ | ⟨k, h2⟩⟩ :=
        h.exists_mem x (h1.trans (connectedComponentIn_subset U x))
      exacts [⟨y, h1 hy, .inl ⟨.inl i, h2⟩⟩, ⟨y, h1 hy, .inr ⟨.inl k, h2⟩⟩]
    · exact ⟨y, hy, .inl ⟨.inr k, h1⟩⟩
    · exact ⟨y, hy, .inr ⟨.inr k, h1⟩⟩

end Side

/-! ### Cutting -/

namespace Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}

/-- The bordism `X` has necks `c` which lead from the open part `U` to the open part `V`, and `c'`
which lead back.  The slices in their middles are the rest. -/
structure IsCut (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) X.Space)
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) X.Space) (U V : Set X.Space) : Prop
    extends Join.IsCut c c' U V where
  nonempty_left : U.Nonempty
  nonempty_right : V.Nonempty
  agreesAlong (k : η) : (K k).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (c k)
  agreesAlong' (k : η') : (K' k).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (c' k)
  /-- The necks and the ends are disjoint. -/
  disjoint_neck : Pairwise (onFun Disjoint
    (Sum.elim (Sum.elim (fun k => (c k).target) fun k => (c' k).target) X.target))
  incoming_inl (i : ι₁) : (X.incoming (.inl i)).target ⊆ U
  incoming_inr (i : ι₂) : (X.incoming (.inr i)).target ⊆ V
  outgoing_inl (k : κ₁) : (X.outgoing (.inl k)).target ⊆ U
  outgoing_inr (k : κ₂) : (X.outgoing (.inr k)).target ⊆ V

namespace IsCut

variable {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) X.Space}
  {c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) X.Space} {U V : Set X.Space}

private theorem isSide (h : X.IsCut c c' U V) : IsSide X.bundle U
    (fun i => X.incoming (.inl i)) (fun k => X.outgoing (.inl k)) c c' where
  source_incoming i := X.source_incoming (.inl i)
  source_outgoing k := X.source_outgoing (.inl k)
  agreesAlong_incoming i := X.agreesAlong_incoming (.inl i)
  agreesAlong_outgoing k := X.agreesAlong_outgoing (.inl k)
  target_incoming := h.incoming_inl
  target_outgoing := h.outgoing_inl
  isClosed_incoming i := X.isClosed_incoming (.inl i)
  isClosed_outgoing k := X.isClosed_outgoing (.inl k)
  agreesAlong := h.agreesAlong
  agreesAlong' := h.agreesAlong'
  disjoint_end := by
    let f : (ι₁ ⊕ η') ⊕ (κ₁ ⊕ η) → (η ⊕ η') ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂)) :=
      Sum.elim (Sum.elim (fun i => .inr (.inl (.inl i))) fun k => .inl (.inr k))
        (Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (.inl k))
    have hf : Injective f := by
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;> simp_all [f]
    rintro i j hij
    have h1 := h.disjoint_neck (hf.ne hij)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> exact h1
  exists_isCompact r hr := ⟨_, X.isCompact r hr, fun x hx => by
    have h1 (i : ι₂) : x ∉ X.incoming (.inr i) '' {p | p.1 < -r} := fun ⟨p, hp, h2⟩ =>
      disjoint_left.1 h.disjoint hx (h.incoming_inr i (h2 ▸ (X.incoming _).map_source
        (X.source_incoming _ ▸ (show p.1 < -r from hp).trans_le (neg_nonpos.2 hr))))
    have h2 (k : κ₂) : x ∉ X.outgoing (.inr k) '' {p | r < p.1} := fun ⟨p, hp, h2⟩ =>
      disjoint_left.1 h.disjoint hx (h.outgoing_inr k (h2 ▸ (X.outgoing _).map_source
        (X.source_outgoing _ ▸ hr.trans_lt hp)))
    rw [iUnion_sum, iUnion_sum]
    simp only [mem_compl_iff, mem_union, mem_iUnion, h1, h2, exists_false, or_false]⟩
  exists_mem x hx := by
    obtain ⟨y, hy, ⟨i | i, h1⟩ | ⟨k | k, h1⟩⟩ := X.exists_mem_target x
    exacts [⟨y, hy, .inl ⟨i, h1⟩⟩,
      absurd (h.incoming_inr i h1) (disjoint_left.1 h.disjoint (hx hy)),
      ⟨y, hy, .inr ⟨k, h1⟩⟩, absurd (h.outgoing_inr k h1) (disjoint_left.1 h.disjoint (hx hy))]

private theorem isSide' (h : X.IsCut c c' U V) : IsSide X.bundle V
    (fun i => X.incoming (.inr i)) (fun k => X.outgoing (.inr k)) c' c where
  source_incoming i := X.source_incoming (.inr i)
  source_outgoing k := X.source_outgoing (.inr k)
  agreesAlong_incoming i := X.agreesAlong_incoming (.inr i)
  agreesAlong_outgoing k := X.agreesAlong_outgoing (.inr k)
  target_incoming := h.incoming_inr
  target_outgoing := h.outgoing_inr
  isClosed_incoming i := X.isClosed_incoming (.inr i)
  isClosed_outgoing k := X.isClosed_outgoing (.inr k)
  agreesAlong := h.agreesAlong'
  agreesAlong' := h.agreesAlong
  disjoint_end := by
    let f : (ι₂ ⊕ η) ⊕ (κ₂ ⊕ η') → (η ⊕ η') ⊕ ((ι₁ ⊕ ι₂) ⊕ (κ₁ ⊕ κ₂)) :=
      Sum.elim (Sum.elim (fun i => .inr (.inl (.inr i))) fun k => .inl (.inl k))
        (Sum.elim (fun k => .inr (.inr (.inr k))) fun k => .inl (.inr k))
    have hf : Injective f := by
      rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij <;> simp_all [f]
    rintro i j hij
    have h1 := h.disjoint_neck (hf.ne hij)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> exact h1
  exists_isCompact r hr := ⟨_, X.isCompact r hr, fun x hx => by
    have h1 (i : ι₁) : x ∉ X.incoming (.inl i) '' {p | p.1 < -r} := fun ⟨p, hp, h2⟩ =>
      disjoint_right.1 h.disjoint hx (h.incoming_inl i (h2 ▸ (X.incoming _).map_source
        (X.source_incoming _ ▸ (show p.1 < -r from hp).trans_le (neg_nonpos.2 hr))))
    have h2 (k : κ₁) : x ∉ X.outgoing (.inl k) '' {p | r < p.1} := fun ⟨p, hp, h2⟩ =>
      disjoint_right.1 h.disjoint hx (h.outgoing_inl k (h2 ▸ (X.outgoing _).map_source
        (X.source_outgoing _ ▸ hr.trans_lt hp)))
    rw [iUnion_sum, iUnion_sum]
    simp only [mem_compl_iff, mem_union, mem_iUnion, h1, h2, exists_false, false_or]⟩
  exists_mem x hx := by
    obtain ⟨y, hy, ⟨i | i, h1⟩ | ⟨k | k, h1⟩⟩ := X.exists_mem_target x
    exacts [absurd (h.incoming_inl i h1) (disjoint_right.1 h.disjoint (hx hy)),
      ⟨y, hy, .inl ⟨i, h1⟩⟩, absurd (h.outgoing_inl k h1) (disjoint_right.1 h.disjoint (hx hy)),
      ⟨y, hy, .inr ⟨k, h1⟩⟩]

/-- **A bordism with necks is a composite.** -/
theorem exists_isComposite (h : X.IsCut c c' U V) :
    ∃ (L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K))
      (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K'))
      (left : OpenPartialHomeomorph L.Space X.Space)
      (right : OpenPartialHomeomorph R.Space X.Space),
      left.target = U ∧ right.target = V ∧ X.IsComposite L R left right c c' := by
  have hE : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  obtain ⟨L, left, hL⟩ := (h.isSide.isPart h.toIsCut).exists_isEmbedded hE h.nonempty_left
  obtain ⟨R, right, hR⟩ := (h.isSide'.isPart h.toIsCut.symm).exists_isEmbedded hE h.nonempty_right
  have h1 := X.isEmbedded_refl.isComposite hL hR h.disjoint (subset_univ _) (subset_univ _)
    (by rw [← compl_eq_univ_sdiff, h.compl_eq]) h.source_eq h.source_eq' h.agreesAlong
    h.agreesAlong' fun i j hij => h.disjoint_neck (Sum.inl_injective.ne hij)
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h1
  exact ⟨L, R, left, right, hL.target_eq, hR.target_eq, h1⟩

end IsCut

end Bordism

end FurtherProofs.InstantonKnot

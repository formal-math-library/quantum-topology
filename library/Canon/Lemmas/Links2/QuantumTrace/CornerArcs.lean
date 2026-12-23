import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.EndHeightOrder
import Canon.Lemmas.Skein.VerticalArcEnds
import Canon.Skein.TangleMonoid

/-!
# Tangles that lie above other tangles

A tangle is the union of two tangles, one of which lies above the other. Then it is isotopic to
their stack. If the upper tangle is connected, then the union determines both.

## Main results

* `Published2.QuantumTraceExamples.isotopicB_stack`: the union is isotopic to the stack.
* `Published2.QuantumTraceExamples.eq_and_eq_of_union_eq`: the union determines the two tangles.
* `Published2.QuantumTraceExamples.exists_eq_image`: the heights of a tangle may be changed.
* `Published2.QuantumTraceExamples.isVerticalArc_of_eq_image`: a vertical arc keeps its ends and
  states when its heights are changed.
-/

open scoped Manifold ContDiff
open Set

namespace Published2.QuantumTraceExamples

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*} {K K' k k' T : StatedTangle I X L}

/-- **A union as a stack**: if the tangle `k` lies above the tangle `K`, then their union is
isotopic to the stack of `k` above `K`. -/
theorem isotopicB_stack (h : ∀ x ∈ K.1.1, ∀ y ∈ k.1.1, x.2 < y.2)
    (hT : T.1 = (K.1.1 ∪ k.1.1, fun l => K.1.2 l ∪ k.1.2 l)) : (k.stack K).IsotopicB T := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := k.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := K.2
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation (X := X) (c₁ := fun _ => c₁) (a₁ := fun _ => a₁)
    (c₂ := fun _ => c₂) (a₂ := fun _ => a₂) (H₁ := Height.mix Height.up id)
    (H₂ := Height.mix Height.down id) (TangleStack.isSmoothBandDeformation_const ht₁.1)
    (fun _ _ => ht₁) (TangleStack.isSmoothBandDeformation_const ht₂.1) (fun _ _ => ht₂)
    (Height.contDiff_mix Height.contDiff_up contDiff_id)
    (Height.deriv_mix_pos Height.differentiable_up differentiable_id Height.deriv_up_pos
      Height.deriv_id_pos)
    (Height.contDiff_mix Height.contDiff_down contDiff_id)
    (Height.deriv_mix_pos Height.differentiable_down differentiable_id Height.deriv_down_pos
      Height.deriv_id_pos) fun u _ p hp q hq => by
    rw [← hB₁] at hp
    rw [← hB₂] at hq
    have h1 := Height.mix_weights_pos (sub_pos.2 ((Height.down_neg q.2).trans (Height.up_pos p.2)))
      (sub_pos.2 (h q hq p hp)) u
    simp only [Height.mix, id]
    exact fun e => by linarith
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂, hs, ht, ?_, ?_⟩
  · have e₁ : Height.mix Height.up id 0 = Height.up := funext (Height.mix_zero _ _)
    have e₂ : Height.mix Height.down id 0 = Height.down := funext (Height.mix_zero _ _)
    refine Prod.ext ?_ (funext fun l => ?_)
    · show Prod.map id Height.up '' k.1.1 ∪ Prod.map id Height.down '' K.1.1 = _
      rw [hB₁, hB₂]
      simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂]
    · show Prod.map id Height.up '' k.1.2 l ∪ Prod.map id Height.down '' K.1.2 l = _
      rw [he₁, he₂]
      simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂]
  · have e₁ : Height.mix Height.up id 1 = id := funext (Height.mix_one _ _)
    have e₂ : Height.mix Height.down id 1 = id := funext (Height.mix_one _ _)
    rw [hT, hB₁, hB₂, he₁, he₂]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂,
        Prod.map_id, image_id, union_comm]
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂, Prod.map_id,
        image_id, union_comm]

/-- A connected set whose points lie in two compact sets, one of them above the other, lies in one
of them. -/
theorem subset_or_subset {A B U : Set (S × ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x.2 < y.2) (hU : IsPreconnected U) (hs : U ⊆ A ∪ B) :
    U ⊆ A ∨ U ⊆ B := by
  by_contra hc
  rw [not_or, not_subset, not_subset] at hc
  obtain ⟨⟨x, hx, hxA⟩, y, hy, hyB⟩ := hc
  have hxB := (hs hx).resolve_left hxA
  have hyA := (hs hy).resolve_right hyB
  obtain ⟨m, hm, hmax⟩ := hA.exists_isMaxOn ⟨y, hyA⟩ continuous_snd.continuousOn
  obtain ⟨n, hn, hmin⟩ := hB.exists_isMinOn ⟨x, hxB⟩ continuous_snd.continuousOn
  have h1 := h m hm n hn
  obtain ⟨z, hz, e⟩ := (hU.image Prod.snd continuous_snd.continuousOn).ordConnected.out
    (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
    (⟨by linarith [isMaxOn_iff.1 hmax y hyA], by linarith [isMinOn_iff.1 hmin x hxB]⟩ :
      (m.2 + n.2) / 2 ∈ Icc y.2 x.2)
  rcases hs hz with hz | hz
  · linarith [isMaxOn_iff.1 hmax z hz]
  · linarith [isMinOn_iff.1 hmin z hz]

/-- The points of a tangle form a compact set. -/
theorem isCompact_bands (T : StatedTangle I X L) : IsCompact T.1.1 := by
  obtain ⟨n, m, c, a, σ, ht, hB, -⟩ := T.2
  rw [hB, bandSystemSet, bandSet_eq_iUnion]
  exact (isCompact_iUnion fun i => ht.1.1.isCompact_band i).union (isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (ht.1.2.1 j).continuousOn)

/-- **The highest component**: if a connected tangle `k` lies above a tangle `K`, then their union
determines both. The same is true if `k` lies below `K`. -/
theorem eq_and_eq_of_union_eq {r : ℝ → ℝ → Prop} (hr : r = (· < ·) ∨ r = (· > ·))
    (h : ∀ x ∈ K.1.1, ∀ y ∈ k.1.1, r x.2 y.2) (h' : ∀ x ∈ K'.1.1, ∀ y ∈ k'.1.1, r x.2 y.2)
    (hk : IsConnected k.1.1) (hk' : IsConnected k'.1.1)
    (e : (K.1.1 ∪ k.1.1, fun l => K.1.2 l ∪ k.1.2 l) =
      (K'.1.1 ∪ k'.1.1, fun l => K'.1.2 l ∪ k'.1.2 l)) : K = K' ∧ k = k' := by
  have e1 : K.1.1 ∪ k.1.1 = K'.1.1 ∪ k'.1.1 := congrArg Prod.fst e
  have e2 (l : L) : K.1.2 l ∪ k.1.2 l = K'.1.2 l ∪ k'.1.2 l := congrFun (congrArg Prod.snd e) l
  have hasymm {x y : ℝ} (h : r x y) : ¬ r y x := by
    rcases hr with rfl | rfl <;> exact lt_asymm h
  have hsub {T T' : StatedTangle I X L} {U : Set (S × ℝ)}
      (h : ∀ x ∈ T.1.1, ∀ y ∈ T'.1.1, r x.2 y.2) (hU : IsPreconnected U)
      (hs : U ⊆ T.1.1 ∪ T'.1.1) : U ⊆ T.1.1 ∨ U ⊆ T'.1.1 := by
    rcases hr with rfl | rfl
    · exact subset_or_subset (isCompact_bands T) (isCompact_bands T') h hU hs
    · exact (subset_or_subset (isCompact_bands T') (isCompact_bands T)
        (fun x hx y hy => h y hy x hx) hU (hs.trans (union_comm _ _).subset)).symm
  have d : Disjoint K.1.1 k.1.1 := disjoint_left.2 fun x hx hy =>
    hasymm (h x hx x hy) (h x hx x hy)
  have d' : Disjoint K'.1.1 k'.1.1 := disjoint_left.2 fun x hx hy =>
    hasymm (h' x hx x hy) (h' x hx x hy)
  have s1 := hsub h' hk.isPreconnected (subset_union_right.trans e1.subset)
  have s2 := hsub h hk'.isPreconnected (subset_union_right.trans e1.superset)
  obtain ⟨x, hx⟩ := hk.nonempty
  obtain ⟨y, hy⟩ := hk'.nonempty
  have hkk : k.1.1 = k'.1.1 := by
    rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
    · exact absurd (h' x (s1 hx) y hy) (hasymm (h y (s2 hy) x hx))
    · exact absurd hy (disjoint_left.1 d' (s1 (s2 hy)))
    · exact absurd hx (disjoint_left.1 d (s2 (s1 hx)))
    · exact s1.antisymm s2
  rw [← hkk] at d' e1
  have hKK : K.1.1 = K'.1.1 := by
    rw [← d.sup_sdiff_cancel_right, ← d'.sup_sdiff_cancel_right]
    exact congrArg (· \ k.1.1) e1
  -- the ends lie on the components
  have key {A B : Set (S × ℝ)} (hA : A ⊆ K.1.1) (hB : B ⊆ k.1.1) :
      (A ∪ B) ∩ K.1.1 = A ∧ (A ∪ B) ∩ k.1.1 = B := by
    rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.2 hA,
      inter_eq_left.2 hB, (d.symm.mono_left hB).inter_eq, (d.mono_left hA).inter_eq, union_empty,
      empty_union]
    exact ⟨rfl, rfl⟩
  have hl (l : L) : K.1.2 l = K'.1.2 l ∧ k.1.2 l = k'.1.2 l := by
    have h1 := key (K.ends_subset_bands l) (k.ends_subset_bands l)
    have h2 := key ((K'.ends_subset_bands l).trans hKK.superset)
      ((k'.ends_subset_bands l).trans hkk.superset)
    exact ⟨h1.1.symm.trans ((congrArg (· ∩ K.1.1) (e2 l)).trans h2.1),
      h1.2.symm.trans ((congrArg (· ∩ k.1.1) (e2 l)).trans h2.2)⟩
  exact ⟨Subtype.ext (Prod.ext hKK (funext fun l => (hl l).1)),
    Subtype.ext (Prod.ext hkk (funext fun l => (hl l).2))⟩

/-- A vertical arc is connected. -/
theorem isConnected_of_isVerticalArc {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L}
    (h : k.IsVerticalArc p₁ p₂ ε₁ ε₂) : IsConnected k.1.1 := by
  obtain ⟨a, ha, hk, -⟩ := h
  rw [hk, bandSystemSet_fin_zero_one]
  exact ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
    (ha.1.2.1 0).continuousOn

/-- A tangle whose heights are changed. -/
theorem exists_eq_image (T : StatedTangle I X L) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ t, 0 < deriv f t) : ∃ T' : StatedTangle I X L,
      T'.1 = (Prod.map id f '' T.1.1, fun l => Prod.map id f '' T.1.2 l) := by
  obtain ⟨n, m, c, a, σ, ht, hB, he⟩ := T.2
  refine ⟨⟨_, n, m, _, _, σ, TangleStack.isTangleParam_push ht hf hd, ?_, ?_⟩, rfl⟩
  · rw [hB]
    exact (TangleStack.bandSystemSet_comp _ c a).symm
  · rw [he]
    exact funext fun l => (TangleStack.bandEnds_comp _ a σ l).symm

/-- A vertical arc keeps its ends and states when its heights are changed. -/
theorem isVerticalArc_of_eq_image {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L} (h : k.IsVerticalArc p₁ p₂ ε₁ ε₂)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    (hT : T.1 = (Prod.map id f '' k.1.1, fun l => Prod.map id f '' k.1.2 l)) :
    T.IsVerticalArc (Prod.map id f p₁) (Prod.map id f p₂) ε₁ ε₂ := by
  obtain ⟨a, ha, hk, hv, hm, hi, rfl, rfl⟩ := h
  have h1 := TangleStack.isTangleParam_push ha hf hd
  have h0 : (fun i : Fin 0 => Prod.map id f ∘ (i.elim0 : ℝ × ℝ → S × ℝ)) = fun i => i.elim0 :=
    funext fun i => i.elim0
  have h2 := TangleStack.bandSystemSet_comp (Prod.map id f) (fun i : Fin 0 => i.elim0)
    fun _ : Fin 1 => a
  rw [h0] at h1 h2
  refine ⟨Prod.map id f ∘ a, h1, ?_, hv, fun t ht => (strictMono_of_deriv_pos hd).comp_strictMonoOn
    (hm t ht), hi, rfl, rfl⟩
  rw [hT, hk]
  exact Prod.ext h2.symm (funext fun l => (TangleStack.bandEnds_comp (Prod.map id f)
    (fun _ : Fin 1 => a) (fun _ b => bif b then ε₂ else ε₁) l).symm)

end Published2.QuantumTraceExamples

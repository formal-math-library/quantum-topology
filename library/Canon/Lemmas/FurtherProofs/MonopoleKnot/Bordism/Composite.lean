/-
Composites of bordisms exist, and two ends of a bordism can be joined.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PositiveComponents
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FreeEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretched
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Basic

/-!
# Composites of bordisms

Let slices cut an oriented four-manifold into two bordisms.  Then the manifold itself is a bordism
between the other ends, with necks in the place of the slices.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_isComposite`: composites exist.
* `FurtherProofs.MonopoleKnot.Bordism.exists_isClosure`: two ends can be joined.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

section Overlap

variable {L R A B K : Type} [TopologicalSpace L] [TopologicalSpace R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R] [T2Space L]
  [T2Space R] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {Φ : A → T₁.End (𝓡 3)} {Ψ : K → T₁.End (𝓡 3)}
  {Φ' : B → T₂.End (𝓡 3)} {Ψ' : K → T₂.End (𝓡 3)} {τ : L → ℝ} {τ' : R → ℝ}
  {g : ∀ k, (Ψ k).Slice ≃ₜ (Ψ' k).Slice} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, ℝ × (Ψ k).Slice → M}

/-- The metric with necks in the place of the slices. -/
private theorem exists_isOverlap [Finite A] [Finite B] [Finite K] [Nonempty L] [Nonempty R]
    (hτ : IsEndSystem τ (Sum.elim Φ Ψ)) (hτ' : IsEndSystem τ' (Sum.elim Φ' Ψ'))
    (ha : T₁.IsPositive T a) (ha' : T₂.IsPositive T a') (hs : a.source = univ)
    (hs' : a'.source = univ) (h : IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ Ψ' g a a' c)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, (∃ i, y ∈ a '' (Φ i).map.target) ∨
      ∃ i, y ∈ a' '' (Φ' i).map.target) :
    ∃ (U : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (j : OpenPartialHomeomorph L M)
      (j' : OpenPartialHomeomorph R M) (hj : T₁.IsIdentification U j)
      (hj' : T₂.IsIdentification U j') (h1 : ∀ i, (Φ i).map.target ⊆ j.source)
      (h2 : ∀ i, (Φ' i).map.target ⊆ j'.source) (σ : M → ℝ),
      IsEndSystem σ (Sum.elim (fun i => (Φ i).push hj (h1 i)) fun i => (Φ' i).push hj' (h2 i)) ∧
      (∀ x : M, ∃ y ∈ connectedComponent x, 0 < σ y) ∧ IsOverlap Ψ Ψ' g U j j' ∧
      T.IsPositive U (.refl M) ∧ (∀ x ∉ ⋃ k, (Ψ k).map.target, j x = a x) ∧
      ∀ x ∉ ⋃ k, (Ψ' k).map.target, j' x = a' x := by
  obtain ⟨s, ht⟩ := hτ.exists_isEndTime (K := K) Sum.inr
  obtain ⟨s', ht'⟩ := hτ'.exists_isEndTime (K := K) Sum.inr
  obtain ⟨b, hb, hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * 1 + 6) (T := 2) (by norm_num)
  obtain ⟨U, X, st⟩ : ∃ (U : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (X : LongNeck T₁ s T₂ s' U 1),
      IsStretched Ψ Ψ' g a a' c 1 X.left X.right b := by
    obtain ⟨j, j', hj, st, X, hX, hX'⟩ := h.exists_longNeck_of_neckPlace ht ht' one_pos hb hb0 hb1
    exact ⟨hj.union, X, by rwa [hX, hX']⟩
  have h1 (i : A) {x : L} (hx : x ∈ (Φ i).map.target) : x ∈ X.left.source ∧ X.left x = a x := by
    refine st.apply_left x fun h2 => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    exact disjoint_left.1 (hτ.disjoint (i := .inl i) (j := .inr k) (by simp)) hx hk
  have h2 (i : B) {x : R} (hx : x ∈ (Φ' i).map.target) : x ∈ X.right.source ∧ X.right x = a' x := by
    refine st.apply_right x fun h2 => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h2
    exact disjoint_left.1 (hτ'.disjoint (i := .inl i) (j := .inr k) (by simp)) hx hk
  obtain ⟨σ, hσ⟩ := X.exists_isEndSystem hτ hτ' ht ht' (fun i x hx => (h1 i hx).1)
    fun i x hx => (h2 i hx).1
  refine ⟨U, X.left, X.right, X.isNeckHalf_left.toIsIdentification,
    X.isNeckHalf_right.toIsIdentification, _, _, σ, hσ, fun x => ?_,
      ⟨⟨a, a', c, s, s', 1, b, h, ht, ht', st, ⟨fun t ht => (hb t ht).2.1, fun t ht =>
        (hb t ht).2.2, hb0, hb1⟩, X, rfl, rfl⟩⟩, ?_,
        fun x hx => (st.apply_left x hx).2, fun x hx => (st.apply_right x hx).2⟩
  · obtain ⟨_, hy, ⟨i, z, hz, rfl⟩ | ⟨i, z, hz, rfl⟩⟩ := hM x
    · obtain ⟨h3, h4⟩ := h1 i hz
      exact ⟨_, hy, hσ.iUnion_target.le (mem_iUnion.2 ⟨.inl i, h4 ▸ X.left.map_source h3,
        by rwa [mem_preimage, ← h4, X.left.left_inv h3]⟩)⟩
    · obtain ⟨h3, h4⟩ := h2 i hz
      exact ⟨_, hy, hσ.iUnion_target.le (mem_iUnion.2 ⟨.inr i, h4 ▸ X.right.map_source h3,
        by rwa [mem_preimage, ← h4, X.right.left_inv h3]⟩)⟩
  · refine MetricFrame.isPositive_of_connectedComponentIn contMDiffOn_id contMDiffOn_id
      fun x _ => ?_
    have h3 {S : Type} [TopologicalSpace S] {k j : OpenPartialHomeomorph S M} {V : Set S}
        (hk : k.source = univ) (hV : IsOpen V) (hj : ∀ z ∈ V, z ∈ j.source ∧ j z = k z) {z : S}
        (hz : z ∈ V) : k z ∈ (k.symm.trans j).source ∧ k.symm.trans j =ᶠ[𝓝 (k z)] id := by
      have h4 : z ∈ k.source := hk ▸ mem_univ z
      refine ⟨⟨k.map_source h4, by simpa [k.left_inv h4] using (hj z hz).1⟩, ?_⟩
      filter_upwards [(k.isOpen_inter_preimage_symm hV).mem_nhds
        ⟨k.map_source h4, by rwa [mem_preimage, k.left_inv h4]⟩] with w hw
      exact (hj _ hw.2).2.trans (k.right_inv hw.1)
    rw [OpenPartialHomeomorph.refl_source, connectedComponentIn_univ]
    obtain ⟨_, hy, ⟨i, z, hz, rfl⟩ | ⟨i, z, hz, rfl⟩⟩ := hM x
    · obtain ⟨h4, h5⟩ := h3 hs (Φ i).map.open_target (fun z hz => h1 i hz) hz
      exact ⟨_, hy, _, h4, h5, ha.symm.trans X.isNeckHalf_left.toIsIdentification.isPositive⟩
    · obtain ⟨h4, h5⟩ := h3 hs' (Φ' i).map.open_target (fun z hz => h2 i hz) hz
      exact ⟨_, hy, _, h4, h5, ha'.symm.trans X.isNeckHalf_right.toIsIdentification.isPositive⟩

end Overlap

variable [T2Space M] {l m n : ℕ}

/-- **Composites exist.** -/
theorem exists_isComposite {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
    {Y'' : Fin n → FramedSlice} {L : Bordism Y Y'} {R : Bordism Y' Y''} [Nonempty L.Space]
    [Nonempty R.Space] {a : OpenPartialHomeomorph L.Space M} {a' : OpenPartialHomeomorph R.Space M}
    {c : ∀ k, ℝ × (Y' k).Slice → M} (ha : L.frame.IsPositive T a) (ha' : R.frame.IsPositive T a')
    (hs : a.source = univ) (hs' : a'.source = univ)
    (h : IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) L.outgoingEnd R.incomingEnd
      (fun k => .refl (Y' k).Slice) a a' c)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, (∃ i, y ∈ a '' (L.incoming i).map.target) ∨
      ∃ i, y ∈ a' '' (R.outgoing i).map.target) :
    ∃ (X : Bordism Y Y'') (j : OpenPartialHomeomorph L.Space X.Space)
      (j' : OpenPartialHomeomorph R.Space X.Space) (i : OpenPartialHomeomorph M X.Space),
      X.IsComposite L R j j' ∧ T.IsPositive X.frame i ∧ i.source = univ ∧ i.target = univ ∧
      (∀ x ∉ ⋃ k, (L.outgoing k).map.target, j x = i (a x)) ∧
      ∀ x ∉ ⋃ k, (R.incoming k).map.target, j' x = i (a' x) := by
  have hR : IsEndSystem R.time (Sum.elim R.outgoingEnd R.incomingEnd) := by
    convert R.isEndSystem.comp (Equiv.sumComm (Fin n) (Fin m)).bijective using 2 with k
    rcases k with k | k <;> rfl
  obtain ⟨U, j, j', hj, hj', h1, h2, σ, hσ, h3, h4, h5, h6, h7⟩ :=
    exists_isOverlap (Φ := L.incomingEnd) L.isEndSystem hR ha ha' hs hs' h hM
  let X : Bordism Y Y'' :=
    { Space := M
      frame := U
      incoming := fun i => ⟨_, ((L.incomingEnd i).push hj (h1 i)).mem_source_map,
        ((L.incomingEnd i).push hj (h1 i)).isIdentification⟩
      outgoing := fun i => ⟨_, ((R.outgoingEnd i).push hj' (h2 i)).mem_source_map,
        ((R.outgoingEnd i).push hj' (h2 i)).isIdentification⟩
      time := σ
      isEndSystem := hσ
      exists_pos := h3 }
  exact ⟨X, j, j', .refl M, ⟨h4, fun i p _ => rfl, fun i p _ => rfl⟩, h5, rfl, rfl, h6, h7⟩

/-- The first incoming and the first outgoing end, and the others. -/
private theorem bijective_elim : Function.Bijective
    (Sum.elim (Sum.map Fin.succ Fin.succ) fun b => bif b then .inr 0 else .inl 0 :
      (Fin m ⊕ Fin n) ⊕ Bool → Fin (m + 1) ⊕ Fin (n + 1)) := by
  constructor
  · rintro ((i | i) | (_ | _)) ((k | k) | (_ | _)) <;>
      simp [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  · rintro (i | i)
    · exact Fin.cases ⟨.inr false, rfl⟩ (fun i => ⟨.inl (.inl i), rfl⟩) i
    · exact Fin.cases ⟨.inr true, rfl⟩ (fun i => ⟨.inl (.inr i), rfl⟩) i

/-- **Two ends can be joined.** -/
theorem exists_isClosure {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
    {L : Bordism (Fin.cons K Y) (Fin.cons K Y')}
    {R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K} {a : OpenPartialHomeomorph L.Space M}
    {a' : OpenPartialHomeomorph R.Space M}
    {c : ∀ b : Bool, ℝ × (bif b then L.outgoingEnd 0 else L.incomingEnd 0).Slice → M}
    (ha : L.frame.IsPositive T a) (ha' : R.frame.IsPositive T a') (hs : a.source = univ)
    (hs' : a'.source = univ) (h : IsJoined (K := Bool) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun b => bif b then L.outgoingEnd 0 else L.incomingEnd 0)
      (fun b => bif b then R.incomingEnd 0 else R.outgoingEnd 0)
      (Bool.rec (.refl K.Slice) (.refl K.Slice)) a a' c)
    (hM : ∀ x : M, ∃ y ∈ connectedComponent x, (∃ i, y ∈ a '' (L.incoming (.succ i)).map.target) ∨
      ∃ i, y ∈ a '' (L.outgoing (.succ i)).map.target) :
    ∃ (X : Bordism Y Y') (j : OpenPartialHomeomorph L.Space X.Space)
      (j' : OpenPartialHomeomorph R.Space X.Space) (i : OpenPartialHomeomorph M X.Space),
      X.IsClosure L R j j' ∧ T.IsPositive X.frame i ∧ i.source = univ ∧ i.target = univ ∧
      (∀ x, x ∉ (L.incoming 0).map.target → x ∉ (L.outgoing 0).map.target → j x = i (a x)) ∧
      ∀ x, x ∉ (R.incoming 0).map.target → x ∉ (R.outgoing 0).map.target → j' x = i (a' x) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty K.Slice)
  have : Nonempty L.Space := ⟨(L.incoming 0).map (0, y)⟩
  have : Nonempty R.Space := ⟨(R.incoming 0).map (0, y)⟩
  have hL : IsEndSystem L.time (Sum.elim
      (Sum.elim (fun i : Fin m => L.incomingEnd i.succ) fun i : Fin n => L.outgoingEnd i.succ)
        fun b => bif b then L.outgoingEnd 0 else L.incomingEnd 0) := by
    convert L.isEndSystem.comp bijective_elim using 2 with k
    rcases k with (i | i) | (_ | _) <;> rfl
  have hR : IsEndSystem R.time (Sum.elim (fun i : Empty => i.elim)
      fun b => bif b then R.incomingEnd 0 else R.outgoingEnd 0) := by
    have hb : Function.Bijective (Sum.elim Empty.elim fun b => bif b then .inl 0 else .inr 0 :
      Empty ⊕ Bool → Fin 1 ⊕ Fin 1) := by decide
    convert R.isEndSystem.comp hb using 2 with k
    rcases k with i | (_ | _)
    exacts [i.elim, rfl, rfl]
  obtain ⟨U, j, j', hj, hj', h1, h2, σ, hσ, h3, h4, h5, h6, h7⟩ :=
    exists_isOverlap hL hR ha ha' hs hs' h fun x => by
      obtain ⟨y, hy, ⟨i, h1⟩ | ⟨i, h1⟩⟩ := hM x
      exacts [⟨y, hy, .inl ⟨.inl i, h1⟩⟩, ⟨y, hy, .inl ⟨.inr i, h1⟩⟩]
  let X : Bordism Y Y' :=
    { Space := M
      frame := U
      incoming := fun i => ⟨_, ((L.incomingEnd i.succ).push hj (h1 (.inl i))).mem_source_map,
        ((L.incomingEnd i.succ).push hj (h1 (.inl i))).isIdentification⟩
      outgoing := fun i => ⟨_, ((L.outgoingEnd i.succ).push hj (h1 (.inr i))).mem_source_map,
        ((L.outgoingEnd i.succ).push hj (h1 (.inr i))).isIdentification⟩
      time := σ
      isEndSystem := by
        convert hσ.comp (Equiv.sumEmpty _ _).symm.bijective using 2 with k
        rcases k with k | k <;> rfl
      exists_pos := h3 }
  refine ⟨X, j, j', .refl M, ⟨h4, fun i p _ => rfl, fun i p _ => rfl⟩, h5, rfl, rfl,
    fun x h8 h9 => h6 x ?_, fun x h8 h9 => h7 x ?_⟩
  · simpa using ⟨h8, h9⟩
  · simpa using ⟨h9, h8⟩

end FurtherProofs.MonopoleKnot.Bordism

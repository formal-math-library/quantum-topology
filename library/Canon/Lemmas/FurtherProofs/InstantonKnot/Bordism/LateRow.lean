/-
Three bordisms which follow each other, with necks which begin late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LateEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Row

/-!
# Three bordisms in a row with late ends

Three parts of a four-manifold follow each other, with metrics and connections which are products
on the ends, and all ends begin late.  Then a given compact set in the first two parts lies before
the neck to the third one, and a given compact set in the last two parts lies after the neck to the
first one.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.exists_right_of_isRow`: points off the first part.
* `FurtherProofs.InstantonKnot.Bordism.eventually_exists_isRow`: **the necks**.
-/

open scoped Manifold ContDiff
open Set Manifold Function Filter FurtherProofs.InstantonKnot.Join
open FurtherProofs.InstantonKnot.LongNeck

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ η η' : Type} {N : ι → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {N' : κ → FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : Bordism N K} {B : Bordism K K'} {C : Bordism K' N'} {Z : Bordism N K'} {Z' : Bordism K N'}
  {X : Bordism N N'} {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}
  {c₁ : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M}
  {c₂ : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) M} {U₁ U₂ U₃ U₁₂ U₂₃ U : Set M}
  {j₁ : OpenPartialHomeomorph A.Space M} {j₂ : OpenPartialHomeomorph B.Space M}
  {j₃ : OpenPartialHomeomorph C.Space M} {j₁₂ : OpenPartialHomeomorph Z.Space M}
  {j₂₃ : OpenPartialHomeomorph Z'.Space M} {j : OpenPartialHomeomorph X.Space M}
  {m₁ : A.Model} {m₂ : B.Model} {m₃ : C.Model} {m₁₂ : Z.Model} {m₂₃ : Z'.Model} {m : X.Model}
  {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ} {s₃ : C.Space → ℝ} {u : Z.Space → ℝ} {v : Z'.Space → ℝ}
  {a b ρ : ℝ} {nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b}
  {nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a}
  {nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a}
  {nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b}

/-- **Points off the first piece** lie on the last two pieces before the ends of these. -/
theorem exists_right_of_isRow (hrow : IsRow nA nB nC nD)
    (hB : B.IsEmbedded F U₂ (fun k => earlyEnd (c₁ k)) (fun k => lateEnd (c₂ k)) j₂)
    (hZ : Z.IsEmbedded F U₁₂ e (fun k => lateEnd (c₂ k)) j₁₂)
    (h2 : nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap)
    (h2' : nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap)
    (h3' : nC.HasOuterEnds m₁.ends.outgoing m₂₃.ends.outgoing.swap m.ends.outgoing.swap)
    (h4 : nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap)
    (h4' : nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap)
    (hA : ∀ x ∉ ⋃ k, (m₁₂.ends.endAt (.inr k)).map.target, j (nA.left x) = j₁₂ x)
    (hB' : ∀ x ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target, j₁₂ (nB.right x) = j₂ x)
    {x : X.Space} (hx : m.ends.time x ≤ 0) (hxU : j x ∈ U₁₂ → j x ∈ U₂)
    (hx' : ∀ y, j₂ y = j x → y ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target) :
    ∃ w, m₂₃.ends.time w ≤ 0 ∧ nC.right w = x := by
  have ha := nB.pos
  have hb := nD.pos
  have hs₂ {y : B.Space} (hy : y ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target) : s₂ y = -1 :=
    h2.isEndTime_right.eq_neg_one y hy
  have hout {y : B.Space} {k} (hy : y ∈ (m₂.ends.endAt (.inr k)).map.target) :
      y ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (m₂.ends.isEndSystem.disjoint (i := .inl i) (j := .inr k) (by simp)) hi hy
  -- the points of the union of the first two pieces which are on the last piece
  have hz {z : Z.Space} (hz : z ∈ ⋃ k, (m₁₂.ends.endAt (.inr k)).map.target) :
      ∃ k, ∃ y ∈ (m₂.ends.endAt (.inr k)).map.target, nB.right y = z := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    obtain ⟨p, hp, rfl⟩ := (m₁₂.ends.endAt (.inr k)).map.image_source_eq_target.superset hk
    have hp0 := ((m₁₂.ends.endAt (.inr k)).mem_source_map p).1 hp
    exact ⟨k, _, (m₂.ends.endAt (.inr k)).map.map_source
      (((m₂.ends.endAt (.inr k)).mem_source_map p).2 hp0), (h2'.apply_right k p hp0).symm⟩
  by_contra! hcon
  obtain ⟨z, hz1, hz2⟩ : ∃ z, nA.left z = x ∧ ∀ y ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target,
      nB.right y ≠ z := by
    rcases exists_eq nC x with ⟨x₁, h5, h6⟩ | ⟨w, h5, h6⟩
    · have h7 : s₁ x₁ < 2 * a := nC.isNeckHalf_left.source_eq.le h5
      refine ⟨_, (hrow.left_left x₁ (nB.isNeckHalf_left.source_eq.ge h7)).2.trans h6,
        fun y hy h8 => ?_⟩
      have h9 := nB.isNeckHalf_right.apply_eq y (by linarith [hs₂ hy])
      rw [h8, nB.isNeckHalf_left.apply_eq x₁ h7, hs₂ hy] at h9
      linarith
    · have h7 : 0 < m₂₃.ends.time w := by
        by_contra! h7
        exact hcon w h7 h6
      obtain ⟨k | k, hk⟩ := mem_iUnion.1 (m₂₃.ends.isEndSystem.iUnion_target.superset h7)
      · obtain ⟨p, hp, rfl⟩ := (m₂₃.ends.endAt (.inl k)).map.image_source_eq_target.superset hk
        have hp0 := ((m₂₃.ends.endAt (.inl k)).mem_source_map p).1 hp
        have h8 := (m₂.ends.endAt (.inl k)).map.map_source
          (((m₂.ends.endAt (.inl k)).mem_source_map p).2 hp0)
        set y := (m₂.ends.endAt (.inl k)).map p
        have h9 : nD.left y = (m₂₃.ends.endAt (.inl k)).map p := (h4'.apply_left k p hp0).symm
        have h10 : y ∈ nD.left.source := nD.isNeckHalf_left.source_eq.ge (by
          show t₂ y < 2 * b
          rw [h4.isEndTime_left.eq_neg_one y fun h => ?_]
          · linarith
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h
            exact hout hi (mem_iUnion.2 ⟨k, h8⟩))
        have h11 : y ∈ nB.right.source := nB.isNeckHalf_right.source_eq.ge
          ((hrow.time_right y h10).symm.trans_lt (h9 ▸ nC.isNeckHalf_right.source_eq.le h5))
        refine ⟨_, (hrow.left_right y h11 h10).trans ((congrArg nC.right h9).trans h6),
          fun y' hy' h12 => hy' ?_⟩
        rw [nB.right.injOn (nB.isNeckHalf_right.source_eq.ge (show s₂ y' < 2 * a by
          linarith [hs₂ hy'])) h11 h12]
        exact mem_iUnion.2 ⟨k, h8⟩
      · obtain ⟨p, hp, rfl⟩ := (m₂₃.ends.endAt (.inr k)).map.image_source_eq_target.superset hk
        have hp0 := ((m₂₃.ends.endAt (.inr k)).mem_source_map p).1 hp
        refine absurd hx (not_le.2 ?_)
        have h8 : (m.ends.endAt (.inr k)).map p = x := (h3'.apply_right k p hp0).trans h6
        exact hp0.trans_eq ((m.ends.time_map (.inr k) hp0).symm.trans (congrArg _ h8))
  have hz3 : j x = j₁₂ z := hz1 ▸ hA z fun h => by
    obtain ⟨k, y, hy, rfl⟩ := hz h
    exact hz2 y (hout hy) rfl
  have hz4 : j x ∈ U₂ := hxU (hz3 ▸ hZ.target_eq ▸ j₁₂.map_source (hZ.source_eq.ge trivial))
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ j₂.source, j₂ y = j x :=
    j₂.image_source_eq_target.superset (hB.target_eq ▸ hz4)
  have hy' := hx' y hyx
  exact hz2 y hy' (j₁₂.injOn (hZ.source_eq.ge trivial) (hZ.source_eq.ge trivial)
    ((hB' y hy').trans (hyx.trans hz3)))

/-- **Three bordisms in a row with late ends.**  Given compact sets in the first two pieces and in
the last two ones are before the necks and ends of these. -/
theorem eventually_exists_isRow [Nonempty A.Space] [Nonempty B.Space] [Nonempty C.Space] [Finite ι]
    [Finite η] [Finite η'] [Finite κ]
    (hA : A.IsEmbedded F U₁ e (fun k => lateEnd (c₁ k)) j₁)
    (hB : B.IsEmbedded F U₂ (fun k => earlyEnd (c₁ k)) (fun k => lateEnd (c₂ k)) j₂)
    (hC : C.IsEmbedded F U₃ (fun k => earlyEnd (c₂ k)) e' j₃)
    (hZ : Z.IsEmbedded F U₁₂ e (fun k => lateEnd (c₂ k)) j₁₂)
    (hZ' : Z'.IsEmbedded F U₂₃ (fun k => earlyEnd (c₁ k)) e' j₂₃) (hX : X.IsEmbedded F U e e' j)
    (hAB : AreAdjacent F c₁ U₁ U₂ U₁₂) (hBC : AreAdjacent F c₂ U₂ U₃ U₂₃)
    (hZC : AreAdjacent F c₂ U₁₂ U₃ U) (hU₂₃ : U₂₃ ⊆ U) (hU : U₁₂ ∩ U₂₃ ⊆ U₂) {S S' : Set M}
    (hS : IsCompact S) (hSU : S ⊆ U₁₂) (hS' : IsCompact S') (hSU' : S' ⊆ U₂₃) :
    ∀ᶠ ρ in atTop, ∀ (m₁ : A.Model) (m₂ : B.Model) (m₃ : C.Model), m₁.HasLateEnds ρ →
      m₂.HasLateEnds ρ → m₃.HasLateEnds ρ → ∀ {s₁ : A.Space → ℝ} {s₂ t₂ : B.Space → ℝ}
        {s₃ : C.Space → ℝ}, IsEndTime (fun k => (m₁.ends.outgoing.toEnd (.inl k)).toEnd) s₁ →
        IsEndTime (fun k => (m₂.ends.outgoing.swap.toEnd (.inl k)).toEnd) s₂ →
        IsEndTime (fun k => (m₂.ends.outgoing.toEnd (.inl k)).toEnd) t₂ →
        IsEndTime (fun k => (m₃.ends.outgoing.swap.toEnd (.inl k)).toEnd) s₃ → ∀ {a b : ℝ}, 0 < a →
          0 < b → ∃ (m₁₂ : Z.Model) (m₂₃ : Z'.Model) (m : X.Model) (u : Z.Space → ℝ)
            (v : Z'.Space → ℝ) (nA : LongNeck m₁₂.frame u m₃.frame s₃ m.frame b)
            (nB : LongNeck m₁.frame s₁ m₂.frame s₂ m₁₂.frame a)
            (nC : LongNeck m₁.frame s₁ m₂₃.frame v m.frame a)
            (nD : LongNeck m₂.frame t₂ m₃.frame s₃ m₂₃.frame b),
          nA.JoinsEnds m.bundle m₁₂.ends.outgoing m₃.ends.outgoing.swap ∧
          nA.HasOuterEnds m₁₂.ends.outgoing m₃.ends.outgoing.swap m.ends.outgoing.swap ∧
          nB.JoinsEnds m₁₂.bundle m₁.ends.outgoing m₂.ends.outgoing.swap ∧
          nB.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m₁₂.ends.outgoing.swap ∧
          nC.JoinsEnds m.bundle m₁.ends.outgoing m₂₃.ends.outgoing.swap ∧
          nC.HasOuterEnds m₁.ends.outgoing m₂₃.ends.outgoing.swap m.ends.outgoing.swap ∧
          nD.JoinsEnds m₂₃.bundle m₂.ends.outgoing m₃.ends.outgoing.swap ∧
          nD.HasOuterEnds m₂.ends.outgoing m₃.ends.outgoing.swap m₂₃.ends.outgoing.swap ∧
          IsRow nA nB nC nD ∧
          (∀ x, j x ∈ S → m.ends.time x ≤ 0 ∧ ∃ z, m₁₂.ends.time z ≤ 0 ∧ nA.left z = x) ∧
            ∀ x, j x ∈ S' → m.ends.time x ≤ 0 ∧ ∃ w, m₂₃.ends.time w ≤ 0 ∧ nC.right w = x := by
  filter_upwards [eventually_time_nonpos (hX.isCompact_preimage hS (hSU.trans hZC.left_subset)),
    eventually_time_nonpos (hX.isCompact_preimage hS' (hSU'.trans hU₂₃)),
    eventually_time_nonpos (hZ.isCompact_preimage hS hSU),
    eventually_notMem (hZ'.isCompact_preimage hS' hSU'), eventually_ge_atTop 0]
    with ρ h1 h2 h3 h4 hρ m₁ m₂ m₃ hm₁ hm₂ hm₃ s₁ s₂ t₂ s₃ ht₁ ht₂ ht₂' ht₃ a b ha hb
  obtain ⟨m₁₂, m₂₃, m, u, v, nA, nB, nC, nD, hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hD₁, hD₂, hrow, hA₃, hA₄,
    hB₃, hB₄⟩ := exists_isRow hA hB hC hZ hZ' hX hAB hBC hZC m₁ m₂ m₃ ht₁ ht₂ ht₂' ht₃ ha hb
  have h5 : m₁₂.HasLateEnds ρ := hm₁.joined hm₂ hρ hZ hA hB hB₂ hB₃ hB₄
  have h6 : m.HasLateEnds ρ := h5.joined hm₃ hρ hX hZ hC hA₂ hA₃ hA₄
  refine ⟨m₁₂, m₂₃, m, u, v, nA, nB, nC, nD, hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hD₁, hD₂, hrow,
    fun x hx => ⟨h1 m h6 x hx, ?_⟩, fun x hx => ⟨h2 m h6 x hx, ?_⟩⟩
  · have h7 : j₁₂ (j₁₂.symm (j x)) = j x := j₁₂.right_inv (hZ.target_eq.superset (hSU hx))
    have h8 : m₁₂.ends.time (j₁₂.symm (j x)) ≤ 0 := h3 m₁₂ h5 _ (by rwa [mem_preimage, h7])
    refine ⟨_, h8, j.injOn (hX.source_eq.ge trivial) (hX.source_eq.ge trivial)
      ((hA₃ _ fun h => ?_).trans h7)⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact h8.not_gt (m₁₂.ends.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨_, hk⟩))
  · refine exists_right_of_isRow hrow hB hZ hB₁ hB₂ hC₂ hD₁ hD₂ hA₃ hB₄ (h2 m h6 x hx)
      (fun h => hU ⟨h, hSU' hx⟩) fun y hy hy' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    obtain ⟨p, hp, rfl⟩ := hm₂.incoming k hk
    have hp : p.1 < -ρ := hp
    refine h4.1 k p hp ?_
    rw [mem_preimage, hZ'.incoming k p (by linarith), ← hB.incoming k p (by linarith), hy]
    exact hx

end FurtherProofs.InstantonKnot.Bordism

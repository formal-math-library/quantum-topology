/-
Models of a bordism whose ends begin late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model

/-!
# Late ends of a bordism

The ends of a model of a bordism may begin as late as one likes.  Then a given compact set is before
them.  The ends of a union of two parts begin as late as those of the parts.

## Main definition

* `FurtherProofs.InstantonKnot.Bordism.Model.HasLateEnds m ρ`: the ends of the model `m` begin
  after the time `ρ`.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.eventually_notMem`,
  `FurtherProofs.InstantonKnot.Bordism.eventually_time_nonpos`: **compact sets** are before late
  ends.
* `FurtherProofs.InstantonKnot.Bordism.Model.HasLateEnds.joined`: **unions**.
-/

open scoped Manifold ContDiff
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ η : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {K : η → FloerSlice}
  {X : Bordism N N'} {ρ : ℝ}

/-- The ends of the model begin after the time `ρ` of the ends of the bordism. -/
structure Model.HasLateEnds (m : X.Model) (ρ : ℝ) : Prop where
  incoming (i : ι) : (m.ends.endAt (.inl i)).map.target ⊆ X.incoming i '' {p | p.1 < -ρ}
  outgoing (k : κ) : (m.ends.endAt (.inr k)).map.target ⊆ X.outgoing k '' {p | ρ < p.1}

/-- **Compact sets do not meet the late parts of the ends.** -/
theorem eventually_notMem [Finite ι] [Finite κ] {C : Set X.Space} (hC : IsCompact C) :
    ∀ᶠ ρ : ℝ in atTop, (∀ i p, p.1 < -ρ → X.incoming i p ∉ C) ∧
      ∀ k p, ρ < p.1 → X.outgoing k p ∉ C := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨B, hB⟩ := (hC.image m.ends.isEndSystem.contMDiff.continuous).bddAbove
  choose r hr using m.exists_incoming
  choose r' hr' using m.exists_outgoing
  filter_upwards [eventually_all.2 fun i => eventually_ge_atTop (r i),
    eventually_all.2 fun k => eventually_ge_atTop (r' k), eventually_ge_atTop B,
    eventually_ge_atTop 0] with ρ h1 h2 h3 h0
  refine ⟨fun i p hp h => ?_, fun k p hp h => ?_⟩
  · have h6 : m.ends.time (X.incoming i p) = -1 * p.1 :=
      (congrArg _ (hr i p (by linarith [h1 i])).symm).trans
        (m.ends.time_map (.inl i) (p := p) (show 0 < -1 * p.1 by linarith))
    linarith [hB (mem_image_of_mem _ h)]
  · have h6 : m.ends.time (X.outgoing k p) = 1 * p.1 :=
      (congrArg _ (hr' k p (by linarith [h2 k])).symm).trans
        (m.ends.time_map (.inr k) (p := p) (show 0 < 1 * p.1 by linarith))
    linarith [hB (mem_image_of_mem _ h)]

/-- **Compact sets are before late ends.** -/
theorem eventually_time_nonpos [Finite ι] [Finite κ] {C : Set X.Space} (hC : IsCompact C) :
    ∀ᶠ ρ in atTop, ∀ m : X.Model, m.HasLateEnds ρ → ∀ x ∈ C, m.ends.time x ≤ 0 := by
  filter_upwards [eventually_notMem hC] with ρ h m hm x hx
  by_contra! h4
  obtain ⟨i | k, h5⟩ := mem_iUnion.1 (m.ends.isEndSystem.iUnion_target.superset h4)
  · obtain ⟨p, hp, rfl⟩ := hm.incoming i h5
    exact h.1 i p hp hx
  · obtain ⟨p, hp, rfl⟩ := hm.outgoing k h5
    exact h.2 k p hp hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {L : Bordism N K} {R : Bordism K N'} {e : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Space) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (N' k).Space) M}
  {c c' : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) M} {W U V : Set M}
  {a : OpenPartialHomeomorph X.Space M} {b : OpenPartialHomeomorph L.Space M}
  {b' : OpenPartialHomeomorph R.Space M} {m₁ : L.Model} {m₂ : R.Model} {m : X.Model}
  {s : L.Space → ℝ} {s' : R.Space → ℝ} {r : ℝ} {Y : LongNeck m₁.frame s m₂.frame s' m.frame r}

/-- The part of a bordism in a compact set. -/
theorem IsEmbedded.isCompact_preimage (hX : X.IsEmbedded F W e e' a) {S : Set M} (hS : IsCompact S)
    (hSW : S ⊆ W) : IsCompact (a ⁻¹' S) := by
  have h := a.symm_image_eq_source_inter_preimage (hSW.trans hX.target_eq.superset)
  rw [hX.source_eq, univ_inter] at h
  exact h ▸ hS.image_of_continuousOn (a.continuousOn_symm.mono (hSW.trans hX.target_eq.superset))

/-- **Late ends of the union** of two parts. -/
theorem Model.HasLateEnds.joined (h₁ : m₁.HasLateEnds ρ) (h₂ : m₂.HasLateEnds ρ) (hρ : 0 ≤ ρ)
    (hX : X.IsEmbedded F W e e' a) (hL : L.IsEmbedded F U e c b) (hR : R.IsEmbedded F V c' e' b')
    (hY : Y.HasOuterEnds m₁.ends.outgoing m₂.ends.outgoing.swap m.ends.outgoing.swap)
    (hl : ∀ x ∉ ⋃ k, (m₁.ends.endAt (.inr k)).map.target, a (Y.left x) = b x)
    (hr : ∀ x ∉ ⋃ k, (m₂.ends.endAt (.inl k)).map.target, a (Y.right x) = b' x) :
    m.HasLateEnds ρ := by
  have ha : Function.Injective a := fun x y =>
    a.injOn (hX.source_eq.ge trivial) (hX.source_eq.ge trivial)
  refine ⟨fun i x hx => ?_, fun k x hx => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (m.ends.endAt (.inl i)).map.image_source_eq_target.superset hx
    have hp0 := ((m.ends.endAt (.inl i)).mem_source_map p).1 hp
    have h1 := (m₁.ends.endAt (.inl i)).map.map_source
      (((m₁.ends.endAt (.inl i)).mem_source_map p).2 hp0)
    obtain ⟨q, hq, h2⟩ := h₁.incoming i h1
    have hq0 : q.1 < 0 := (show q.1 < -ρ from hq).trans_le (neg_nonpos.2 hρ)
    refine ⟨q, hq, ha ((hX.incoming i q hq0).trans ((hL.incoming i q hq0).symm.trans ?_))⟩
    refine (congrArg b h2).trans (Eq.trans ?_ (congrArg a (hY.apply_left i p hp0)).symm)
    refine (hl _ fun h => ?_).symm
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (m₁.ends.isEndSystem.disjoint (i := .inr k) (j := .inl i) (by simp)) hk h1
  · obtain ⟨p, hp, rfl⟩ := (m.ends.endAt (.inr k)).map.image_source_eq_target.superset hx
    have hp0 := ((m.ends.endAt (.inr k)).mem_source_map p).1 hp
    have h1 := (m₂.ends.endAt (.inr k)).map.map_source
      (((m₂.ends.endAt (.inr k)).mem_source_map p).2 hp0)
    obtain ⟨q, hq, h2⟩ := h₂.outgoing k h1
    have hq0 : 0 < q.1 := hρ.trans_lt hq
    refine ⟨q, hq, ha ((hX.outgoing k q hq0).trans ((hR.outgoing k q hq0).symm.trans ?_))⟩
    refine (congrArg b' h2).trans (Eq.trans ?_ (congrArg a (hY.apply_right k p hp0)).symm)
    refine (hr _ fun h => ?_).symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (m₂.ends.isEndSystem.disjoint (i := .inl i) (j := .inr k) (by simp)) hi h1

end FurtherProofs.InstantonKnot.Bordism

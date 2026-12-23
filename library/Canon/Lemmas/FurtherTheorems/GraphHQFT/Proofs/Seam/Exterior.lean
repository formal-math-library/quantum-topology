/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Embedding

/-!
# The exterior of a glued cut graph

The body, the exterior and the points of a cut graph glued from two parts are those of the parts.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsGlued.body_eq`: the body.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsGlued.exterior_eq`: the exterior.
* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsGlued.map_mem_support_iff`: the points of the graph.
-/

open Set Function RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **Two boxes on the same lines**, with the same ends, have the same points on every line. -/
theorem exists_eq_of_line {Y : Type*} [TopologicalSpace Y] [T2Space Y] {j n : ℝ × ℝ × ℝ → Y}
    (hj : ContinuousOn j box) (hj' : InjOn j box) (hn : ContinuousOn n box)
    (h : ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, n p = j (p.1, t, p.2.2))
    (h₀ : ∀ p ∈ box, p.2.1 = 0 ∨ p.2.1 = 1 → n p = j p) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, n (p.1, t, p.2.2) = j p := by
  obtain ⟨s, t₀, z⟩ := p
  have hm : ∀ t : I, (s, (t : ℝ), z) ∈ box := fun t => ⟨hp.1, t.2, hp.2.2⟩
  have hl : Continuous fun t : I => (s, (t : ℝ), z) := by fun_prop
  choose t ht e using fun t : I => h _ (hm t)
  let τ : I → I := fun r => ⟨t r, ht r⟩
  have hJ : Injective fun t : I => j (s, (t : ℝ), z) := fun a b hab =>
    Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hj' (hm a) (hm b) hab))
  have hτ : Continuous τ := ((hj.comp_continuous hl hm).isClosedEmbedding hJ).isEmbedding
    |>.continuous_iff.2 ((hn.comp_continuous hl hm).congr e)
  have hend : ∀ r : I, r = 0 ∨ r = 1 → τ r = r := fun r hr =>
    hJ ((e r).symm.trans (h₀ _ (hm r) (hr.imp (congrArg Subtype.val) (congrArg Subtype.val))))
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hτ
    ⟨0, (hend 0 (.inl rfl)).trans_le (⟨t₀, hp.2.1⟩ : I).2.1⟩
    ⟨1, le_of_le_of_eq (⟨t₀, hp.2.1⟩ : I).2.2 (hend 1 (.inr rfl)).symm⟩
  exact ⟨r, r.2, (e r).trans (congrArg (fun t => j (s, t, z)) (congrArg Subtype.val hr))⟩

namespace CutGraph

variable {V V' W : HQFT.Cobordism.{0} 2}

/-- **Other halves of an arc cover it.** -/
theorem Halves.exists_half_eq {Δ : CutGraph W} (H : Δ.Halves) (b : Δ.Arc) (e : Bool)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ e', ∃ t, (p.1, t, p.2.2) ∈ halfBox e' ∧
      H.half b e' (p.1, t, p.2.2) = Δ.arc b e p := by
  obtain ⟨t, ht, h⟩ := exists_eq_of_line (Δ.continuousOn_arc b e) (Δ.injOn_arc b e)
    (H.continuousOn_thick (Δ.strand b e)) (fun p hp => by
      simpa only [Δ.thick_strand] using H.exists_thick_eq (Δ.strand b e) hp)
    (fun p hp h => by simpa only [Δ.thick_strand] using H.thick_eq_of_end (Δ.strand b e) hp h) hp
  have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1, ht, hp.2.2⟩
  have hs := Δ.strand_fst b e
  by_cases hc : b ∈ Δ.cut
  · have he : (Δ.strand b e).1 = (b, e) := by rw [strand, dif_pos hc]
    have hm := mem_halfBox e hb
    rw [H.thick_of_mem (hs.symm ▸ hc), he] at h
    exact ⟨e, _, hm, h⟩
  · rw [← Halves.halfBox_union] at hb
    rcases hb with hb | hb
    all_goals
      rw [H.thick_of_notMem (hs.symm ▸ hc) hb, hs] at h
      exact ⟨_, _, hb, h⟩

namespace Embedding

variable {Γ : CutGraph V} {Γ' : CutGraph V'} {Δ : CutGraph W} {F : Embedding Γ Δ}
  {F' : Embedding Γ' Δ}

theorem image_body_subset : F.map '' Γ.body ⊆ Δ.body := by
  rintro _ ⟨v, hv | hv, rfl⟩
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hv
    exact .inl (mem_iUnion.2 ⟨F.coupon c, p, hp, (F.map_coupon c p hp).symm⟩)
  · obtain ⟨a, e, p, hp, rfl⟩ := mem_iUnion₂.1 hv
    obtain ⟨t, ht, h⟩ := F.exists_map_arc a e p hp
    exact .inr (mem_iUnion₂.2 ⟨_, e, (p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, h.symm⟩)

theorem map_mem_support {v : V.W} (hv : v ∈ Γ.support) : F.map v ∈ Δ.support := by
  rcases hv with hv | hv
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hv
    exact .inl (mem_iUnion.2 ⟨F.coupon c, p, hp, (F.map_coupon c p ⟨hp.1, hp.2.1, by
      rw [hp.2.2]; norm_num⟩).symm⟩)
  · obtain ⟨a, e, p, ⟨h₁ : p.1 = 1 / 2, h₂, h₃ : p.2.2 = 0⟩, rfl⟩ := mem_iUnion₂.1 hv
    obtain ⟨t, ht, h⟩ := F.exists_map_arc a e p
      ⟨by rw [h₁]; norm_num, h₂, by rw [h₃]; norm_num⟩
    exact .inr (mem_iUnion₂.2 ⟨_, e, (p.1, t, p.2.2), ⟨h₁, ht, h₃⟩, h.symm⟩)

namespace IsGlued

variable (h : F.IsGlued F')

include h

/-- The points of an arc of the glued graph are points of halves of arcs of the parts. -/
theorem exists_map_half_eq (b : Δ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    (∃ a e' t, F.arc a e' = b ∧ (p.1, t, p.2.2) ∈ halfBox e' ∧
      F.map (Γ.half a e' (p.1, t, p.2.2)) = Δ.arc b e p) ∨
    ∃ a e' t, F'.arc a e' = b ∧ (p.1, t, p.2.2) ∈ halfBox e' ∧
      F'.map (Γ'.half a e' (p.1, t, p.2.2)) = Δ.arc b e p := by
  obtain ⟨e', t, ht, H⟩ := h.halves.exists_half_eq b e hp
  obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h.exists_arc_eq b e'
  · exact .inl ⟨a, e', t, rfl, ht, (h.half_arc a e' _).symm.trans H⟩
  · exact .inr ⟨a, e', t, rfl, ht, (h.half_arc' a e' _).symm.trans H⟩

/-- **The body of a glued graph.** -/
theorem body_eq : Δ.body = F.map '' Γ.body ∪ F'.map '' Γ'.body := by
  refine Subset.antisymm ?_ (union_subset image_body_subset image_body_subset)
  have key : ∀ {V : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} (a e) {p : ℝ × ℝ × ℝ},
      p ∈ halfBox e → Γ.half a e p ∈ Γ.body := fun {V Γ} a e p hp => by
    obtain ⟨t, ht, h, -⟩ := Γ.exists_half_eq a e hp
    exact .inr (mem_iUnion₂.2 ⟨a, e, (p.1, t, p.2.2), ⟨hp.1.1, ht, hp.1.2.2⟩, h.symm⟩)
  rintro w (hw | hw)
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨c | c, rfl⟩ := h.bijective_coupon.2 c
    · exact .inl ⟨_, .inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩), F.map_coupon c p hp⟩
    · exact .inr ⟨_, .inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩), F'.map_coupon c p hp⟩
  · obtain ⟨b, e, p, hp, rfl⟩ := mem_iUnion₂.1 hw
    obtain ⟨a, e', t, -, ht, H⟩ | ⟨a, e', t, -, ht, H⟩ := h.exists_map_half_eq b e hp
    exacts [.inl ⟨_, key a e' ht, H⟩, .inr ⟨_, key a e' ht, H⟩]

theorem image_exterior_subset : F.map '' Γ.exterior ⊆ Δ.exterior := by
  have : IsManifold (𝓡∂ (2 + 1)) 1 V.W := .of_le (n := ∞) (by simp)
  have hd := closure_minimal ((ModelWithCorners.dense_interior (𝓡∂ (2 + 1))
    (M := V.W)).open_subset_closure_inter Γ.isCompact_body.isClosed.isOpen_compl) isClosed_closure
  rw [exterior, exterior, ← closure_compl, ← closure_compl]
  refine (image_mono hd).trans ((image_closure_subset_closure_image F.map.continuous).trans
    (closure_mono ?_))
  rintro _ ⟨v, ⟨hv, hi⟩, rfl⟩ hb
  rw [h.body_eq] at hb
  rcases hb with ⟨u, hu, e⟩ | ⟨u, hu, e⟩
  · exact hv (F.injective_map e ▸ hu)
  · exact disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hi
      (h.mem_boundary _ _ e.symm).1

/-- **The exterior of a glued graph.** -/
theorem exterior_eq : Δ.exterior = F.map '' Γ.exterior ∪ F'.map '' Γ'.exterior := by
  refine Subset.antisymm ?_ (union_subset h.image_exterior_subset h.symm.image_exterior_subset)
  rw [exterior, ← closure_compl]
  refine closure_minimal (fun w hw => ?_)
    ((Γ.isClosed_exterior.isCompact.image F.map.continuous).isClosed.union
      (Γ'.isClosed_exterior.isCompact.image F'.map.continuous).isClosed)
  rw [h.body_eq] at hw
  rcases h.range_union.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact .inl ⟨v, fun hv => hw (.inl ⟨v, interior_subset hv, rfl⟩), rfl⟩
  · exact .inr ⟨v, fun hv => hw (.inr ⟨v, interior_subset hv, rfl⟩), rfl⟩

/-- **The points of a glued graph.** -/
theorem map_mem_support_iff {v : V.W} : F.map v ∈ Δ.support ↔ v ∈ Γ.support := by
  refine ⟨?_, map_mem_support⟩
  rintro (hv | hv)
  · obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hv
    have hb : p ∈ box := ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩
    obtain ⟨c | c, rfl⟩ := h.bijective_coupon.2 c
    · exact .inl (mem_iUnion.2 ⟨c, p, hp, F.injective_map ((F.map_coupon c p hb).trans e)⟩)
    · exact absurd (h.mem_boundary _ _ (e.symm.trans (F'.map_coupon c p hb).symm)).2.1
        (Γ'.coupon_notMem_boundary c hb)
  · obtain ⟨b, e, ⟨s, t₀, z⟩, ⟨rfl : s = 1 / 2, ht₀, rfl : z = 0⟩, H₀⟩ := mem_iUnion₂.1 hv
    have key : ∀ a e' t, ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ halfBox e' →
        Γ.half a e' (1 / 2, t, 0) ∈ Γ.support := fun a e' t ht => by
      obtain ⟨t', ht', h, -⟩ := Γ.exists_half_eq a e' ht
      exact .inr (mem_iUnion₂.2 ⟨a, e', (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, h.symm⟩)
    obtain ⟨a, e', t, -, ht, H⟩ | ⟨a, e', t, rfl, ht, H⟩ := h.exists_map_half_eq b e
      (p := (1 / 2, t₀, 0)) ⟨by norm_num, ht₀, by norm_num⟩
    · rw [← F.injective_map (H.trans H₀)]
      exact key a e' t ht
    · obtain ⟨-, h₁, h₂⟩ := h.mem_boundary _ _ (H₀.symm.trans H.symm)
      obtain ⟨ha, rfl : t = 1 / 2⟩ := (Γ'.half_mem_boundary_iff a e' ht).1 h₁
      have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have e₁ := Γ'.half_middle ha e' (1 / 2) 0
      rw [e₁] at H
      have hc : F'.arc a e' ∉ Δ.cut := fun hc => by
        refine h₂ (H₀ ▸ H ▸ ?_)
        rw [F'.map_tile a e' hc _ hs _ hz, ← Δ.half_middle hc]
        exact (Δ.half_mem_boundary_iff _ _ ht).2 ⟨hc, rfl⟩
      obtain ⟨a₀, -, -, ht⟩ := h.goesOn' a ha e' hc
      rw [← F.injective_map ((ht _ hs _ hz).trans (H.trans H₀))]
      exact .inr (mem_iUnion₂.2 ⟨a₀, !e', (1 / 2, level (!e'), 0),
        ⟨rfl, by cases e' <;> norm_num [level], rfl⟩, rfl⟩)

end IsGlued

end Embedding

end CutGraph

end FurtherTheorems.GraphHQFT

end

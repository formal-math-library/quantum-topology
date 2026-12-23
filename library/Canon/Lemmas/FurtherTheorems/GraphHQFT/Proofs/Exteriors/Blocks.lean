/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Split
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetMap

/-!
# The blocks of ribbon graphs in two parts of a manifold

The blocks of ribbon graphs in two parts of a manifold, which end in the same tiles of the surface
between them, meet there like the blocks of one graph.

## Main definitions

* `FurtherTheory.GraphHQFT.tilePoint`: coordinates on the two halves of a tile.
* `FurtherTheory.GraphHQFT.unionBlock`: the blocks of both graphs.

## Main results

* `FurtherTheory.GraphHQFT.IsSplit.unionBlock_eq_unionBlock`: where they meet.
* `FurtherTheory.GraphHQFT.IsSplit.unionBlock_mem_interior_iff`: their inner points.
-/

open Set Filter Topology Manifold RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The point of the right (`true`) or left half of the unit tile at a distance from its middle line
and a height. -/
def tilePoint (κ : Bool) (u : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + outward κ * (u.1 / 2), u.2)

theorem tilePoint_mem (κ : Bool) {u : ℝ × ℝ} (hu : u ∈ unitTile) : tilePoint κ u ∈ unitTile := by
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hu
  refine ⟨?_, h₂⟩
  cases κ <;> simp only [tilePoint, outward] <;> constructor <;> norm_num <;> linarith

/-- The two halves cover the tile. -/
theorem exists_tilePoint_eq {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    ∃ κ, ∃ u ∈ unitTile, tilePoint κ u = q := by
  obtain ⟨x, z⟩ := q
  obtain ⟨⟨h₀, h₁⟩, hz⟩ := hq
  simp only at h₀ h₁
  rcases le_total x (1 / 2) with h | h
  · exact ⟨false, (1 - 2 * x, z), ⟨⟨by linarith, by linarith⟩, hz⟩, by
      simp only [tilePoint, outward]; congr 1; norm_num; ring⟩
  · exact ⟨true, (2 * x - 1, z), ⟨⟨by linarith, by linarith⟩, hz⟩, by
      simp only [tilePoint, outward]; congr 1; norm_num; ring⟩

variable {W W' V : HQFT.Cobordism.{0} 2} {S ι : Type*} {i : S → W.W} {i' : S → W'.W} {j : W.W → V.W}
  {j' : W'.W → V.W} {tile : ι → ℝ × ℝ → S} {Γ : RibbonGraph W} {Γ' : RibbonGraph W'}
  {t : ι → Fin Γ.arcs × Bool} {t' : ι → Fin Γ'.arcs × Bool}

namespace RibbonGraph.IsTiled

variable (h : Γ.IsTiled i tile t)

include h

theorem free (a : ι) : ¬ ∃ l : Γ.Leg, l.tip = t a := by
  rintro ⟨l, hl⟩
  exact h.notMem_legs a l.1 l.2.1 (hl ▸ List.get_mem _ _)

/-- The ends of the blocks in the halves of a tile. -/
theorem block_eq (a : ι) (κ : Bool) {u : ℝ × ℝ} (hu : u ∈ unitTile) :
    block (t a, κ == (t a).2) (1, u) = i (tile a (tilePoint κ u)) := by
  have hκ : ((κ == (t a).2) == (t a).2) = κ := by cases κ <;> cases (t a).2 <;> rfl
  rw [block_free (h.free a), h.apply_tile a _ (tilePoint_mem κ hu)]
  simp only [armBlock, hκ, AffineMap.lineMap_apply_one, tilePoint]

/-- A block that meets the surface ends in half a tile. -/
theorem exists_eq_flank (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) {a : Γ.Flank} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) {m : S} (e : i m = block a p) :
    p.1 = 1 ∧ ∃ c κ, a = (t c, κ == (t c).2) := by
  obtain ⟨c, q, hq, rfl⟩ := h.exists_tile_eq m (by
    rw [e, ← iUnion_block hc]
    exact mem_iUnion.2 ⟨a, mem_image_of_mem _ hp⟩)
  obtain ⟨κ, u, hu, rfl⟩ := exists_tilePoint_eq hq
  rw [← h.block_eq c κ hu] at e
  rcases free_cases (a := (t c, κ == (t c).2)) (p := (1, u)) (h.free c) ⟨by norm_num, hu⟩ hp e with
    ⟨h₁, h₂⟩ | ⟨h₁, -⟩
  · exact ⟨h₂.symm, c, a.2 == (t c).2, Prod.ext h₁.symm (by cases a.2 <;> cases (t c).2 <;> rfl)⟩
  · norm_num at h₁

end RibbonGraph.IsTiled

/-- **The blocks of both graphs.** -/
def unionBlock (Γ : RibbonGraph W) (Γ' : RibbonGraph W') (j : W.W → V.W) (j' : W'.W → V.W) :
    Γ.Flank ⊕ Γ'.Flank → ℝ × ℝ × ℝ → V.W :=
  Sum.elim (fun a => j ∘ RibbonGraph.block a) fun a => j' ∘ RibbonGraph.block a

namespace IsSplit

variable (h : IsSplit i i' j j') (hΓ : Γ.IsTiled i tile t) (hΓ' : Γ'.IsTiled i' tile t')

include h

theorem continuousOn_unionBlock (a) : ContinuousOn (unionBlock Γ Γ' j j' a) box := by
  rcases a with a | a
  exacts [h.contMDiff.continuous.comp_continuousOn (RibbonGraph.continuousOn_block a),
    h.contMDiff'.continuous.comp_continuousOn (RibbonGraph.continuousOn_block a)]

theorem injOn_unionBlock (a) : InjOn (unionBlock Γ Γ' j j' a) box := by
  rcases a with a | a
  exacts [h.isClosedEmbedding.injective.comp_injOn (RibbonGraph.injOn_block a),
    h.isClosedEmbedding'.injective.comp_injOn (RibbonGraph.injOn_block a)]

omit h in
theorem iUnion_unionBlock (hc : ∀ c, ∃ top, Γ.legs c top ≠ [])
    (hc' : ∀ c, ∃ top, Γ'.legs c top ≠ []) :
    ⋃ a, unionBlock Γ Γ' j j' a '' box = j '' Γ.body ∪ j' '' Γ'.body := by
  rw [← RibbonGraph.iUnion_block hc, ← RibbonGraph.iUnion_block hc', image_iUnion, image_iUnion,
    iUnion_sum]
  simp only [unionBlock, Sum.elim_inl, Sum.elim_inr, image_comp]

include hΓ hΓ'

/-- Blocks of different graphs meet in a tile, where they end. -/
theorem exists_tilePoint (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) {a : Γ.Flank} {b : Γ'.Flank}
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (e : j (RibbonGraph.block a p) = j' (RibbonGraph.block b q)) : ∃ c κ, ∃ u ∈ unitTile,
      RibbonGraph.block (t c, κ == (t c).2) (1, u) = RibbonGraph.block a p ∧
        RibbonGraph.block (t' c, κ == (t' c).2) (1, u) = RibbonGraph.block b q := by
  obtain ⟨m, e₁, e₂⟩ := h.exists_eq _ _ e
  obtain ⟨c, q₀, hq₀, rfl⟩ := hΓ.exists_tile_eq m (by
    rw [e₁, ← RibbonGraph.iUnion_block hc]
    exact mem_iUnion.2 ⟨a, mem_image_of_mem _ hp⟩)
  obtain ⟨κ, u, hu, rfl⟩ := exists_tilePoint_eq hq₀
  exact ⟨c, κ, u, hu, (hΓ.block_eq c κ hu).trans e₁, (hΓ'.block_eq c κ hu).trans e₂⟩

theorem block_eq_block (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) {a : Γ.Flank} {b : Γ'.Flank}
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (e : j (RibbonGraph.block a p) = j' (RibbonGraph.block b q)) : p.2 = q.2 ∧ (p.2.1 = 0 ∨
      ∀ u ∈ unitTile, j (RibbonGraph.block a (p.1, u)) = j' (RibbonGraph.block b (q.1, u))) := by
  obtain ⟨c, κ, u, hu, e₁, e₂⟩ := h.exists_tilePoint hΓ hΓ' hc hp e
  have hb : ((1, u) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, hu⟩
  obtain ⟨h₁, h₁'⟩ := RibbonGraph.block_eq_block hb hp e₁
  obtain ⟨h₂, h₂'⟩ := RibbonGraph.block_eq_block hb hq e₂
  refine ⟨h₁.symm.trans h₂, ?_⟩
  rcases h₁' with h₀ | h₁'
  · exact Or.inl (h₁ ▸ h₀)
  rcases h₂' with h₀ | h₂'
  · exact Or.inl (h₁ ▸ h₀)
  refine Or.inr fun v hv => ?_
  rw [← h₁' v.1 hv.1 v.2 hv.2, ← h₂' v.1 hv.1 v.2 hv.2]
  exact (congrArg j (hΓ.block_eq c κ hv)).trans
    ((h.apply_eq _).trans (congrArg j' (hΓ'.block_eq c κ hv)).symm)

/-- **Blocks of both graphs meet** like the blocks of one graph. -/
theorem unionBlock_eq_unionBlock (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) {a b} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box)
    (e : unionBlock Γ Γ' j j' a p = unionBlock Γ Γ' j j' b q) : p.2 = q.2 ∧ (p.2.1 = 0 ∨
      ∀ u ∈ unitTile, unionBlock Γ Γ' j j' a (p.1, u) = unionBlock Γ Γ' j j' b (q.1, u)) := by
  rcases a with a | a <;> rcases b with b | b
  · exact (RibbonGraph.block_eq_block hp hq (h.isClosedEmbedding.injective e)).imp_right fun H =>
      H.imp_right fun H u hu => congrArg j (H u.1 hu.1 u.2 hu.2)
  · exact h.block_eq_block hΓ hΓ' hc hp hq e
  · obtain ⟨h₁, h₂⟩ := h.block_eq_block hΓ hΓ' hc hq hp e.symm
    exact ⟨h₁.symm, Or.imp (fun h₀ => h₁ ▸ h₀) (fun H u hu => (H u hu).symm) h₂⟩
  · exact (RibbonGraph.block_eq_block hp hq (h.isClosedEmbedding'.injective e)).imp_right fun H =>
      H.imp_right fun H u hu => congrArg j' (H u.1 hu.1 u.2 hu.2)

/-- The inner points of the blocks. -/
theorem unionBlock_mem_interior_iff {a} {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    unionBlock Γ Γ' j j' a p ∈ interior (j '' Γ.body ∪ j' '' Γ'.body) ↔
      p.2.1 < 1 ∧ |p.2.2| < 1 := by
  rw [mem_interior_union_iff h.isClosedEmbedding h.isClosedEmbedding' h.range_union
    fun _ _ => h.mem_body_iff hΓ hΓ']
  rcases a with a | a
  · rw [← RibbonGraph.block_mem_interior_iff (a := a) hp]
    exact ⟨fun H => H.1 _ rfl, fun H => ⟨fun w e => h.isClosedEmbedding.injective e ▸ H, fun w e =>
      (h.mem_interior_iff hΓ hΓ' e.symm).1 H⟩⟩
  · rw [← RibbonGraph.block_mem_interior_iff (a := a) hp]
    exact ⟨fun H => H.2 _ rfl, fun H => ⟨fun w e => (h.mem_interior_iff hΓ hΓ' e).2 H, fun w e =>
      h.isClosedEmbedding'.injective e ▸ H⟩⟩

end IsSplit

end FurtherTheory.GraphHQFT

end

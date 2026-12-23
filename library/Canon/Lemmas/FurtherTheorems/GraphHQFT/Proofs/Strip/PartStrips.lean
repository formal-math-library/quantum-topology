/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# Strips of a part of a ribbon graph

A ribbon graph in a piece of a manifold is a part of a larger one.  Its arcs that end on the
boundary of the piece run there along the strips of the larger graph.  Then the strips of the part
have coordinates in which they are strips of the larger graph.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_stripMap`: the coordinates.
-/

open Set Function RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W}

/-- The strip next to a coupon of a part of a graph is that of the graph. -/
theorem block_eq_of_leg {j : V.W → W.W} {arc : Fin Γ.arcs → Fin Δ.arcs}
    {coupon : Fin Γ.coupons → Fin Δ.coupons}
    (hl : ∀ c top, Δ.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id))
    (hb : ∀ c, EqOn (Δ.coupon (coupon c)) (j ∘ Γ.coupon c) box)
    (hleg : ∀ l : Γ.Leg, ∀ u ∈ Icc (0 : ℝ) 1, |u - level l.tip.2| ≤ 1 / 2 → ∀ z ∈ Icc (-1 : ℝ) 1,
      Δ.arc (arc l.tip.1) (1 / 2, u, z) = j (Γ.arc l.tip.1 (1 / 2, u, z)))
    (l : Γ.Leg) (o : Bool) {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    block ((arc l.tip.1, l.tip.2), o) (p.1, 0, p.2) = j (block (l.tip, o) (p.1, 0, p.2)) := by
  obtain ⟨c, top, i⟩ := l
  have hn : (Γ.legs c top).length = (Δ.legs (coupon c) top).length := by
    rw [hl, List.length_map]
  let l' : Δ.Leg := ⟨coupon c, top, i.cast hn⟩
  have ht : l'.tip = (arc (Leg.tip (Γ := Γ) ⟨c, top, i⟩).1, (Leg.tip (Γ := Γ) ⟨c, top, i⟩).2) := by
    simp [l', Leg.tip, hl, Prod.map]
  obtain ⟨s, ζ⟩ := p
  obtain ⟨⟨h₀, h₁⟩, hζ⟩ := hp
  simp only at h₀ h₁ hζ
  rw [← ht]
  rcases le_total s (1 / 2) with h | h
  · rw [block_zero_arm l' o h, block_zero_arm _ o h, ht]
    refine hleg _ _ ((convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _)
      ⟨by linarith, by linarith⟩) ?_ _ hζ
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, abs_le]
    cases (Leg.tip (Γ := Γ) ⟨c, top, i⟩).2 <;> simp only [level] <;> constructor <;>
      norm_num <;> linarith
  · obtain ⟨q, rfl, e⟩ := block_zero_seat l' o h h₁ hζ
    obtain ⟨q', rfl, e'⟩ := block_zero_seat (Γ := Γ) ⟨c, top, i⟩ o h h₁ hζ
    have hp : legPlace l'.2.2 l'.2.1 = legPlace i top :=
      Subtype.ext (by simp only [legPlace, l', hn, Fin.val_cast])
    rw [e, e', hp]
    exact hb c ⟨(convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (legPlace i top).2.1
      ⟨by nlinarith, by nlinarith⟩, (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) (level_mem _)
        ⟨by linarith, by linarith⟩, hζ⟩

/-- **The strips of a part of a ribbon graph.**  Let the map `j` carry the coupons of `Γ` to those
of `Δ`, with the strips of the arcs next to them, and let the strips of `Γ` at its free ends run
along the strips of `Δ`.  In other coordinates the strips of `Γ` are those of `Δ`. -/
theorem exists_stripMap {j : V.W → W.W} (hc : Continuous j) (hj : Injective j)
    {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons}
    (hl : ∀ c top, Δ.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id))
    (hb : ∀ c, EqOn (Δ.coupon (coupon c)) (j ∘ Γ.coupon c) box)
    (hleg : ∀ l : Γ.Leg, ∀ u ∈ Icc (0 : ℝ) 1, |u - level l.tip.2| ≤ 1 / 2 → ∀ z ∈ Icc (-1 : ℝ) 1,
      Δ.arc (arc l.tip.1) (1 / 2, u, z) = j (Γ.arc l.tip.1 (1 / 2, u, z)))
    (hfree : ∀ a, (¬ ∃ l : Γ.Leg, l.tip = a) → ∀ p ∈ stripBox, ∃ t ∈ Icc (0 : ℝ) 1,
      block ((arc a.1, a.2), false) (p.1, 0, p.2) =
        j (Γ.arc a.1 (1 / 2, AffineMap.lineMap (1 / 2) (level a.2) t, p.2)) ∧
          (p.1 = 0 → t = 0) ∧ (p.1 = 1 → t = 1)) :
    ∃ A : Γ.StripMap, (∀ a, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map a (1, ζ) = (1, ζ)) ∧
      ∀ a, ∀ p ∈ stripBox, block ((arc a.1, a.2), false) (p.1, 0, p.2) =
        j (block (a, false) ((A.map a p).1, 0, (A.map a p).2)) := by
  have key : ∀ (a : Fin Γ.arcs × Bool) (p : ℝ × ℝ), p ∈ stripBox → ∃ q ∈ stripBox, q.2 = p.2 ∧
      (∀ e, p.1 = level e → q.1 = level e) ∧ block ((arc a.1, a.2), false) (p.1, 0, p.2) =
        j (block (a, false) (q.1, 0, q.2)) := by
    intro a p hp
    by_cases h : ∃ l : Γ.Leg, l.tip = a
    · obtain ⟨l, rfl⟩ := h
      exact ⟨p, hp, rfl, fun _ => id, block_eq_of_leg hl hb hleg l false hp⟩
    · obtain ⟨t, ht, e, h₀, h₁⟩ := hfree a h p hp
      refine ⟨(t, p.2), ⟨ht, hp.2⟩, rfl, fun e => ?_, e.trans ?_⟩
      · cases e
        exacts [h₀, h₁]
      · rw [block_free h, armBlock]
        simp
  choose! F hF h₂ h₁ hB using key
  have hc' : ∀ a, ContinuousOn (F a) stripBox := by
    intro a
    have : CompactSpace stripBox := isCompact_iff_compactSpace.1 isCompact_stripBox
    let σ : stripBox → W.W := fun p => j (block (a, false) (p.1.1, 0, p.1.2))
    have hσ : Topology.IsEmbedding σ :=
      ((hc.comp (continuousOn_iff_continuous_domRestrict.1
        (continuousOn_strip (a, false)))).isClosedEmbedding
          (hj.comp (injOn_iff_injective.1 (injOn_strip (a, false))))).isEmbedding
    have : Continuous fun p : stripBox => (⟨F a p, hF a p p.2⟩ : stripBox) :=
      hσ.continuous_iff.2 ((continuousOn_iff_continuous_domRestrict.1
        (continuousOn_strip ((arc a.1, a.2), false))).congr fun p => hB a p p.2)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp this)
  have hl' : ∀ a e, ∀ ζ ∈ Icc (-1 : ℝ) 1, F a (level e, ζ) = (level e, ζ) := fun a e ζ hζ =>
    Prod.ext (h₁ a _ ⟨level_mem e, hζ⟩ e rfl) (h₂ a _ ⟨level_mem e, hζ⟩)
  refine ⟨⟨F, hc', fun a => ⟨fun p hp => hF a p hp, fun p hp q hq h => ?_, fun q hq => ?_⟩,
    fun a s z => hl' a s _ (outward_mem z), fun a b p hp q hq h => ?_⟩, fun a => hl' a true, hB⟩
  · refine injOn_strip ((arc a.1, a.2), false) hp hq ((hB a p hp).trans ?_)
    rw [h]
    exact (hB a q hq).symm
  · have hm : MapsTo (fun x : ℝ => (x, q.2)) (Icc 0 1) stripBox := fun x hx => ⟨hx, hq.2⟩
    have h₃ : ContinuousOn (fun x => (F a (x, q.2)).1) (Icc 0 1) :=
      ((hc' a).comp (by fun_prop) hm).fst
    obtain ⟨x, hx, h⟩ := intermediate_value_Icc zero_le_one h₃ (by
      rw [show F a (0, q.2) = _ from hl' a false _ hq.2,
        show F a (1, q.2) = _ from hl' a true _ hq.2]
      exact hq.1)
    exact ⟨(x, q.2), hm hx, Prod.ext h (h₂ a _ (hm hx))⟩
  · have h₃ : p.2 = q.2 := (Prod.ext_iff.1 (block_eq_block (mem_box_of_mem_stripBox hp)
      (mem_box_of_mem_stripBox hq) h).1).2
    rcases strip_eq_cases hp hq h with ⟨e, e'⟩ | ⟨e, e₁, e₂⟩
    · obtain ⟨a, o⟩ := a
      obtain ⟨b, o'⟩ := b
      obtain rfl : a = b := e
      rw [← Prod.ext e' h₃]
      exact block_zero_eq a o o' (hF a p hp)
    · rw [show p = (level e, p.2) from Prod.ext e₁ rfl, hl' _ _ _ hp.2,
        show q = (level e, q.2) from Prod.ext e₂ rfl, hl' _ _ _ hq.2]
      rwa [e₁, e₂] at h

end FurtherTheory.GraphHQFT.RibbonGraph

end

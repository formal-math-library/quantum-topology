/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabiliseEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Halves
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar

/-!
# Lines in front of an arc with an inserted coupon

The lines in front of the pieces of the divided arc and of the inserted coupon are in front of this
arc, and so are those behind them.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.homotopic_of_line`: paths in such a line.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.arc_end`: the ends of arcs are kept.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.block_piece_mem`, `exists_block_half`: the lines of
  the new halves of arcs and of the old ones.
-/

open Set RibbonGraphB DefectTQFT.SurgeryHQFT
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- The middle line of the box at a height. -/
def lineAt (z : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {1 / 2} ×ˢ Icc 0 1 ×ˢ {z}

theorem lineAt_subset {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : lineAt z ⊆ box := by
  rintro ⟨s, t, z'⟩ ⟨rfl : s = 1 / 2, ht, rfl : z' = z⟩
  exact ⟨by norm_num, ht, hz⟩

/-- The straight path from a point in front of an arc to the middle. -/
theorem copyPath_mem_lineAt (r : Fin Γ.arcs) {a : unitSquare} (ha : a.1.1 = 1 / 2) (s : I) :
    (Γ.copyPath (.inl r) a centre s : W.W) ∈ Γ.arc r '' lineAt 1 := by
  refine mem_image_of_mem _ ⟨?_, (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem
    a.2 centre.2 s.2).2, rfl⟩
  change AffineMap.lineMap a.1.1 (1 / 2) (s : ℝ) = 1 / 2
  rw [ha, AffineMap.lineMap_same_apply]

/-- Paths in front of an arc or behind it with the same ends are homotopic. -/
theorem homotopic_of_line (r : Fin Γ.arcs) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hz₀ : z ≠ 0)
    {x y : ↥Γ.supportᶜ} {α β : Path x y} (hα : ∀ s, (α s : W.W) ∈ Γ.arc r '' lineAt z)
    (hβ : ∀ s, (β s : W.W) ∈ Γ.arc r '' lineAt z) : α.Homotopic β :=
  Γ.homotopic_of_convex isCompact_box (Γ.continuousOn_thick (.inl r)) (Γ.injOn_thick (.inl r))
    ((convex_singleton _).prod ((convex_Icc _ _).prod (convex_singleton _))) (lineAt_subset hz)
      (fun p hp => Γ.thick_notMem (.inl r) (lineAt_subset hz hp)
        (by rwa [show p.2.2 = z from hp.2.2])) α β hα hβ

/-- Two points in front of an arc or behind it are joined there by a path. -/
theorem exists_linePath (r : Fin Γ.arcs) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hz₀ : z ≠ 0)
    {w v : ↥Γ.supportᶜ} (hw : (w : W.W) ∈ Γ.arc r '' lineAt z)
    (hv : (v : W.W) ∈ Γ.arc r '' lineAt z) :
    ∃ p : Path w v, ∀ s, (p s : W.W) ∈ Γ.arc r '' lineAt z := by
  have hb : ∀ t : I, ((1 / 2, (t : ℝ), z) : ℝ × ℝ × ℝ) ∈ lineAt z := fun t => ⟨rfl, t.2, rfl⟩
  let l : C(I, ↥Γ.supportᶜ) := ⟨fun t => ⟨Γ.arc r (1 / 2, t, z),
    Γ.thick_notMem (.inl r) (lineAt_subset hz (hb t)) hz₀⟩,
      ((Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop)
        fun t => lineAt_subset hz (hb t)).subtype_mk _⟩
  have key : ∀ {w : ↥Γ.supportᶜ}, (w : W.W) ∈ Γ.arc r '' lineAt z → ∃ t, w = l t := by
    rintro w ⟨⟨s, t, z'⟩, ⟨rfl : s = 1 / 2, ht, rfl : z' = z⟩, h⟩
    exact ⟨⟨t, ht⟩, Subtype.ext h.symm⟩
  obtain ⟨t, rfl⟩ := key hw
  obtain ⟨t', rfl⟩ := key hv
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact ⟨(PathConnectedSpace.somePath t t').map l.continuous, fun s => mem_image_of_mem _ (hb _)⟩

/-- **The degrees of paths in front of an arc** or behind it are given by elements at their ends. -/
theorem exists_deg_line {G : Type*} [Group G] (ψ : PathDegree ↥Γ.supportᶜ G) (r : Fin Γ.arcs)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hz₀ : z ≠ 0) : ∃ u : ↥Γ.supportᶜ → G, ∀ {w v : ↥Γ.supportᶜ}
      (p : Path w v), (∀ s, (p s : W.W) ∈ Γ.arc r '' lineAt z) → ψ.deg p = u w * (u v)⁻¹ := by
  have hm : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ lineAt z := ⟨rfl, by norm_num, rfl⟩
  let m : ↥Γ.supportᶜ := ⟨Γ.arc r (1 / 2, 1 / 2, z),
    Γ.thick_notMem (.inl r) (lineAt_subset hz hm) hz₀⟩
  have h : ∀ w : ↥Γ.supportᶜ, ∃ u : G, ∀ p : Path w m,
      (∀ s, (p s : W.W) ∈ Γ.arc r '' lineAt z) → ψ.deg p = u := fun w => by
    by_cases hw : (w : W.W) ∈ Γ.arc r '' lineAt z
    · obtain ⟨q, hq⟩ := Γ.exists_linePath r hz hz₀ hw (v := m) (mem_image_of_mem _ hm)
      exact ⟨ψ.deg q, fun p hp => ψ.deg_congr (Γ.homotopic_of_line r hz hz₀ hp hq)⟩
    · exact ⟨1, fun p hp => (hw (p.source ▸ hp 0)).elim⟩
  choose u hu using h
  refine ⟨u, fun {w v} p hp => ?_⟩
  obtain ⟨q, hq⟩ := Γ.exists_linePath r hz hz₀ (w := v) (v := m) (p.target ▸ hp 1)
    (mem_image_of_mem _ hm)
  rw [eq_mul_inv_iff_mul_eq, ← hu v q hq, ← ψ.deg_trans]
  refine hu w _ fun s => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

namespace Insertion

variable (J : Γ.Insertion Γ')

/-- The place of an arc on an old coupon. -/
theorem legPlace_leg (l : Γ.Leg) :
    legPlace (J.leg l).2.2 (J.leg l).2.1 = legPlace l.2.2 l.2.1 := by
  have h : (Γ'.legs (J.leg l).1 (J.leg l).2.1).length = (Γ.legs l.1 l.2.1).length := by
    rw [J.legs_eq, List.length_map]
    rfl
  exact Subtype.ext (Prod.ext (congrArg (portPlace · l.2.2 (1 / 2)) h) rfl)

theorem legPlace_inner (e : Bool) : (legPlace (J.inner e).2.2 (J.inner e).2.1).1.1 = 1 / 2 := by
  refine (congrArg (portPlace · 0 (1 / 2)) (J.length_inner (J.below.2 != e))).trans ?_
  norm_num [portPlace]

theorem arc_mem_lineAt (r : Fin Γ'.arcs) {t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) : Γ'.arc r (1 / 2, t, z) ∈ Γ.arc (J.arc r) '' lineAt z := by
  obtain ⟨t, ht, h⟩ := J.exists_arc_mid r ht hz
  exact ⟨(1 / 2, t, z), ⟨rfl, ht, rfl⟩, h.symm⟩

/-- **The ends of arcs are kept.** -/
theorem arc_end (a : Fin Γ.arcs × Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ'.arc (J.half a).1 (1 / 2, level a.2, z) = Γ.arc a.1 (1 / 2, level a.2, z) := by
  by_cases h : ∃ l : Γ.Leg, l.tip = a
  · obtain ⟨l, rfl⟩ := h
    have key : ∀ {Δ : RibbonGraph W} (l : Δ.Leg), Δ.arc l.tip.1 (1 / 2, level l.tip.2, z) =
        Δ.coupon l.1 ((legPlace l.2.2 l.2.1).1.1, (legPlace l.2.2 l.2.1).1.2, z) := fun {Δ} l => by
      refine (Δ.arc_level l.1 l.2.1 l.2.2 (s := 1 / 2) (by norm_num) hz).trans
        (congrArg (Δ.coupon l.1) ?_)
      simpa [legPlace] using joint_half_add (Δ.legs l.1 l.2.1).length l.2.2 l.tip.2 l.2.1 true 0 z
    have h₁ := key (J.leg l)
    rw [J.legPlace_leg, J.tip_leg] at h₁
    refine h₁.trans (Eq.trans ?_ (key l).symm)
    exact J.coupon_eq l.1 ⟨(legPlace l.2.2 l.2.1).2.1, (legPlace l.2.2 l.2.1).2.2, hz⟩
  · have hb := tip_mem_boundary_iff.2 fun c top ha => by
      obtain ⟨i, hi⟩ := List.get_of_mem ha
      exact h ⟨⟨c, top, i⟩, hi⟩
    obtain ⟨r, hr, H⟩ := J.exists_end hb
    rcases J.half_cases (r, a.2) with ⟨a', ha⟩ | ⟨e, he⟩
    · obtain rfl : a' = a := Prod.ext ((J.arc_half a').symm.trans
        ((congrArg (fun b => J.arc b.1) ha).trans hr))
          ((J.half_snd a').symm.trans (congrArg Prod.snd ha))
      rw [ha]
      exact H z hz
    · have h' : Γ'.tip (r, a.2) ∈ (𝓡∂ (2 + 1)).boundary W.W :=
        (congrArg (· ∈ (𝓡∂ (2 + 1)).boundary W.W) (H 0 (by norm_num))).mpr hb
      rw [he, ← J.tip_inner] at h'
      exact (tip_mem_boundary_iff.1 h' _ _ (List.get_mem _ _)).elim

/-- **The lines of the new halves** at the inserted coupon are at the divided arc. -/
theorem block_piece_mem (e o : Bool) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    block ((J.piece e, e), o) (s, 0, z) ∈ Γ.arc J.whole '' lineAt z := by
  rw [← J.tip_inner]
  rcases le_total s (1 / 2) with h | h
  · rw [block_zero_arm _ _ h]
    have := J.arc_mem_lineAt (J.inner e).tip.1 ((convex_Icc (0 : ℝ) 1).lineMap_mem (x := 1 / 2)
      (by norm_num) (level_mem (J.inner e).tip.2) (t := 2 * s)
        ⟨by linarith [hs.1], by linarith⟩) hz
    rwa [J.tip_inner, J.arc_piece, ← J.tip_inner] at this
  · obtain ⟨q, rfl, h'⟩ := block_zero_seat (J.inner e) o h hs.2 hz
    rw [h', J.legPlace_inner, AffineMap.lineMap_same_apply]
    obtain ⟨t, ht, h'⟩ := J.inserted _ ((convex_Icc (0 : ℝ) 1).lineMap_mem (x := 1 / 2)
      (by norm_num) (level_mem (J.inner e).2.1) (t := 2 - 2 * s)
        ⟨by linarith [hs.2], by linarith⟩) z hz
    exact ⟨(1 / 2, t, z), ⟨rfl, ht, rfl⟩, h'.symm⟩

theorem exists_leg_half {a : Fin Γ.arcs × Bool} (h : ∃ l : Γ'.Leg, l.tip = J.half a) :
    ∃ l : Γ.Leg, l.tip = a := by
  obtain ⟨l, hl⟩ := h
  rcases J.leg_cases l with ⟨l, rfl⟩ | ⟨e, rfl⟩
  · exact ⟨l, J.half_injective ((J.tip_leg l).symm.trans hl)⟩
  · exact (J.half_ne_piece a e (hl.symm.trans (J.tip_inner e))).elim

/-- **The lines of the other halves** are the old ones on a coupon, and then at the arc. -/
theorem exists_block_half (a : Fin Γ.arcs × Bool) (o : Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc u 1, block (J.half a, o) (s, 0, z) = block (a, o) (s, 0, z)) ∧
        ∀ s ∈ Icc 0 u, block (J.half a, o) (s, 0, z) ∈ Γ.arc a.1 '' lineAt z ∧
          block (a, o) (s, 0, z) ∈ Γ.arc a.1 '' lineAt z := by
  have hq : ∀ {x s : ℝ}, x ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (1 / 2) x s ∈ Icc (0 : ℝ) 1 := fun hx hs =>
    (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) hx hs
  by_cases h : ∃ l : Γ.Leg, l.tip = a
  · obtain ⟨l, rfl⟩ := h
    refine ⟨1 / 2, by norm_num, fun s hs => ?_, fun s hs => ⟨?_, ?_⟩⟩
    · rw [← J.tip_leg]
      obtain ⟨q, rfl, h₁⟩ := block_zero_seat l o hs.1 hs.2 hz
      obtain ⟨q, rfl, h₂⟩ := block_zero_seat (J.leg l) o hs.1 hs.2 hz
      rw [h₁, h₂, J.legPlace_leg]
      exact J.coupon_eq l.1 ⟨hq (legPlace l.2.2 l.2.1).2.1 ⟨by nlinarith [hs.1, hs.2], by
        nlinarith [sq_nonneg (2 * s - 1)]⟩, hq (level_mem _) ⟨by linarith [hs.2], by
          linarith [hs.1]⟩, hz⟩
    · rw [← J.tip_leg, block_zero_arm _ _ hs.2]
      have := J.arc_mem_lineAt (J.leg l).tip.1 (hq (level_mem (J.leg l).tip.2) (s := 2 * s)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩) hz
      rwa [J.tip_leg, J.arc_half, ← J.tip_leg] at this
    · rw [block_zero_arm _ _ hs.2]
      exact mem_image_of_mem _ ⟨rfl, hq (level_mem _) ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  · have h' := mt J.exists_leg_half h
    refine ⟨1, by norm_num, fun s hs => ?_, fun s hs => ⟨?_, ?_⟩⟩
    · obtain rfl : s = 1 := le_antisymm hs.2 hs.1
      rw [block_free h', block_free h, armBlock, armBlock]
      simpa [J.half_snd] using J.arc_end a hz
    · rw [block_free h', armBlock]
      have := J.arc_mem_lineAt (J.half a).1 (hq (level_mem (J.half a).2) hs) hz
      rw [J.arc_half] at this
      simpa using this
    · rw [block_free h, armBlock]
      exact mem_image_of_mem _ ⟨by simp, hq (level_mem _) hs, rfl⟩

end Insertion

end FurtherTheory.GraphHQFT.RibbonGraph

end

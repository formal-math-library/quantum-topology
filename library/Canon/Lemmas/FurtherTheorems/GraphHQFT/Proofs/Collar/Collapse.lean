/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Push

/-!
# A collar that follows the arcs is collapsed

A part of a collar that follows the arcs of a graph is collapsed onto the surface.  In the meantime
points off the graph stay off the graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.collapse`: the motion.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.collapse_push`,
  `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.collapse_cylinderMap`: its end does not see the push,
  and sends the cylinder to the surface.
-/

open Set Function Manifold HQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
  {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o) (c : Γ.Collar E.incl)

/-- The collar meets the graph in the lines over the marked points. -/
theorem map_mem_support_iff {t : EuclideanHalfSpace 1} {m : L.M} :
    c.map (t, m) ∈ Γ.support ↔ ∃ a, L.tile a (1 / 2, 0) = m := by
  constructor
  · rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨d, p, ⟨h₁, h₂, h₃ : p.2.2 = 0⟩, h⟩ := h
      exact (E.map_notMem_coupon c t m d ⟨p, ⟨h₁, h₂, by norm_num [h₃]⟩, h⟩).elim
    · obtain ⟨a, e, ⟨s, l, z⟩, ⟨rfl : s = 1 / 2, hl, rfl : z = 0⟩, h⟩ := h
      rw [← Γ.thick_strand] at h
      obtain ⟨b, -, hb, -⟩ := E.exists_of_map_eq c ⟨by norm_num, hl, by norm_num⟩ h.symm
      exact ⟨b, hb⟩
  · rintro ⟨a, rfl⟩
    rw [E.map_tile c a ⟨by norm_num, by norm_num⟩]
    exact .inr (mem_iUnion₂.2 ⟨_, _, (1 / 2, _, 0),
      ⟨rfl, E.strandHeight_mem c a (halfLineCoord_nonneg t), rfl⟩, rfl⟩)

/-- The heights in the collar in the collapse: at the end all that are at most three are zero. -/
def collapseHeight (τ t : ℝ) : ℝ :=
  3 * collapseProfile τ (t / 3)

theorem collapseHeight_nonneg (τ : I) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ collapseHeight τ t :=
  mul_nonneg zero_le_three (collapseProfile_nonneg τ.2.1 τ.2.2 (by positivity))

theorem collapseHeight_of_ge (τ : ℝ) {t : ℝ} (ht : 6 ≤ t) : collapseHeight τ t = t := by
  rw [collapseHeight, collapseProfile_of_two_le τ (by linarith)]
  ring

theorem collapseHeight_one_of_le {t : ℝ} (ht : t ≤ 3) : collapseHeight 1 t = 0 := by
  rw [collapseHeight, collapseProfile_one_of_le (by linarith), mul_zero]

theorem collapseHeight_zero (t : ℝ) : collapseHeight 0 t = t := by
  rw [collapseHeight, Manifold.collapseProfile_zero]
  ring

theorem collapseHeight_apply_zero (τ : ℝ) : collapseHeight τ 0 = 0 := by
  rw [collapseHeight, zero_div, collapseProfile_apply_zero, mul_zero]

/-- **The collapse** of a part of the collar onto the surface. -/
def collapse : C(I × W.W, W.W) where
  toFun q := collarTwist c.map (collapseHeight q.1) q.2
  continuous_toFun := by
    have h := continuous_collarTwist_family (T := ℝ)
      (.of_continuous_injective_isOpenMap c.isLocalDiffeomorph.contMDiff.continuous c.injective
        c.isLocalDiffeomorph.isOpenMap) (φ := collapseHeight)
      (continuous_const.mul (continuous_collapseProfile.comp
        (continuous_fst.prodMk (continuous_snd.div_const 3)))) (R := 6)
      fun τ _ => collapseHeight_of_ge τ
    exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

theorem collapse_map (τ : I) (t : EuclideanHalfSpace 1) (m : L.M) :
    E.collapse c (τ, c.map (t, m)) = c.map (halfLineMap (collapseHeight τ) t, m) :=
  collarTwist_apply c.injective _ _

theorem collapse_of_notMem (τ : I) {w : W.W} (hw : w ∉ range c.map) : E.collapse c (τ, w) = w :=
  collarTwist_of_notMem_range hw _

theorem collapse_zero (w : W.W) : E.collapse c (0, w) = w :=
  congrFun ((collarTwist_congr c.injective fun t _ => collapseHeight_zero t).trans
    (collarTwist_id c.injective)) w

/-- The surface stays fixed. -/
theorem collapse_incl (τ : I) (m : L.M) : E.collapse c (τ, E.incl m) = E.incl m := by
  rw [← c.map_zero, collapse_map, halfLineMap_eq_self]
  rw [halfLineCoord_mk_of_nonneg le_rfl, collapseHeight_apply_zero]

/-- Points off the graph stay off the graph. -/
theorem collapse_notMem (τ : I) {w : W.W} (hw : w ∉ Γ.support) :
    E.collapse c (τ, w) ∉ Γ.support := by
  by_cases h : w ∈ range c.map
  · obtain ⟨⟨t, m⟩, rfl⟩ := h
    rw [collapse_map, map_mem_support_iff]
    rwa [map_mem_support_iff] at hw
  · rwa [E.collapse_of_notMem c τ h]

/-- At the end the push is not seen. -/
theorem collapse_push (w : W.W) : E.collapse c (1, E.push c w) = E.collapse c (1, w) := by
  refine (collarTwist_collarTwist c.injective
    (fun _ ht => zero_le_one.trans (one_le_pushHeight ht)) w).trans
      (congrFun (collarTwist_congr c.injective fun t _ => ?_) w)
  rcases le_total t 3 with h | h
  · exact (collapseHeight_one_of_le ((strictMono_pushHeight.monotone h).trans_eq
      (pushHeight_of_ge le_rfl))).trans (collapseHeight_one_of_le h).symm
  · exact congrArg (collapseHeight 1) (pushHeight_of_ge h)

/-- At the end the cylinder is sent to the surface. -/
theorem collapse_cylinderMap (t : I) (m : L.M) :
    E.collapse c (1, E.cylinderMap c (L.bare.slice t m)) = E.incl m := by
  have h := inward_mem (e := o) t.2
  rw [cylinderMap_slice, collapse_map, ← c.map_zero, halfLineMap_mk _ h.1]
  exact congrArg (fun t => c.map (halfLineMk t, m))
    (collapseHeight_one_of_le (h.2.trans (by norm_num)))

variable (g : C(↥Γ.supportᶜ, X))

/-- A map off the graph after the collapse. -/
def collapsedMap : C(↥Γ.supportᶜ, X) :=
  g.comp ⟨fun w => ⟨E.collapse c (1, w), E.collapse_notMem c 1 w.2⟩, by fun_prop⟩

/-- **The homotopy of maps off the graph** that the collapse gives. -/
def collapseHomotopy : g.Homotopy (E.collapsedMap c g) where
  toFun q := g ⟨E.collapse c (q.1, q.2), E.collapse_notMem c q.1 q.2.2⟩
  continuous_toFun := g.continuous.comp (by fun_prop)
  map_zero_left w := congrArg g (Subtype.ext (E.collapse_zero c w))
  map_one_left _ := rfl

end FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd

end

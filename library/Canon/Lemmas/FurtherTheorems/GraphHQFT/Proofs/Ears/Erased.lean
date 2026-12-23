/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Squeeze
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Squeezing a coupon erases it from the body

A squeeze of a coupon with one slot takes the body of the graph to that of the graph without this
coupon, and the exterior to the exterior.  The points of the graph without the coupon do not move.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Squeeze.image_body`, `image_exterior`: the body and the exterior.
* `FurtherTheorems.GraphHQFT.CutGraph.Squeeze.isLocalCycleAt_map`: the orientation.
-/

open Set RibbonGraphB AlgebraicTopology
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph.Squeeze

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} (S : Γ.Squeeze D)

/-- The boundary of the manifold does not move. -/
theorem map_boundary (t : I) {x : W.W} (hx : x ∈ (𝓡∂ (2 + 1)).boundary W.W) : S.map t x = x :=
  S.map_eq_self t x (.inr hx) fun ⟨_, hp, e⟩ => Γ.coupon_notMem_boundary D hp (e ▸ hx)

/-- Other coupons do not move. -/
theorem map_coupon (t : I) {c : Fin Γ.coupons} (hc : c ≠ D) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    S.map t (Γ.coupon c p) = Γ.coupon c p :=
  S.map_eq_self t _ (.inl (.inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩)))
    (disjoint_left.1 (Γ.coupon_disjoint c D hc) ⟨p, hp, rfl⟩)

theorem isInteriorPoint_map (t : I) {x : W.W} (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (S.map t x) := by
  by_contra hn
  have hb : S.map t x ∈ (𝓡∂ (2 + 1)).boundary W.W :=
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hn
  have e : S.map t x = x := (S.map t).injective (S.map_boundary t hb)
  exact hn (e.symm ▸ hx)

/-- **The orientation is preserved.** -/
theorem isLocalCycleAt_map (t : I) {x : W.W} (hx : (𝓡∂ (2 + 1)).IsInteriorPoint x)
    {c : singularChain W.W 3} (hc : Manifold.IsLocalCycleAt W.orientation.toOrientation c x) :
    Manifold.IsLocalCycleAt W.orientation.toOrientation
      (singularChainPush 3 (S.map t : C(W.W, W.W)) c) (S.map t x) :=
  hc.push_homeomorphPreserves (by simp) (S.map t)
    (Surface.homeomorphPreserves_of_isotopy S.continuous_map (Homeomorph.ext S.map_zero)
      (fun s _ => S.isInteriorPoint_map s) t) hx (S.isInteriorPoint_map t hx)

/-- The ends of the port and its middle line do not move. -/
theorem map_port (t : I) (hD : Γ.size D = 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h' : p.2.1 = 0 ∨ p.2.1 = 1 ∨ p.1 = 1 / 2) :
    S.map t (Γ.port (Γ.first D) p) = Γ.port (Γ.first D) p := by
  refine S.map_coupon_eq_self t _ (Γ.portPlace_mem_box (Γ.first D) hp) ?_
  set v := (portPlace (Γ.size D) 0 p.1, p.2) - boxMiddle
  obtain ⟨-, h₂, h₃⟩ := boxSize_le_iff.1 (le_refl (boxSize v))
  have h₁ : 6 * v.1 = 2 * p.1 - 1 := by
    show 6 * (portPlace (Γ.size D) 0 p.1 - 1 / 2) = _
    rw [hD, portPlace]
    norm_num
    ring
  refine portSize_le_iff.2 ⟨?_, h₃⟩
  change 6 * |v.1| ≤ boxSize v
  rw [← abs_of_pos (show (0 : ℝ) < 6 by norm_num), ← abs_mul, h₁]
  have hs : |2 * p.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  change 2 * |p.2.1 - 1 / 2| ≤ _ at h₂
  rcases h' with h' | h' | h'
  · exact hs.trans (le_trans (by norm_num [h']) h₂)
  · exact hs.trans (le_trans (by norm_num [h']) h₂)
  · rw [h']
    norm_num
    exact (norm_nonneg v).trans (norm_le_boxSize v)

variable {e : Bool} (h : Γ.IsErasable D e)

include h

/-- The arcs do not move. -/
theorem map_arc (t : I) (a : Γ.Arc) (i : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    S.map t (Γ.arc a i p) = Γ.arc a i p := by
  by_cases hD : Γ.arc a i p ∈ Γ.coupon D '' box
  · obtain ⟨j, hj⟩ := h.exists_port_eq hp hD
    rw [hj]
    exact S.map_port t h.size_eq ⟨hp.1, by cases j <;> simp [level], hp.2.2⟩
      (by cases j <;> simp [level])
  · exact S.map_eq_self t _ (.inl (.inr (mem_iUnion₂.2 ⟨a, i, p, hp, rfl⟩))) hD

/-- The points of the graph without the coupon do not move. -/
theorem map_support (t : I) {x : W.W} (hx : x ∈ h.erase.support) : S.map t x = x := by
  by_cases hD : x ∈ Γ.coupon D '' box
  · obtain ⟨p, ⟨h₁, h₂, h₃⟩, rfl⟩ := h.support_erase_inter ⟨hx, hD⟩
    exact S.map_port t h.size_eq ⟨h₁ ▸ by norm_num, h₂, h₃ ▸ by norm_num⟩ (.inr (.inr h₁))
  · exact S.map_eq_self t x (.inl (Γ.support_subset_body (h.support_erase_subset hx))) hD

/-- **The body becomes that of the graph without the coupon.** -/
theorem image_body : S.map 1 '' Γ.body = h.erase.body := by
  have hport := h.body_erase_inter
  rw [← S.image_box] at hport
  refine subset_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_cases hD : x ∈ Γ.coupon D '' box
    · exact (hport.ge (mem_image_of_mem _ hD)).1
    · rw [S.map_eq_self 1 x (.inl hx) hD]
      exact (h.body_erase_union.ge hx).resolve_right hD
  · have hx' := h.body_erase_union.le (.inl hx)
    by_cases hD : x ∈ Γ.coupon D '' box
    · exact image_mono (fun y hy => h.body_erase_union.le (.inr hy)) (hport.le ⟨hx, hD⟩)
    · exact ⟨x, hx', S.map_eq_self 1 x (.inl hx') hD⟩

/-- **The exterior becomes that of the graph without the coupon.** -/
theorem image_exterior : S.map 1 '' Γ.exterior = h.erase.exterior := by
  rw [exterior, exterior, (S.map 1).image_compl, (S.map 1).image_interior, S.image_body h]

end FurtherTheorems.GraphHQFT.CutGraph.Squeeze

end

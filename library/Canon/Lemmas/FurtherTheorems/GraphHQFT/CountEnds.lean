/-
The number of ends of the arcs of a ribbon graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright

/-!
# The number of ends of the arcs of a ribbon graph

An arc has two ends, and each of them is on the boundary or has one place on a coupon.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.injective_tip`: different ends are different points.
* `FurtherTheory.GraphHQFT.RibbonGraph.two_mul_arcs`: the number of ends.
-/

open Set RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem injective_tip : Function.Injective Γ.tip := by
  rintro ⟨r, e⟩ ⟨r', e'⟩ h
  have hb : ∀ e, ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box := fun e =>
    ⟨by norm_num, level_mem e, by norm_num⟩
  obtain rfl : r = r' := by
    by_contra hr
    exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hb e))
      (mem_image_of_mem _ (hb e')) h
  exact Prod.ext rfl (level_injective
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl r) (hb e) (hb e') h)))

/-- **The ends of the arcs** are on the boundary or have a place on a coupon. -/
theorem two_mul_arcs : 2 * Γ.arcs = (Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W).ncard +
    ∑ c, ∑ top, (Γ.legs c top).length := by
  let L := (c : Fin Γ.coupons) × (top : Bool) × Fin (Γ.legs c top).length
  let f : L → Fin Γ.arcs × Bool := fun l => (Γ.legs l.1 l.2.1).get l.2.2
  have hf : Function.Injective f := by
    rintro ⟨c, top, i⟩ ⟨c', top', j⟩ h
    obtain ⟨rfl, rfl, h⟩ := Γ.leg_unique h
    obtain rfl : i = j := Fin.ext h
    rfl
  have hs : Γ.support ∩ (𝓡∂ (2 + 1)).boundary W.W = Γ.tip '' (range f)ᶜ := by
    have h : ∀ a, a ∈ (range f)ᶜ ↔ ∀ c top, a ∉ Γ.legs c top := fun a => by
      refine ⟨fun h c top ha => h ?_, fun h => ?_⟩
      · obtain ⟨i, hi⟩ := List.get_of_mem ha
        exact ⟨⟨c, top, i⟩, hi⟩
      · rintro ⟨⟨c, top, i⟩, rfl⟩
        exact h c top (List.get_mem _ i)
    ext w
    constructor
    · rintro ⟨hw, hb⟩
      obtain ⟨a, rfl⟩ := exists_tip_eq hw hb
      exact ⟨a, (h a).2 (tip_mem_boundary_iff.1 hb), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨.inr (mem_iUnion.2 ⟨a.1, (1 / 2, level a.2, 0), ⟨rfl, level_mem a.2, rfl⟩, rfl⟩),
        tip_mem_boundary_iff.2 ((h a).1 ha)⟩
  have hc := ncard_add_ncard_compl (range f)
  rw [hs, ncard_image_of_injective _ Γ.injective_tip, add_comm]
  simpa [mul_comm, ncard_range_of_injective hf, L] using hc.symm

end FurtherTheory.GraphHQFT.RibbonGraph

end

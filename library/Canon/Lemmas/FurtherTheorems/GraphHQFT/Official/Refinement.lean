/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Refinements of ribbon graphs as refinements of upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.toUpright`: a refinement of `G`-graphs with upright coupons as
  a refinement of upright graphs, with the same arcs and coupons.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The places of a list with one entry. -/
theorem get_of_eq_singleton {α : Type*} {l : List α} {a : α} (hl : l = [a]) (i : Fin l.length) :
    l.get i = a :=
  List.mem_singleton.1 (hl ▸ List.get_mem l i)

namespace Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x} (F : Refinement P Q)
  (h : ∀ c, IsUprightAt P.graph c) (h' : ∀ c, IsUprightAt Q.graph c)

/-- Different coupons have different images. -/
theorem injective_coupon : Function.Injective F.coupon := by
  intro c c' hc
  by_contra hne
  have hb : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  refine (P.graph.coupon_disjoint c c' hne).ne_of_mem (mem_image_of_mem _ hb)
    (mem_image_of_mem _ hb) (F.toDiffeomorph.injective ?_)
  exact (F.coupon_eq c hb).symm.trans ((congrArg (fun d => Q.graph.coupon d _) hc).trans
    (F.coupon_eq c' hb))

/-- **A refinement of upright graphs.** -/
def toUpright : (UprightGraph.ofRibbonGraph h').Refinement (UprightGraph.ofRibbonGraph h)
    F.toDiffeomorph where
  continuous := F.toDiffeomorph.continuous
  injective := F.toDiffeomorph.injective
  mapsTo_boundary _ hw := (F.toDiffeomorph.isLocalDiffeomorph.preimage_boundary (by simp)).ge hw
  mapsTo_support := F.mapsTo_support
  arc := F.arc
  coupon := F.coupon
  injective_coupon := F.injective_coupon
  size_eq c := F.length_legs c false
  arc_leg top c i :=
    (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top)
      ((i.cast (F.length_legs c false)).cast ((h c).length_eq top)))).symm
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  size_inserted c hc := by
    obtain ⟨r₀, r₁, e, h₀, -⟩ := F.inserted c hc
    exact congrArg List.length h₀
  arc_inserted c hc i i' := by
    obtain ⟨r₀, r₁, e, h₀, h₁, hr, -⟩ := F.inserted c hc
    exact (congrArg (fun a => F.arc a.1) (get_of_eq_singleton h₁ _)).trans (hr.symm.trans
      (congrArg (fun a => F.arc a.1) (get_of_eq_singleton h₀ _)).symm)
  coupon_inserted c hc i s hs t ht z hz := by
    obtain ⟨r₀, r₁, e, h₀, -, -, hI⟩ := F.inserted c hc
    have hi := get_of_eq_singleton h₀ i
    obtain rfl : e = true := (congrArg Prod.snd hi).symm.trans ((h' c).2.2 false i)
    have hj (y) : joint 1 0 true false s (t / 3) y = (portPlace 1 0 s, t, y) := by
      norm_num [joint, level]
      ring
    obtain ⟨t', ht', H⟩ := hI s hs (t / 3) (by rwa [hj]) z hz
    exact ⟨t', ht', (congrArg _ (hj z).symm).trans (H.trans (congrArg
      (fun r => F.toDiffeomorph (P.graph.arc (F.arc r.1) (s, t', z))) hi.symm))⟩

end Refinement

end FurtherTheorems.GraphHQFT

end

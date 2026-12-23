/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.FurtherTheory.GraphHQFT.DividedGraph

/-!
# Coupons inserted in arcs

A small coupon is inserted in the middle of any arc of a ribbon graph.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.insertion`: the graph with a divided arc has a coupon
  inserted.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_insertion`: the coupon can avoid finitely many points.
* `FurtherTheory.GraphHQFT.GGraph.exists_insertion`: every arc of a `G`-graph can be stabilised.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2}

namespace RibbonGraph

section Divide

variable (Γ : RibbonGraph W) (r : Fin Γ.arcs) {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (u : Bool)

/-- The new graph has a coupon inserted in the arc `r`, with its bottom base on the lower part of
the arc, or on the upper one if `u` is `true`. -/
def insertion : Γ.Insertion (Γ.divide r hw u) where
  arc a := ((dividedArcs hw u).symm a).getD r
  coupon := dividedCoupons hw u
  below := (dividedArcs hw u (if u then none else some r), !u)
  above := dividedArcs hw u (if u then some r else none)
  arc_eq_of_ne a ha p _ := by
    obtain ⟨o, rfl⟩ := (dividedArcs hw u).surjective a
    rw [arc_divide_of_ne hw u fun hr => ha (by cases u <;> simp [hr]), Equiv.symm_apply_apply]
  arc_eq a := by
    have h := exists_arc_divide (r := r) hw u ((dividedArcs hw u).symm a)
    rwa [Equiv.apply_symm_apply] at h
  coupon_eq c p _ := congrFun (coupon_divide hw u (some c)) p
  legs_eq c top := (map_legs_divide hw u c top).symm
  legs_false := by
    rw [legs_divide]
    cases u <;> rfl
  legs_true := by
    rw [legs_divide]
    cases u <;> rfl
  arc_above := by cases u <;> simp
  inserted t ht z hz := by
    cases u <;> simpa using exists_coupon_divide hw _ ht hz
  arc_subset := arc_subset_divide hw u

variable {Γ r}

theorem mem_support_of_divide {y : W.W} (hy : y ∈ (Γ.divide r hw u).support) :
    y ∈ Γ.support ∨
      ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, Γ.arc r (plate w u q) = y := by
  rcases hy with h | h <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, hq, rfl⟩ := h
    obtain ⟨_ | c, rfl⟩ := (dividedCoupons hw u).surjective c <;> rw [coupon_divide]
    exacts [.inr ⟨q, hq, rfl⟩, .inl (.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩))]
  · obtain ⟨a, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := h
    obtain ⟨t', ht', h⟩ := (Γ.insertion r hw u).exists_arc_mid a ht (z := 0) (by norm_num)
    exact .inl (.inr (mem_iUnion.2 ⟨_, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, h.symm⟩))

end Divide

/-- **A coupon can be inserted in any arc**, with either side on its bottom base, so that it avoids
finitely many points off the graph. -/
theorem exists_insertion (Γ : RibbonGraph W) (r : Fin Γ.arcs) (e : Bool) {A : Set W.W}
    (hA : A.Finite) (h : Disjoint A Γ.support) : ∃ (Γ' : RibbonGraph W) (J : Γ.Insertion Γ'),
      J.arc J.below.1 = r ∧ J.below.2 = e ∧ Disjoint A Γ'.support := by
  have hI : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hb : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ box := fun q hq =>
    ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩
  have key : ∀ a ∈ A, ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}, Γ.arc r (plate w (!e) q) ≠ a := by
    intro a ha
    by_cases hp : ∃ p ∈ box, p.2.2 = 0 ∧ Γ.arc r p = a
    · obtain ⟨⟨s, t, z⟩, hp, rfl : z = 0, rfl⟩ := hp
      have hs : 0 < 2 * |s - 1 / 2| := by
        refine mul_pos two_pos (abs_pos.2 (sub_ne_zero.2 ?_))
        rintro rfl
        exact h.notMem_of_mem_left ha
          (.inr (mem_iUnion.2 ⟨r, (1 / 2, t, 0), ⟨rfl, hp.2.1, rfl⟩, rfl⟩))
      filter_upwards [Ioo_mem_nhdsGT hs, hI] with w hw hw' q hq h'
      have h'' := (plate_mem hw'.1 (!e) (hb hq)).1
      rw [(Γ.isThick_arc r).injOn_box (mapsTo_plate hw' _ (hb hq)) hp h'] at h''
      linarith [hw.2]
    · filter_upwards [hI] with w hw q hq h'
      exact hp ⟨_, mapsTo_plate hw _ (hb hq), (plate_mem hw.1 _ (hb hq)).2.2.trans hq.2.2, h'⟩
  obtain ⟨w, hw, hA⟩ := (hI.and ((Filter.eventually_all_finite hA).2 key)).exists
  refine ⟨_, Γ.insertion r hw !e, ?_, Bool.not_not e, disjoint_left.2 fun a ha hs => ?_⟩
  · cases e <;> exact congrArg (Option.getD · r) ((dividedArcs hw _).symm_apply_apply _)
  · rcases mem_support_of_divide hw (!e) hs with hs | ⟨q, hq, h'⟩
    exacts [h.notMem_of_mem_left ha hs, hA a ha q hq h']

end RibbonGraph

namespace GGraph

variable {X : Type*} [TopologicalSpace X] {x : X} (P : GGraph X x)

/-- There are finitely many base points off the boundary. -/
theorem finite_points : P.points.Finite := by
  have : LocallyConnectedSpace P.space.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  refine Set.Finite.of_finite_image (f := ConnectedComponents.mk) (Set.toFinite _)
    fun p hp q hq h => ?_
  obtain ⟨-, hb, w, hw, hs⟩ := P.point_mem p hp
  have hc := connectedComponent_eq hw
  have hq' := ConnectedComponents.coe_eq_coe.1 h
  obtain ⟨y, -, hy⟩ := P.existsUnique_point w hs (hc ▸ hb)
  rw [← hc] at hy
  exact (hy p ⟨hp, mem_connectedComponent⟩).trans (hy q ⟨hq, hq' ▸ mem_connectedComponent⟩).symm

/-- **Every arc of a `G`-graph can be stabilised**, with either side of the coupon on its bottom
base. -/
theorem exists_insertion (r : Fin P.graph.arcs) (e : Bool) :
    ∃ (Γ' : RibbonGraph P.space) (J : P.graph.Insertion Γ') (_ : Disjoint P.points Γ'.support),
      J.arc J.below.1 = r ∧ J.below.2 = e := by
  obtain ⟨Γ', J, hr, he, h⟩ := P.graph.exists_insertion r e P.finite_points
    (disjoint_left.2 fun p hp => (P.point_mem p hp).1)
  exact ⟨Γ', J, h, hr, he⟩

end GGraph

end FurtherTheory.GraphHQFT

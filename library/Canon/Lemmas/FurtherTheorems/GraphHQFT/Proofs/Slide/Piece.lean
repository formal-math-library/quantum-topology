/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Motions of an embedded piece of a space

A compact space is embedded into another one and moves in itself.  Its points that are embedded at
the rest of the larger space stay where they are.  So the larger space moves as well, and the rest
of it does not move.

## Main definitions

* `FurtherTheorems.GraphHQFT.pieceMotion`: the motion of the larger space.

## Main results

* `FurtherTheorems.GraphHQFT.bijective_pieceMotion`: bijective motions give bijective motions.
-/

open Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y] {g : C(K, Y)} (hg : Injective g)
  (u : C(I × K, K))

open scoped Classical in
variable (g) in
/-- The place of a point in the motion. -/
def pieceMotionFun (p : I × Y) : Y :=
  if h : p.2 ∈ range g then g (u (p.1, h.choose)) else p.2

include hg in
theorem pieceMotionFun_apply (t : I) (k : K) : pieceMotionFun g u (t, g k) = g (u (t, k)) := by
  have h : g k ∈ range g := mem_range_self k
  rw [pieceMotionFun, dif_pos h, hg h.choose_spec]

theorem pieceMotionFun_of_notMem (t : I) {y : Y} (h : y ∉ range g) :
    pieceMotionFun g u (t, y) = y :=
  dif_neg h

variable [CompactSpace K] [T2Space Y]
  (hu : ∀ k, g k ∈ closure (range g)ᶜ → ∀ t, u (t, k) = k)

include hg hu in
theorem continuous_pieceMotionFun : Continuous (pieceMotionFun g u) := by
  have hc := g.continuous.isClosedEmbedding hg
  have h₁ : ContinuousOn (pieceMotionFun g u) (univ ×ˢ range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have key : ∀ (t : I) (y : range g), pieceMotionFun g u (t, y) =
        g (u (t, hc.isEmbedding.toHomeomorph.symm y)) := fun t y => by
      obtain ⟨k, rfl⟩ := hc.isEmbedding.toHomeomorph.surjective y
      rw [Homeomorph.symm_apply_apply]
      exact pieceMotionFun_apply hg u t k
    have : (univ ×ˢ range g).domRestrict (pieceMotionFun g u) = fun p =>
        g (u (p.1.1, hc.isEmbedding.toHomeomorph.symm ⟨p.1.2, p.2.2⟩)) :=
      funext fun p => key p.1.1 ⟨p.1.2, p.2.2⟩
    rw [this]
    fun_prop
  have h₂ : ContinuousOn (pieceMotionFun g u) (univ ×ˢ closure (range g)ᶜ) := by
    refine continuous_snd.continuousOn.congr fun p hp => ?_
    obtain ⟨t, y⟩ := p
    by_cases h : y ∈ range g
    · obtain ⟨k, rfl⟩ := h
      rw [pieceMotionFun_apply hg, hu k hp.2]
    · exact pieceMotionFun_of_notMem u t h
  have h₃ := h₁.union_of_isClosed h₂ (isClosed_univ.prod hc.isClosed_range)
    (isClosed_univ.prod isClosed_closure)
  have h₄ : range g ∪ closure (range g)ᶜ = univ :=
    eq_univ_of_univ_subset ((union_compl_self (range g)).ge.trans
      (union_subset_union_right _ subset_closure))
  rwa [← prod_union, h₄, univ_prod_univ, continuousOn_univ] at h₃

/-- **The motion of a space that moves an embedded piece** and nothing else. -/
def pieceMotion : C(I × Y, Y) :=
  ⟨pieceMotionFun g u, continuous_pieceMotionFun hg u hu⟩

theorem pieceMotion_apply (t : I) (k : K) : pieceMotion hg u hu (t, g k) = g (u (t, k)) :=
  pieceMotionFun_apply hg u t k

theorem pieceMotion_of_notMem (t : I) {y : Y} (h : y ∉ range g) : pieceMotion hg u hu (t, y) = y :=
  pieceMotionFun_of_notMem u t h

/-- What is at the rest of the space does not move. -/
theorem pieceMotion_eq_self (t : I) {y : Y} (h : y ∈ closure (range g)ᶜ) :
    pieceMotion hg u hu (t, y) = y := by
  by_cases h' : y ∈ range g
  · obtain ⟨k, rfl⟩ := h'
    rw [pieceMotion_apply, hu k h]
  · exact pieceMotion_of_notMem hg u hu t h'

/-- **Bijective motions give bijective motions.** -/
theorem bijective_pieceMotion {t : I} (h : Bijective fun k => u (t, k)) :
    Bijective fun y => pieceMotion hg u hu (t, y) := by
  constructor
  · intro y y' e
    dsimp only at e
    by_cases hy : y ∈ range g <;> by_cases hy' : y' ∈ range g
    · obtain ⟨k, rfl⟩ := hy
      obtain ⟨k', rfl⟩ := hy'
      rw [pieceMotion_apply, pieceMotion_apply] at e
      exact congrArg g (h.1 (hg e))
    · obtain ⟨k, rfl⟩ := hy
      rw [pieceMotion_apply, pieceMotion_of_notMem _ _ _ _ hy'] at e
      exact absurd ⟨_, e⟩ hy'
    · obtain ⟨k, rfl⟩ := hy'
      rw [pieceMotion_apply, pieceMotion_of_notMem _ _ _ _ hy] at e
      exact absurd ⟨_, e.symm⟩ hy
    · rwa [pieceMotion_of_notMem _ _ _ _ hy, pieceMotion_of_notMem _ _ _ _ hy'] at e
  · intro y
    by_cases hy : y ∈ range g
    · obtain ⟨k, rfl⟩ := hy
      obtain ⟨k, rfl⟩ := h.2 k
      exact ⟨g k, pieceMotion_apply hg u hu t k⟩
    · exact ⟨y, pieceMotion_of_notMem hg u hu t hy⟩

end FurtherTheorems.GraphHQFT

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Exact

/-!
# Isomorphisms of `G`-graphs and boxes

An isomorphism of `G`-graphs keeps the strata and the direction of the framing.  It is isotopic to a
homeomorphism that carries the boxes of the one graph to those of the other.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.Fitting`: such an isotopy.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_fitting`: its existence.
-/

open Set Topology RibbonGraphB

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph GGraph)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x} (f : P.Iso Q)

/-- The image of the graph under an isomorphism. -/
abbrev isoGraph : RibbonGraph Q.space :=
  imageGraph P.graph f.toDiffeomorph f.isPreserving f.image_boundaryPoints

/-- The image of a graph under an isomorphism has the strata of the other graph. -/
def sameStrata : SameStrata (isoGraph f) Q.graph where
  arc := f.arc
  coupon := f.coupon
  legs_eq := f.legs_eq
  image_coupon c := by
    rw [image_image, image_image]
    exact (image_image f.toDiffeomorph (P.graph.rise (.inr c) · 0) _).symm.trans
      (f.image_face (.inr c))
  coupon_eq c x hx y hy h := f.framing_eq (.inr c) x hx y hy h
  image_arc r := by
    have h : midline = (fun x : ℝ × ℝ => (x.1, x.2, (0 : ℝ))) '' ({1 / 2} ×ˢ Icc 0 1) := by
      rw [singleton_prod, image_image]
      rfl
    rw [h, image_image, image_image]
    exact (image_image f.toDiffeomorph (P.graph.rise (.inl r) · 0) _).symm.trans
      (f.image_face (.inl r))
  arc_eq r t ht t' ht' h :=
    f.framing_eq (.inl r) (1 / 2, t) ⟨rfl, ht⟩ (1 / 2, t') ⟨rfl, ht'⟩ h

/-- The interiors of the coupons are the same. -/
theorem SameStrata.mem_openSquare {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}
    (h : SameStrata Γ Γ') {c : Fin Γ.coupons} {x y : ℝ × ℝ} (hx : x ∈ unitSquare)
    (hy : y ∈ openSquare) (hxy : Γ.coupon c (sheet x) = Γ'.coupon (h.coupon c) (sheet y)) :
    x ∈ openSquare := by
  obtain ⟨φ, α, hα, hα₂, hα₁, hφ, -, hφA⟩ := exists_couponGerm (Γ.isThick_coupon c)
    (Γ'.isThick_coupon (h.coupon c)) (h.image_coupon c) (h.coupon_eq c)
  have h₁ := hφA.self_of_nhdsSet _ (mem_image_of_mem _ hx)
  have h₂ : α x = y := by
    rw [hφ x hx, hxy] at h₁
    exact congrArg shadow (Γ'.injOn_thick (.inr _) (sheet_mem_box (hα.mapsTo hx))
      (sheet_mem_box ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) h₁)
  have key : ∀ a ∈ Icc (0 : ℝ) 1, (∀ e, a ≠ level e) → a ∈ Ioo (0 : ℝ) 1 := fun a ha h =>
    ⟨ha.1.lt_of_ne' (h false), ha.2.lt_of_ne (h true)⟩
  have hne : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ e, a ≠ level e := fun a ha e => by
    cases e
    exacts [ha.1.ne', ha.2.ne]
  refine ⟨key _ hx.1 fun e he => hne _ hy.1 e ?_, key _ hx.2 fun e he => hne _ hy.2 e ?_⟩
  · rw [← h₂, ← hα₁ e x.2 hx.2, ← he]
  · rw [← h₂, ← hα₂ e x.1 hx.1, ← he]

/-- The points of the graphs are the same. -/
theorem SameStrata.support_eq {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}
    (h : SameStrata Γ Γ') : Γ.support = Γ'.support := by
  rw [support_eq_iUnion, support_eq_iUnion, ← h.coupon.surjective.iUnion_comp,
    ← h.arc.surjective.iUnion_comp]
  simp only [h.image_coupon, h.image_arc]

/-- A **fitting** of the isomorphism `f` is an isotopy from `f` to a homeomorphism that carries the
boxes of the graph `P` to those of `Q`.  The graph goes to the graph all the time, and points close
above the point of a stratum that goes to the middle stay above the stratum. -/
structure Fitting where
  /-- The isotopy. -/
  move : unitInterval → P.space.W → Q.space.W
  continuous_move : Continuous fun p : unitInterval × P.space.W => move p.1 p.2
  isHomeomorph_move : ∀ u, IsHomeomorph (move u)
  move_zero : ∀ w, move 0 w = f.toDiffeomorph w
  move_one : ∀ e, ∀ p ∈ box, move 1 (P.graph.thick e p) = Q.graph.thick (e.map f.arc f.coupon) p
  image_support : ∀ u, move u '' P.graph.support = Q.graph.support
  move_rise : ∀ e, ∀ a ∈ P.graph.face e,
    f.toDiffeomorph (P.graph.rise e a 0) =
      Q.graph.rise (e.map f.arc f.coupon) (1 / 2, 1 / 2) 0 →
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ u, move u (P.graph.rise e a z) ∈
      Q.graph.above (e.map f.arc f.coupon)

/-- **Isomorphisms can be fitted to the boxes.**  Points away from the boxes need not move, nor do
the squares across the ends of arcs on the boundary if they are carried to such squares. -/
theorem exists_fitting {B : Set Q.space.W} (hB : IsClosed B)
    (hBP : ∀ e, Disjoint (f.toDiffeomorph ⁻¹' B) (P.graph.thick e '' box))
    (hBQ : ∀ e, Disjoint B (Q.graph.thick e '' box)) :
    ∃ F : Fitting f, (∀ u w, f.toDiffeomorph w ∈ B → F.move u w = f.toDiffeomorph w) ∧
      ∀ r, ∀ e ∈ freeEnds P.graph r, (∀ p ∈ box, p.2.1 = level e →
        Q.graph.arc (f.arc r) p = f.toDiffeomorph (P.graph.arc r p)) →
          ∀ p ∈ box, p.2.1 = level e → ∀ u,
            F.move u (P.graph.arc r p) = f.toDiffeomorph (P.graph.arc r p) := by
  have hth : ∀ e, (isoGraph f).thick e = f.toDiffeomorph ∘ P.graph.thick e := fun e => by
    cases e <;> rfl
  have hsupp : (isoGraph f).support = f.toDiffeomorph '' P.graph.support := by
    simp only [RibbonGraph.support, image_union, image_iUnion, ← image_comp]
    rfl
  obtain ⟨J, hJ, hJh, hJ₀, hJB, hJp, hJa, hJs, hJm, hJo, hJt, hJe⟩ := exists_exact (sameStrata f) hB
    (fun e => by
      refine disjoint_left.2 ?_
      rintro _ hw ⟨p, hp, rfl⟩
      rw [hth] at hw
      exact (hBP e).ne_of_mem hw (mem_image_of_mem _ hp) rfl) hBQ
  refine ⟨⟨fun u w => J u (f.toDiffeomorph w), ?_, fun u => ?_, fun w => hJ₀ _, fun e p hp => ?_,
    fun u => ?_, fun e a ha h => ?_⟩, fun u w hw => hJB u _ hw, hJe⟩
  · exact hJ.comp (continuous_fst.prodMk (f.toDiffeomorph.continuous.comp continuous_snd))
  · exact (hJh u).comp f.toDiffeomorph.toHomeomorph.isHomeomorph
  · rcases e with r | c
    exacts [hJa r p hp, hJp c p hp]
  · rw [← image_image (J u), ← hsupp, ← (sameStrata f).support_eq, support_eq_iUnion, image_union,
      image_iUnion, image_iUnion]
    simp only [hJs, hJm]
  · obtain ⟨h₁, -⟩ := f.framing_eq e a ha (1 / 2, 1 / 2)
      (by cases e <;> norm_num [RibbonGraph.face]) h
    rcases e with r | c
    · obtain ⟨s, t⟩ := a
      obtain ⟨rfl, ht⟩ : s = 1 / 2 ∧ t ∈ Icc (0 : ℝ) 1 := ha
      refine hJt r t ⟨ht.1.lt_of_ne' fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩
      · exact absurd ((h₁ false).1 h) (by norm_num [level])
      · exact absurd ((h₁ true).1 h) (by norm_num [level])
    · exact hJo c a ((sameStrata f).mem_openSquare ha (y := (1 / 2, 1 / 2))
        (by norm_num [openSquare]) h)

end FurtherTheorems.GraphHQFT.Thickening

end

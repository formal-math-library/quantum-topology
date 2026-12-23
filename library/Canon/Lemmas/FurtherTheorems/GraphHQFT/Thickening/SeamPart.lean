/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Boxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Narrowing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SeamGraph

/-!
# Parts of coloured graphs in boxes that are cut straight

A coloured graph and a part of it get other boxes.  Then the isomorphic graph is a part of the
isomorphic larger one, by the same map.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part.matches_graph`: the boxes match.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons} {ι : Type}
  {tip : ι → Fin Γ.arcs × Bool} {joint : ι → Fin Δ.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → W.W}

namespace IsSeam

variable (h : IsSeam j arc coupon tip joint tail)

include h in
/-- A line that goes along the framing of an old arc goes along that of the new one. -/
theorem exists_sameRay {c : ℝ → W.W} {r : Fin Γ.arcs} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : c 0 = j (Γ.arc r (1 / 2, t, 0)))
    (h₁ : SameRay ℝ (speed c) (speed fun z => j (Γ.arc r (1 / 2, t, z)))) :
    ∃ t' ∈ Icc (0 : ℝ) 1, c 0 = j (h.graph.arc r (1 / 2, t', 0)) ∧
      SameRay ℝ (speed c) (speed fun z => j (h.graph.arc r (1 / 2, t', z))) := by
  obtain ⟨_, ⟨t', ht', rfl⟩, h₂⟩ :=
    (h.sameStrata.image_arc r).subset (mem_image_of_mem _ (mem_image_of_mem mid ht))
  refine ⟨t', ht', h₀.trans (congrArg j h₂.symm), ?_⟩
  have hd := Γ.mdifferentiableAt_rise (.inl r) (a := (1 / 2, t)) ⟨rfl, ht⟩
  have hn := Γ.velocity_rise_ne_zero (.inl r) (a := (1 / 2, t)) ⟨rfl, ht⟩
  have h₃ := (sameRay_speed_comp_iff h.isPiece hd
    (h.graph.mdifferentiableAt_rise (.inl r) (a := (1 / 2, t')) ⟨rfl, ht'⟩) h₂.symm).2
      (h.sameStrata.arc_eq r t ht t' ht' h₂.symm).2
  refine h₁.trans h₃ fun h₄ => (hn ?_).elim
  exact (bijective_mfderiv_of_isPreserving h.isPiece.isPreserving _).1
    ((speed_comp_of_isPiece h.isPiece hd).symm.trans (h₄.trans (map_zero _).symm))

/-- The ends on the boundary of the piece are in the interior of the larger manifold. -/
theorem apply_tip_mem_interior (i : ι) :
    j (h.graph.tip (tip i)) ∈ (𝓡∂ (2 + 1)).interior W.W := by
  have h₀ : ∀ e w, inward e (inward e w) = w := fun e w => by cases e <;> simp [inward]
  have h₁ := (h.eventually_arc_tip i (h₀ _ _)).self_of_nhdsSet (1 / 2, 0)
    ⟨by norm_num, by norm_num⟩
  have h₂ := h.tail_strip i (inward (tip i).2 (-(1 / 6))) (1 / 2) (by rw [h₀]; norm_num)
    (by rw [h₀]; cases (joint i).2 <;> norm_num [inward]) 0 (by norm_num)
  exact h₁.trans h₂ ▸ (Δ.isThick_coupon _).mem_interior ⟨by norm_num, by norm_num, by norm_num⟩

end IsSeam

end FurtherTheorems.GraphHQFT.Thickening

namespace FurtherTheory.GraphHQFT.ColouredXGraph.Part

open FurtherTheorems.GraphHQFT.Thickening

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A part in other boxes** is a part of the larger graph in other boxes. -/
theorem matches_graph {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    (F : P.Part Q h j) (N : Narrowing Q.graph) {ι : Type} {tip : ι → Fin P.graph.arcs × Bool}
    {joint : ι → Fin Q.graph.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → Q.space.W}
    (H : IsSeam (Δ := N.rebox.graph) j F.arc F.coupon tip joint tail) {c c'}
    {f : P.Iso ⟨P.toXGraph.withBoxes H.sameStrata.support_eq, c⟩}
    {g : Q.Iso ⟨Q.toXGraph.withBoxes N.rebox.sameStrata.support_eq, c'⟩}
    (hf : ∀ w, f.toDiffeomorph w = w) (hfa : ∀ r, f.arc r = r) (hfc : ∀ r, f.coupon r = r)
    (hg : ∀ w, g.toDiffeomorph w = w) (hga : ∀ r, g.arc r = r) (hgc : ∀ r, g.coupon r = r) :
    F.Matches f g j where
  keepsMiddle e z hz := by
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    rw [hf]
    cases e with
    | inl r =>
      change _ = H.graph.rise (.inl (f.arc r)) (1 / 2, 1 / 2) z
      rw [hfa]
      refine H.isPiece.isClosedEmbedding.injective (Eq.trans ?_ (H.arc_half _ hz').symm)
      refine (F.isPart.arc_eq_mid r hz').symm.trans (congrArg (Q.graph.arc (F.arc r)) ?_)
      simp only [Narrowing.change, N.width_half]
      norm_num
    | inr c =>
      change _ = H.graph.rise (.inr (f.coupon c)) (1 / 2, 1 / 2) z
      rw [hfc]
      exact (H.couponBox_eq (p := (1 / 2, 1 / 2, z)) ⟨by norm_num, by norm_num, hz'⟩).symm
  apply_eq w := by rw [hf, hg]
  coupon_eq c p hp := by
    rw [hgc, hfc]
    exact (H.apply_couponBox hp).symm
  arc_eq r p hp := by
    rw [hga, hfa]
    obtain ⟨t, ht, h₁, h₂⟩ := H.exists_arc_eq r hp
    refine ⟨t, ht, h₁, h₂.imp_right ?_⟩
    rintro ⟨e, ⟨i, hi⟩, he⟩
    exact ⟨e, H.graph.tip_mem_boundary_iff.2 ((H.free_iff _).2 (.inr ⟨i, hi⟩)),
      hi ▸ H.apply_tip_mem_interior i, he⟩

end FurtherTheory.GraphHQFT.ColouredXGraph.Part

end

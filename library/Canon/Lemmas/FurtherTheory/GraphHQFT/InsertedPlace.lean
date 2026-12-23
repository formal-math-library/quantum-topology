/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon

/-!
# The place of a coupon between glued cobordisms

Two coloured `G`-cobordisms are glued along a coloured surface, and a coupon runs along the arcs
that meet in a marked point.  Then its middle is the marked point.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.coupon_mid_of_gluing`: the middle of the coupon.
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type*} [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
  {R : ColouredCobordism M N} {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}

/-- **A coupon at a marked point** of the surface between two glued cobordisms has its middle in
this point. -/
theorem coupon_mid_of_gluing {f : P.bare.xBase₁.XHomeomorph R.bare.xBase₀}
    (g : XCobordism.Gluing P.bare R.bare Q.bare f) (F : P.toColouredXGraph.Part Q h g.j₀)
    {a : M.marks} {c : Fin Q.graph.coupons}
    (hc : Q.graph.legs c false = [(F.arc (P.target.tip a).1, (P.target.tip a).2)])
    (hbot : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon c (1 / 2, t, 0) = g.j₀ (P.graph.arc (P.target.tip a).1 (1 / 2, t', 0)))
    (htop : Q.graph.coupon c (1 / 2, 1 / 2, 0) ∈ range g.j₁) :
    Q.graph.coupon c (1 / 2, 1 / 2, 0) = g.j₀ (P.target.toFun a) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨u, hu, h₀⟩ := hbot (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ : g.j₀ (P.graph.arc (P.target.tip a).1 (1 / 2, u, 0)) ∈
      range (g.j₀ ∘ P.bare.incl₁) := g.range_inter ▸ ⟨⟨_, rfl⟩, h₀ ▸ htop⟩
  have hmP := g.isClosedEmbedding₀.injective hm
  obtain ⟨e, -, rfl : u = level e⟩ := RibbonGraph.level_of_mem_boundary (hb u hu)
    (hmP ▸ P.space.range_union.subset (.inr ⟨m, rfl⟩))
  obtain rfl | he : e = (P.target.tip a).2 ∨ e = !(P.target.tip a).2 := by
    cases e <;> cases (P.target.tip a).2 <;> simp
  · exact h₀.trans (congrArg g.j₀ (P.target.apply_mark a).symm)
  exfalso
  let l : I → Q.space.W := fun t => g.j₀ (P.graph.arc (P.target.tip a).1 (1 / 2, t, 0))
  have hl : IsClosedEmbedding l := by
    refine Continuous.isClosedEmbedding (g.isClosedEmbedding₀.continuous.comp
      ((P.graph.continuousOn_thick (.inl (P.target.tip a).1)).comp_continuous (by fun_prop)
        fun t => hb t t.2)) fun t t' h => Subtype.ext ?_
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (P.graph.injOn_thick (.inl (P.target.tip a).1) (hb t t.2) (hb t' t'.2)
        (g.isClosedEmbedding₀.injective h))
  let K : Set Q.space.W := (fun t => Q.graph.coupon c (1 / 2, t, 0)) '' Icc 0 (1 / 2)
  have hI : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hK : _root_.IsPreconnected K := isPreconnected_Icc.image _
    ((Q.graph.continuousOn_thick (.inr c)).comp (by fun_prop) fun t ht => hb t (hI ht))
  have hKl : K ⊆ range l := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨v, hv, h⟩ := hbot t ht
    exact ⟨⟨v, hv⟩, h.symm⟩
  have hp : _root_.IsPreconnected (l ⁻¹' K) := hl.isInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hKl])
  obtain ⟨t₀, ht₀, hd, h₂⟩ := F.isPart.arc_eq_end (P.target.tip a).1 (P.target.tip a).2 hz
  have h₃ : (⟨t₀, ht₀⟩ : I) ∈ l ⁻¹' K := ⟨level false, by norm_num [level],
    (Q.graph.end_eq_coupon hc hz).symm.trans h₂⟩
  have h₄ : (⟨level e, hu⟩ : I) ∈ l ⁻¹' K := ⟨1 / 2, by norm_num, h₀⟩
  obtain ⟨t, ht, h₅⟩ : (⟨1 / 2, by norm_num⟩ : I) ∈ l ⁻¹' K := by
    refine hp.ordConnected.uIcc_subset h₃ h₄ ?_
    obtain ⟨h₅, h₆⟩ := abs_lt.1 hd
    rcases h : (P.target.tip a).2 with _ | _ <;> rw [h] at he h₅ h₆ <;> subst he <;>
      simp only [level, Bool.false_eq_true, if_true, if_false] at h₅ h₆
    · exact Icc_subset_uIcc ⟨Subtype.coe_le_coe.1 (by linarith),
        Subtype.coe_le_coe.1 (by norm_num [level])⟩
    · exact Icc_subset_uIcc' ⟨Subtype.coe_le_coe.1 (by norm_num [level]),
        Subtype.coe_le_coe.1 (by linarith)⟩
  obtain ⟨e', -, -, h₆⟩ := Q.graph.arc_coupon _ _ (1 / 2, 1 / 2, 0) (hb _ (by norm_num)) _
    (hb t (hI ht)) ((F.isPart.arc_eq_mid _ hz).trans h₅.symm)
  cases e' <;> norm_num [level] at h₆

/-- The coupon inserted at a marked point has its middle in this point. -/
theorem Composite.coupon_mid {Q : ColouredCobordism L N} (F : P.Composite R Q) (a : M.marks) :
    Q.graph.coupon (F.junction a).coupon (1 / 2, 1 / 2, 0) = F.j₀ (P.target.toFun a) :=
  (F.junction a).coupon_mid

end FurtherTheory.GraphHQFT.ColouredCobordism

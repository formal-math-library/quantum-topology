/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SurfaceGraph

/-!
# The surface between two cobordisms near an inserted coupon

Two coloured cobordisms are composed along a surface.  The middle line of the coupon inserted at a
marked point of this surface crosses it there, and only there.  Near this line the surface is a
graph in the coordinates of the coupon.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_graph`: the surface near the middle
  line.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite

open FieldTheoryResults.SurgeryHQFT (box)
open FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

/-- The surface lies in the boundary of the first cobordism. -/
theorem range_inter_subset₀ (K : P.Composite R Q) :
    range K.j₀ ∩ range K.j₁ ⊆ K.j₀ '' (𝓡∂ (2 + 1)).boundary P.space.W := by
  rw [K.range_inter]
  rintro _ ⟨m, rfl⟩
  exact ⟨_, P.space.range_union.subset (.inr ⟨m, rfl⟩), rfl⟩

/-- The surface lies in the boundary of the second cobordism. -/
theorem range_inter_subset₁ (K : P.Composite R Q) :
    range K.j₀ ∩ range K.j₁ ⊆ K.j₁ '' (𝓡∂ (2 + 1)).boundary R.space.W := by
  rw [K.range_inter]
  rintro _ ⟨m, rfl⟩
  exact ⟨_, R.space.range_union.subset (.inl ⟨_, rfl⟩), (K.glue m).symm⟩

/-- **The surface in the coordinates of an inserted coupon.**  The middle line of the coupon crosses
the surface in the marked point.  There the surface is the graph of a function, which is tangent to
the framing. -/
theorem exists_graph (K : P.Composite R Q) (a : M.marks) :
    let c := Q.graph.coupon (K.junction a).coupon
    c (1 / 2, 1 / 2, 0) = K.j₀ (P.target.toFun a) ∧ c (1 / 2, 0, 0) ∈ range K.j₀ ∧
      c (1 / 2, 1, 0) ∈ range K.j₁ ∧
      ∃ (m : ℝ × ℝ → ℝ) (O : Set (ℝ × ℝ)), IsOpen O ∧ (1 / 2, 0) ∈ O ∧ ContDiffOn ℝ ∞ m O ∧
        m (1 / 2, 0) = 1 / 2 ∧ fderiv ℝ m (1 / 2, 0) (0, 1) = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          ∀ᶠ y in 𝓝 (1 / 2, t, 0), c y ∈ range K.j₀ ∩ range K.j₁ → y.2.1 = m (y.1, y.2.2) := by
  intro c
  let A := P.graph.arc (P.target.tip a).1
  let B := R.graph.arc (R.source.tip a).1
  have hc : IsThick Q.space ∅ c := Q.graph.isThick_coupon _
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, hz⟩
  have hmark : P.target.toFun a = A (1 / 2, level (P.target.tip a).2, 0) := P.target.apply_mark a
  have hl₀ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
      c (1 / 2, t, 0) = K.j₀ (A (1 / 2, t', 0)) := fun t ht => by
    obtain ⟨t', ht', h, -⟩ := (K.junction a).bottom_eq t ht
    exact ⟨t', ht', h⟩
  have hl₁ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      c (1 / 2, t, 0) = K.j₁ (B (1 / 2, t', 0)) := fun t ht => by
    obtain ⟨t', ht', h, -⟩ := (K.junction a).top_eq t ht
    exact ⟨t', ht', h⟩
  have hI₀ : uIcc (1 / 2) (level false) = Icc (0 : ℝ) (1 / 2) := by
    rw [uIcc_comm, uIcc_of_le (by norm_num [level])]
    rfl
  have hI₁ : uIcc (1 / 2) (level true) = Icc (1 / 2 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num [level])]
    rfl
  have hmem : c (1 / 2, 1 / 2, 0) ∈ range K.j₀ ∩ range K.j₁ := by
    obtain ⟨t₀, -, h₀⟩ := hl₀ (1 / 2) (by norm_num)
    obtain ⟨t₁, -, h₁⟩ := hl₁ (1 / 2) (by norm_num)
    exact ⟨⟨_, h₀.symm⟩, ⟨_, h₁.symm⟩⟩
  have key₀ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), c (1 / 2, t, 0) ∈ range K.j₀ ∩ range K.j₁ →
      c (1 / 2, t, 0) = K.j₀ (A (1 / 2, level (P.target.tip a).2, 0)) := fun t ht h =>
    K.part₀.isPart.coupon_eq_of_mem_boundary K.isClosedEmbedding₀ (K.junction a).legs_bottom hz
      (by rwa [hI₀]) (by rwa [hI₀]) (K.range_inter_subset₀ h)
  have key₁ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, c (1 / 2, t, 0) ∈ range K.j₀ ∩ range K.j₁ →
      c (1 / 2, t, 0) = K.j₁ (B (1 / 2, level (R.source.tip a).2, 0)) := fun t ht h =>
    K.part₁.isPart.coupon_eq_of_mem_boundary K.isClosedEmbedding₁ (K.junction a).legs_top hz
      (by rwa [hI₁]) (by rwa [hI₁]) (K.range_inter_subset₁ h)
  have hmid := key₀ (1 / 2) (by norm_num) hmem
  -- the middle line crosses the surface once
  have hi : InjOn c box := Q.graph.injOn_thick (.inr (K.junction a).coupon)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, c (1 / 2, t, 0) ∈ range K.j₀ ∩ range K.j₁ → t = 1 / 2 := by
    intro t ht h
    refine congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hi (hb t ht) (hb (1 / 2) (by norm_num)) ?_)
    rcases le_total t (1 / 2) with h' | h'
    · exact (key₀ t ⟨ht.1, h'⟩ h).trans hmid.symm
    · exact (key₁ t ⟨h', ht.2⟩ h).trans (key₁ (1 / 2) (by norm_num) hmem).symm
  obtain ⟨t', ht', h₀, hv⟩ := (K.junction a).bottom_eq (1 / 2) (by norm_num)
  have htip : t' = level (P.target.tip a).2 := by
    have := K.isClosedEmbedding₀.injective (h₀.symm.trans hmid)
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (P.graph.injOn_thick (.inl (P.target.tip a).1)
      (hb _ ht') (hb _ (RibbonGraph.level_mem _)) this)
  subst htip
  obtain ⟨y, hy, hyh⟩ := K.range_inter_subset₀ hmem
  obtain rfl := K.isClosedEmbedding₀.injective (hyh.trans hmid)
  obtain ⟨m, O, hO, h0O, hm, hm0, hmd, hmS⟩ := exists_surface_graph hc (P.graph.isThick_arc _)
    (RibbonGraph.tip_mem_boundary_iff.1 hy) K.isClosedEmbedding₀ K.contMDiff₀ K.isPreserving₀ hmid
    hl₀ hv
  refine ⟨hmid.trans (congrArg K.j₀ hmark).symm, ?_, ?_, m, O, hO, h0O, hm, hm0, hmd,
    fun t ht => ?_⟩
  · obtain ⟨t', -, h⟩ := hl₀ 0 (by norm_num)
    exact ⟨_, h.symm⟩
  · obtain ⟨t', -, h⟩ := hl₁ 1 (by norm_num)
    exact ⟨_, h.symm⟩
  obtain rfl | h := eq_or_ne t (1 / 2)
  · exact hmS.mono fun y h hy => h (K.range_inter_subset₀ hy)
  obtain ⟨V, hV, hbV, hs, -⟩ := hc
  have hcont : ContinuousAt c (1 / 2, t, 0) := (hs.continuousOn.mono fun p hp =>
    ⟨hp, by simp [within]⟩).continuousAt (hV.mem_nhds (hbV (hb t ht)))
  exact (hcont.eventually ((K.isClosedEmbedding₀.isClosed_range.inter
    K.isClosedEmbedding₁.isClosed_range).isOpen_compl.mem_nhds fun h' => h (hne t ht h'))).mono
      fun y hy hy' => (hy hy').elim

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite

end

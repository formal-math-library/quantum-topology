/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.PartSheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Weight

/-!
# Cut graphs on components of a manifold

An open embedding carries a manifold onto some of the components of another one, and a graph with
cut arcs onto the part of a graph on these components.  It also carries the sheets of the graph, the
triangles on them, their corners and the curves from the corners to the base points of tracks, and
the exterior of the graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Part.IsRestriction`: parts on some components.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Part.IsRestriction.sheet_eq`, `cellFace_eq`: the sheets and their
  triangles.
* `FurtherTheorems.GraphHQFT.CutGraph.Part.IsRestriction.preimage_support`, `preimage_exterior`: the
  points of the graph and its exterior.
* `FurtherTheorems.GraphHQFT.CutGraph.Part.IsRestriction.cornerCurve_eq`: the curves from the corners.
-/

open Set Topology RibbonGraphB
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open DefectTQFT.TetraSystem (edgeMiddle)
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph.Part

variable {V W : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W} {F : Part Γ Δ}

/-- **A part on some components**: an open embedding carries the coupons and arcs to those of the
larger graph that meet its image, and cut arcs are cut there, too. -/
structure IsRestriction (F : Part Γ Δ) (i : V.W → W.W) : Prop where
  isOpenEmbedding : IsOpenEmbedding i
  coupon_eq : ∀ c, ∀ p ∈ box, Δ.coupon (F.coupon c) p = i (Γ.coupon c p)
  arc_eq : ∀ a e, ∀ p ∈ box, Δ.arc (F.arc a e) e p = i (Γ.arc a e p)
  mem_cut : ∀ a ∈ Γ.cut, ∀ e, F.arc a e ∈ Δ.cut
  exists_coupon : ∀ c, ∀ p ∈ box, Δ.coupon c p ∈ range i → ∃ c', F.coupon c' = c

namespace IsRestriction

variable {i : V.W → W.W} (H : F.IsRestriction i)

include H

theorem injective : Function.Injective i :=
  H.isOpenEmbedding.injective

theorem mem_cut_iff (a : Γ.Arc) (e : Bool) : F.arc a e ∈ Δ.cut ↔ a ∈ Γ.cut :=
  ⟨fun h => by_contra fun ha => F.notMem_cut a ha (by rwa [F.arc_of_notMem ha] at h),
    fun h => H.mem_cut a h e⟩

theorem mem_cut_strand {r : Γ.Strand} (hr : r.1.1 ∈ Γ.cut) : (F.strand r).1.1 ∈ Δ.cut := by
  rw [strand, Δ.strand_fst]
  exact H.mem_cut _ hr _

theorem half_eq (a : Γ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ halfBox e) :
    Δ.half (F.arc a e) e p = i (Γ.half a e p) := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := Γ.exists_half_eq a e hp
  have hb : (p.1, t, p.2.2) ∈ box := ⟨hp.1.1, ht, hp.1.2.2⟩
  rw [h₁, ← H.arc_eq a e _ hb]
  by_cases ha : a ∈ Γ.cut
  · rw [Δ.half_of_mem (H.mem_cut a ha e), ← h₂ ha]
  · rw [Δ.half_of_notMem ((H.mem_cut_iff a e).not.2 ha), h₃ ha]

/-- The sheets are carried to sheets. -/
theorem sheet_eq (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    {z' : couponPage (Δ.size (F.coupon c))} (hz : (z' : ℂ) = z) :
    Δ.sheet (F.coupon c) b z' = i (Γ.sheet c b z) := by
  show sheetMap (Δ.size_pos _) (Δ.coupon _) (fun j => Δ.half (Δ.sideArc (F.coupon c) b j) b) b z' =
    i (sheetMap (Γ.size_pos c) (Γ.coupon c) (fun j => Γ.half (Γ.sideArc c b j) b) b z)
  rw [hz]
  refine sheetMap_eq (F.size_eq c) _ _ i (H.coupon_eq c) (fun j p hp => ?_) z.2
  rw [sideArc_eq]
  exact H.half_eq _ b hp

theorem injective_coupon : Function.Injective F.coupon := fun c c' h => by
  by_contra hc
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  refine (Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hp)
    (H.injective ?_)
  rw [← H.coupon_eq c _ hp, ← H.coupon_eq c' _ hp, h]

theorem injective_whole : Function.Injective F.whole := fun r r' h => by
  have key : ∀ r, (F.whole r).1.1.1 = F.slot r.1.1.1 := fun r =>
    (Δ.strand_fst _ _).trans (F.arc_of_notMem r.2 _)
  have ha := F.injective_slot H.injective_coupon ((key r).symm.trans (h ▸ key r'))
  have hb : ∀ r : {r : Γ.Strand // r.1.1 ∉ Γ.cut}, r.1.1.2 = false := fun r =>
    Bool.eq_false_iff.2 fun h => r.2 (r.1.2 h)
  exact Subtype.ext (Subtype.ext (Prod.ext ha ((hb r).trans (hb r').symm)))

/-- The whole strands at the coupons of the components. -/
theorem exists_whole (r : {r : Δ.Strand // r.1.1 ∉ Δ.cut}) {c : Fin Γ.coupons}
    (hc : F.coupon c = r.1.1.1.1) : ∃ r', F.whole r' = r := by
  obtain ⟨⟨⟨⟨d, j⟩, e⟩, hr⟩, ha⟩ := r
  subst hc
  obtain rfl : e = false := Bool.eq_false_iff.2 fun h => ha (hr h)
  set a : Γ.Arc := ⟨c, j.cast (F.size_eq c).symm⟩
  have ha' : a ∉ Γ.cut := fun h => ha (H.mem_cut a h false)
  refine ⟨⟨Γ.strand a false, by rwa [Γ.strand_fst]⟩, Subtype.ext ?_⟩
  exact (F.strand_strand a false).trans (Δ.strand_val ⟨(⟨F.coupon c, j⟩, false), hr⟩)

/-- All arcs that meet the components are there. -/
theorem exists_arc (a : Δ.Arc) (e : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : Δ.arc a e p ∈ range i) : ∃ a', F.arc a' e = a := by
  have hfoot : ((1 / 2 : ℝ), level (!e), (0 : ℝ)) ∈ box :=
    ⟨by norm_num, by cases e <;> simp [level], by norm_num⟩
  have hr : IsClopen (range i) := ⟨(isCompact_range H.isOpenEmbedding.continuous).isClosed,
    H.isOpenEmbedding.isOpen_range⟩
  have hc : IsPreconnected (Δ.arc a e '' box) := ((convex_Icc (0 : ℝ) 1).prod
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))).isPreconnected.image _
      (Δ.continuousOn_arc a e)
  have hsub := hc.subset_isClopen hr ⟨_, mem_image_of_mem _ hp, h⟩
  obtain ⟨δ, hδ, hfeq⟩ := Δ.arc_foot a e
  have hq := hfeq (1 / 2) (by norm_num) 0 (by norm_num) 0 (by simpa using hδ)
  rw [add_zero] at hq
  obtain ⟨c, hc⟩ := H.exists_coupon _ _
    ⟨FurtherTheory.GraphHQFT.RibbonGraph.portPlace_mem _ (by norm_num),
      by cases e <;> simp [level], by norm_num⟩ (hq ▸ hsub (mem_image_of_mem _ hfoot))
  obtain ⟨a', ha'⟩ : ∃ a', F.slot (Γ.foot a' e) = Δ.foot a e := by
    generalize Δ.foot a e = b at hc
    obtain ⟨d, j⟩ := b
    subst hc
    obtain ⟨a', ha'⟩ := Γ.exists_foot_eq ⟨c, j.cast (F.size_eq c).symm⟩ e
    exact ⟨a', by rw [ha']; rfl⟩
  refine ⟨a', ?_⟩
  rw [← F.foot_arc] at ha'
  cases e
  exacts [ha', Δ.perm.injective ha']

/-- The points of the strata of the larger graph that lie in the components. -/
theorem preimage_strata {A B : Set (ℝ × ℝ × ℝ)} (hA : A ⊆ box) (hB : B ⊆ box) :
    i ⁻¹' ((⋃ c, Δ.coupon c '' A) ∪ ⋃ a, ⋃ e, Δ.arc a e '' B) =
      (⋃ c, Γ.coupon c '' A) ∪ ⋃ a, ⋃ e, Γ.arc a e '' B := by
  ext q
  simp only [mem_preimage, mem_union, mem_iUnion, mem_image]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨c, p, hp, h⟩
    obtain ⟨c, rfl⟩ := H.exists_coupon c p (hA hp) (h ▸ mem_range_self q)
    exact ⟨c, p, hp, H.injective ((H.coupon_eq c p (hA hp)).symm.trans h)⟩
  · rintro ⟨c, p, hp, rfl⟩
    exact ⟨F.coupon c, p, hp, H.coupon_eq c p (hA hp)⟩
  · rintro ⟨a, e, p, hp, h⟩
    obtain ⟨a, rfl⟩ := H.exists_arc a e (hB hp) (h ▸ mem_range_self q)
    exact ⟨a, e, p, hp, H.injective ((H.arc_eq a e p (hB hp)).symm.trans h)⟩
  · rintro ⟨a, e, p, hp, rfl⟩
    exact ⟨F.arc a e, e, p, hp, H.arc_eq a e p (hB hp)⟩

theorem preimage_body : i ⁻¹' Δ.body = Γ.body :=
  H.preimage_strata subset_rfl subset_rfl

theorem preimage_support : i ⁻¹' Δ.support = Γ.support :=
  H.preimage_strata (prod_mono subset_rfl (prod_mono subset_rfl (by norm_num)))
    (prod_mono (by norm_num) (prod_mono subset_rfl (by norm_num)))

theorem preimage_exterior : i ⁻¹' Δ.exterior = Γ.exterior := by
  rw [exterior, exterior, preimage_compl,
    H.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage H.isOpenEmbedding.continuous,
    H.preimage_body]

theorem cellFace_eq (y : Γ.Cell) (q : stdSimplex ℝ (Fin 3)) :
    Δ.cellFace (F.cell y) q = i (Γ.cellFace y q) :=
  H.sheet_eq y.1 y.2.1 (ColouredCutGraph.coe_stdFace_cast (F.size_eq _) _ _ _ _ _)

/-! ### Corners and the curves from them -/

theorem corner_eq (y : Γ.Corner) : Δ.corner (F.corner y) = i (Γ.corner y) := by
  rcases y with ⟨c, b⟩ | ⟨r, b⟩
  · exact H.coupon_eq c _ (poleBox_mem b)
  · rw [Γ.corner_inr, ← H.half_eq _ _ (endBox_mem_halfBox _ b), Δ.half_endBox]
    rfl

theorem thick_eq (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Δ.thick (F.strand r) p = i (Γ.thick r p) := by
  rw [strand, Δ.thick_strand]
  exact H.arc_eq _ _ p hp

theorem slitLevel_eq (r : Γ.Strand) : Δ.slitLevel (F.strand r) = Γ.slitLevel r := by
  by_cases h : r.1.1 ∈ Γ.cut
  · have h' := H.mem_cut _ h r.1.2
    have : F.strand r = ⟨(F.arc r.1.1 r.1.2, r.1.2), fun _ => h'⟩ := dif_pos h'
    rw [slitLevel, slitLevel, if_pos h, this, if_pos h']
  · have h' : (F.strand r).1.1 ∉ Δ.cut := by
      rwa [strand, Δ.strand_fst, H.mem_cut_iff]
    rw [slitLevel, slitLevel, if_neg h, if_neg h']

theorem endPlace_eq (r : Γ.Strand) (b : Bool) : Δ.endPlace (F.strand r) b = Γ.endPlace r b := by
  rw [endPlace, endPlace, H.slitLevel_eq]

/-- The curves from the corners are carried to those from the corners. -/
theorem cornerCurve_eq (y : Γ.Corner) (s : I) :
    (Δ.cornerCurve (F.corner y) s : W.W) = i (Γ.cornerCurve y s) := by
  have trans : ∀ {a b c : ↥Δ.supportᶜ} {a' b' c' : ↥Γ.supportᶜ} {p : Path a b} {q : Path b c}
      {p' : Path a' b'} {q' : Path b' c'}, (∀ s, (p s : W.W) = i (p' s)) →
      (∀ s, (q s : W.W) = i (q' s)) → ∀ s, ((p.trans q) s : W.W) = i ((p'.trans q') s) :=
    fun h h' s => by
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      exacts [h _, h' _]
  revert s
  rcases y with ⟨c, _ | _⟩ | ⟨r, _ | _⟩
  · exact fun s => H.corner_eq (.inl (c, false))
  · have hc := H.coupon_eq c
    have ha := H.arc_eq (Γ.firstArc c) false
    have hn := F.size_eq c
    have port : ∀ {p : ℝ × ℝ × ℝ} {z : ℝ}, p ∈ box → z ∈ Icc (-1 : ℝ) 1 → ∀ s : I,
        Δ.coupon (F.coupon c) (boxMix p (portPlace (Δ.size (F.coupon c)) 0 0, 0, z) s) =
          i (Γ.coupon c (boxMix p (portPlace (Γ.size c) 0 0, 0, z) s)) := fun hp hz s => by
      rw [← hn]
      exact hc _ (boxMix_mem hp (Γ.firstPort_mem c hz) s)
    have port' : ∀ {p : ℝ × ℝ × ℝ} {z : ℝ}, p ∈ box → z ∈ Icc (-1 : ℝ) 1 → ∀ s : I,
        Δ.coupon (F.coupon c) (boxMix (portPlace (Δ.size (F.coupon c)) 0 0, 0, z) p s) =
          i (Γ.coupon c (boxMix (portPlace (Γ.size c) 0 0, 0, z) p s)) := fun hp hz s => by
      rw [← hn]
      exact hc _ (boxMix_mem (Γ.firstPort_mem c hz) hp s)
    refine trans (fun s => port (poleBox_mem true) (by norm_num) s) (trans (trans (fun s => ?_)
      (trans (fun s => ?_) fun s => ?_)) fun s => port' (poleBox_mem false) (by norm_num) s)
    · exact ha _ (boxMix_mem (by norm_num [box]) (by norm_num [box]) s)
    · exact ha _ (boxMix_mem (by norm_num [box]) (by norm_num [box]) s)
    · exact ha _ (boxMix_mem (by norm_num [box]) (by norm_num [box]) s)
  · intro s
    show Δ.thick (F.strand r) (boxMix (Δ.endPlace (F.strand r) false) _ s) = _
    rw [H.endPlace_eq]
    exact H.thick_eq r (boxMix_mem (Γ.endPlace_mem r false) (by norm_num [box]) s)
  · have hl := Γ.slitLevel_mem r
    refine trans (fun s => ?_) fun s => ?_
    · show Δ.thick (F.strand r) (boxMix (Δ.endPlace (F.strand r) true)
        (1, Δ.slitLevel (F.strand r), 1) s) = _
      rw [H.endPlace_eq, H.slitLevel_eq]
      exact H.thick_eq r (boxMix_mem (Γ.endPlace_mem r true) ⟨by norm_num, hl, by norm_num⟩ s)
    · show Δ.thick (F.strand r) (boxMix (1, Δ.slitLevel (F.strand r), 1) _ s) = _
      rw [H.slitLevel_eq]
      exact H.thick_eq r (boxMix_mem ⟨by norm_num, hl, by norm_num⟩ (by norm_num [box]) s)

end IsRestriction

end CutGraph.Part

end FurtherTheorems.GraphHQFT

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Same
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Thirds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Shift

/-!
# The exteriors of a graph with and without an inserted coupon

If the graphs end in the same tiles, then the blocks of both thicken the same strips.  So there is a
homeomorphism of their exteriors, which carries sheets to sheets.  A half of an arc in which a
coupon is inserted has the same strip as three halves of arcs of the other graph.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_shift_stabilise`
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open FurtherTheorems.GraphHQFT (Shift)
open FurtherTheory.GraphHQFT.RibbonGraph (stripBox strip sheet block)
open FieldTheoryResults.CutOpen (Slit Thickening)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

include J in
/-- Every coupon of the new graph has an arc. -/
theorem isTied (h : Γ.IsTied) : Γ'.IsTied := fun c => by
  obtain ⟨_ | c, rfl⟩ := J.coupon.surjective c
  · exact ⟨false, by simp [J.legs_false]⟩
  · obtain ⟨top, h⟩ := h c
    exact ⟨top, fun e => h (by rw [J.legs_eq, e]; rfl)⟩

variable {T : Thickening W.W Γ.Flank} {T' : Thickening W.W Γ'.Flank}

/-- **The sheets of the graph without the coupon** are carried to those of the graph with it on the
same sides of the arcs. -/
theorem apply_side (hT : T.block = block) (hT' : T'.block = block) {Θ : T.exterior ≃ₜ T'.exterior}
    (hΘ : ∀ x, T'.close (Θ x) = T.close x) {a : Γ.Flank} {b : Γ'.Flank} (hr : J.arc b.1.1 = a.1.1)
    (hab : (b.2 == b.1.2) = (a.2 == a.1.2)) (α : C(Slit, Slit))
    (hα : MapsTo α Slit.inner Slit.inner) (H : ∀ p : Slit, strip b.1 p = strip a.1 (α p))
    (p : Slit) : Θ (T.side a (α p)) = T'.side b p := by
  refine RibbonGraph.apply_side (j := id) (σ := id) (T := T) (a := a) (b := b)
    Function.injective_id (fun a p => congrFun (congrFun hT a) p)
    (fun a b p hp q hq hs e => ⟨b.2, ?_⟩) hT' hab (fun p hp => ?_) α (.id _) hα (mapsTo_id _)
      (surjOn_id _) (fun p => ?_) hΘ p
  · rw [hT] at e
    exact Prod.ext (half_eq_of_block_eq hp hq e hs).1.symm rfl
  · obtain ⟨w, hw, t, ht, e⟩ := J.exists_arc b.1.1 hp
    refine ⟨w, hw.1, (_, t, p.2.2), ⟨?_, ht, hp.2.2⟩, rfl, by rw [e, hr]; rfl⟩
    have := hp.1
    constructor <;> nlinarith [hw.1, hw.2, this.1, this.2]
  · exact (block_eq_strip b p.2).trans ((H p).trans (block_eq_strip a (α p).2).symm)

end RibbonGraph.Insertion

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

namespace ColouredCobordism

/-- **The exterior of a graph with an inserted coupon is shifted to that of the graph without it.**
The coupon is in the half `(J.whole, true)` of an arc.  Its strip is divided in three, from the
middle of the first piece to the coupon, from there to the middle of the second piece, and from
there to the old end.  All sheets are carried to those of the other graph on the same sides, in some
coordinates of its strips, which are those of thirds of this strip. -/
theorem exists_shift_stabilise (P : ColouredCobordism M N) {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) (s t)
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) (hP : P.graph.IsTied) {a : Frame M} {b : Frame N}
    (ha : P.source.Fits a) (hb : P.target.Fits b) (ha' : s.Fits a) (hb' : t.Fits b)
    (hm : Γ.arc (J.piece true) (1 / 2, 1 / 2, 0) = P.graph.arc J.whole (1 / 2, 1 / 2, 0)) :
    ∃ (σ : Shift P.space P.graph.support
        (Γ.core ∩ P.graph.exterior ∪ (𝓡∂ (2 + 1)).boundary P.space.W) Γ.exterior P.graph.exterior)
      (B : P.graph.StripMap), (∀ h, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map h (1, ζ) = (1, ζ)) ∧
      (∀ f : P.graph.Flank, f.1 ≠ (J.whole, true) → ∀ p ∈ stripBox,
        σ.follow id (sheet (J.half f.1, f.2) p) = sheet f (B.map f.1 p)) ∧
      (∀ e o, ∀ p ∈ stripBox, σ.follow id (sheet ((J.piece e, e), o) p) =
        sheet ((J.whole, true), o == e)
          (B.map (J.whole, true) ((bif e then p.1 else 2 - p.1) / 3, p.2))) ∧
      ∀ o, ∀ p ∈ stripBox, σ.follow id (sheet ((J.piece false, true), o) p) =
        sheet ((J.whole, true), o) (B.map (J.whole, true) ((2 + p.1) / 3, p.2)) := by
  have hΓ := J.isTied hP
  have hd : Disjoint (range P.source.toFun) (range P.target.toFun) := by
    rw [P.source.range_toFun, P.target.range_toFun]
    exact P.space.disjoint_range
  have hi : (𝓡∂ (2 + 1)).boundary P.space.W =
      range (Sum.elim P.source.toFun P.target.toFun) := by
    rw [Sum.elim_range, P.source.range_toFun, P.target.range_toFun]
    exact P.space.range_union.symm
  have hs : s.toFun = P.source.toFun := funext hst.1.1
  have ht : t.toFun = P.target.toFun := funext hst.2.1
  obtain ⟨T, T', hT, hT', e, e', hl, hl', hsl, hag, hf, hp, hp'⟩ := RibbonGraph.exists_thickenings
    ((hs ▸ ha'.isTiled).sum (ht ▸ hb'.isTiled) hd) (ha.isTiled.sum hb.isTiled hd) hi hΓ hP J.core_eq
  obtain ⟨Θ, hΘ⟩ := Thickening.exists_homeomorph hsl
  have hS : P.graph.support ⊆ T.body := by
    rw [Thickening.body, hT, RibbonGraph.iUnion_block hΓ]
    exact J.support_subset.trans Γ.support_subset_body
  have hS' : P.graph.support ⊆ T'.body := by
    rw [Thickening.body, hT', RibbonGraph.iUnion_block hP]
    exact P.graph.support_subset_body
  obtain ⟨σ, rfl⟩ := FurtherTheorems.GraphHQFT.exists_shift hΘ hsl hag hf hp hp' hS hS' (by
    rw [hT']
    exact fun a s hs => RibbonGraph.block_mem_support a hs)
  have hslits : T.slits = Γ.core := by rw [Thickening.slits, hT, RibbonGraph.core]
  obtain ⟨B, hB₁, hB₂, hB₃, hB₄⟩ := J.exists_stripMap hm
  -- the sheets
  have key : ∀ (a : P.graph.Flank) (b : Γ.Flank), J.arc b.1.1 = a.1.1 →
      (b.2 == b.1.2) = (a.2 == a.1.2) → ∀ u : ℝ → ℝ, Continuous u →
      MapsTo u (Icc 0 1) (Icc 0 1) → MapsTo u (Ioo 0 1) (Ioo 0 1) →
      (∀ p ∈ stripBox, strip b.1 p = strip a.1 (B.map a.1 (u p.1, p.2))) →
      ∀ p ∈ stripBox, σ.follow id (sheet b p) = sheet a (B.map a.1 (u p.1, p.2)) := by
    intro a b hr hab u hu hu₁ hu₂ H p hp
    let α : C(Slit, Slit) := ⟨fun p => ⟨(u p.1.1, p.1.2), hu₁ p.2.1, p.2.2⟩, by fun_prop⟩
    have h := J.apply_side (Θ := σ.map.symm) hT' hT (fun x => by
      rw [← hΘ, Homeomorph.apply_symm_apply]) hr hab ((B.slit a.1).comp α)
        (fun p hp => B.slit_mem_inner _ (p := α p) ⟨hu₂ hp.1, hp.2⟩) (fun p => H p p.2) ⟨p, hp⟩
    have hm : sheet b p = (T.side b ⟨p, hp⟩).1 := (congrFun (congrFun hT _) _).symm
    exact (σ.follow_of_mem (hm ▸ Subtype.mem _)).trans ((congrArg (fun y => (σ.map y : P.space.W))
      ((Subtype.ext hm).trans h.symm)).trans ((congrArg Subtype.val
        (σ.map.apply_symm_apply _)).trans (congrFun (congrFun hT' _) _)))
  have fin : ∃ σ : Shift P.space P.graph.support (T.slits ∩ T'.exterior ∪
        (𝓡∂ (2 + 1)).boundary P.space.W) T.exterior T'.exterior,
      (∀ f : P.graph.Flank, f.1 ≠ (J.whole, true) → ∀ p ∈ stripBox,
        σ.follow id (sheet (J.half f.1, f.2) p) = sheet f (B.map f.1 p)) ∧
      (∀ e o, ∀ p ∈ stripBox, σ.follow id (sheet ((J.piece e, e), o) p) =
        sheet ((J.whole, true), o == e)
          (B.map (J.whole, true) ((bif e then p.1 else 2 - p.1) / 3, p.2))) ∧
      ∀ o, ∀ p ∈ stripBox, σ.follow id (sheet ((J.piece false, true), o) p) =
        sheet ((J.whole, true), o) (B.map (J.whole, true) ((2 + p.1) / 3, p.2)) := by
    refine ⟨σ, fun f hf => key f _ (J.arc_half _) rfl id continuous_id (mapsTo_id _) (mapsTo_id _)
      (hB₂ _ hf), fun e o => ?_, fun o => ?_⟩
    · refine key ((J.whole, true), o == e) ((J.piece e, e), o) (J.arc_piece e) (by simp)
        (fun s => (bif e then s else 2 - s) / 3) (by cases e <;> simp only [cond] <;> fun_prop)
        (fun s hs => ?_) (fun s hs => ?_) (hB₃ e) <;> cases e <;> constructor <;>
          simp only [cond] <;> linarith [hs.1, hs.2]
    · refine key ((J.whole, true), o) ((J.piece false, true), o) (J.arc_piece _) rfl
        (fun s => (2 + s) / 3) (by fun_prop) (fun s hs => ?_) (fun s hs => ?_) hB₄ <;>
          constructor <;> linarith [hs.1, hs.2]
  rw [hslits, e, e'] at fin
  obtain ⟨σ, h₂, h₃, h₄⟩ := fin
  exact ⟨σ, B, hB₁, h₂, h₃, h₄⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Shift
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thin

/-!
# The shift of the exteriors of a composite

If the strips of a composite are those of both parts, then the exteriors of the graphs of both parts
are shifted to the exterior of the graph of the composite, and sheets are carried to sheets.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.SheetShift`: such shifts.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.nonempty_sheetShift`: there is one.
-/

open Set CategoryTheory TensorCat HQFT
open FurtherTheorems.GraphHQFT (Shift)
open FieldTheoryResults.CutOpen (Thickening)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Composite

open RibbonGraph (stripBox sheet)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {P' : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (D : P.Composite P' Q)

/-- The points outside the blocks of both parts. -/
def outside : Set Q.space.W :=
  D.j₀ '' P.graph.exterior ∪ D.j₁ '' P'.graph.exterior

/-- **A shift of the exteriors of both parts** to that of the composite, which carries the sheets of
both parts to those of the composite.  It keeps the ends of the strips and the boundary. -/
structure SheetShift (A : P.graph.StripMap) (A' : P'.graph.StripMap) (B : Q.graph.StripMap) extends
    Shift Q.space D.thin (Q.graph.core ∩ Q.graph.exterior ∪ (𝓡∂ (2 + 1)).boundary Q.space.W)
      D.outside Q.graph.exterior where
  sheet₀ : ∀ (a : P.graph.Flank), ∀ p ∈ stripBox, toShift.follow D.j₀ (sheet a (A.map a.1 p)) =
    sheet ((D.part₀.arc a.1.1, a.1.2), a.2) (B.map (D.part₀.arc a.1.1, a.1.2) p)
  sheet₁ : ∀ (a : P'.graph.Flank), ∀ p ∈ stripBox, toShift.follow D.j₁ (sheet a (A'.map a.1 p)) =
    sheet ((D.part₁.arc a.1.1, a.1.2), a.2) (B.map (D.part₁.arc a.1.1, a.1.2) p)

/-- **There is a shift** if the strips of the composite are those of both parts. -/
theorem nonempty_sheetShift {a : Frame L} {b : Frame M} {c : Frame N} (ha : P.source.Fits a)
    (hb : P.target.Fits b) (hb' : P'.source.Fits b) (hc : P'.target.Fits c) (ha' : Q.source.Fits a)
    (hc' : Q.target.Fits c) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied) (hQ : Q.graph.IsTied)
    {A : P.graph.StripMap} {A' : P'.graph.StripMap} {B : Q.graph.StripMap}
    (hA : ∀ h, ∀ p ∈ stripBox,
      RibbonGraph.block ((D.part₀.arc h.1, h.2), false) ((B.map (D.part₀.arc h.1, h.2) p).1, 0,
        (B.map (D.part₀.arc h.1, h.2) p).2) =
          D.j₀ (RibbonGraph.block (h, false) ((A.map h p).1, 0, (A.map h p).2)))
    (hA' : ∀ h, ∀ p ∈ stripBox,
      RibbonGraph.block ((D.part₁.arc h.1, h.2), false) ((B.map (D.part₁.arc h.1, h.2) p).1, 0,
        (B.map (D.part₁.arc h.1, h.2) p).2) =
          D.j₁ (RibbonGraph.block (h, false) ((A'.map h p).1, 0, (A'.map h p).2))) :
    Nonempty (D.SheetShift A A' B) := by
  obtain ⟨T, T', hT, hT', e, e', hl, hl', hs, hag, hf, hp, hp'⟩ := D.exists_thickenings ha hb hb' hc
    ha' hc' hP hP' hQ (RibbonGraph.core_eq_union D.bijective_arc.surjective hA hA')
  obtain ⟨Θ, hΘ⟩ := Thickening.exists_homeomorph hs
  have hS : D.thin ⊆ T.body := by
    rw [Thickening.body, hT]
    exact (union_subset_union (image_mono P.graph.support_subset_body)
      (image_mono P'.graph.support_subset_body)).trans (IsSplit.iUnion_unionBlock hP hP').superset
  have hS' : D.thin ⊆ T'.body := by
    rw [Thickening.body, hT', RibbonGraph.iUnion_block hQ]
    exact D.thin_subset.trans Q.graph.support_subset_body
  have hslits : T.slits = Q.graph.core := by
    rw [hs, Thickening.slits, hT', RibbonGraph.core]
  obtain ⟨s, rfl⟩ := FurtherTheorems.GraphHQFT.exists_shift hΘ hs hag hf hp hp' hS hS' (by
    rw [hT']
    exact fun a s hs => D.block_mem_thin a hs)
  have h₀ := D.apply_sheet₀ hT hT' hΘ hb hP hA
  have h₁ := D.apply_sheet₁ hT hT' hΘ hb' hP' hA'
  have key : ∃ s : Shift Q.space D.thin (T.slits ∩ T'.exterior ∪ (𝓡∂ (2 + 1)).boundary Q.space.W)
      T.exterior T'.exterior,
      (∀ (a : P.graph.Flank), ∀ p ∈ stripBox, s.follow D.j₀ (sheet a (A.map a.1 p)) =
        sheet ((D.part₀.arc a.1.1, a.1.2), a.2) (B.map (D.part₀.arc a.1.1, a.1.2) p)) ∧
      ∀ (a : P'.graph.Flank), ∀ p ∈ stripBox, s.follow D.j₁ (sheet a (A'.map a.1 p)) =
        sheet ((D.part₁.arc a.1.1, a.1.2), a.2) (B.map (D.part₁.arc a.1.1, a.1.2) p) := by
    refine ⟨s, fun a p hp => ?_, fun a p hp => ?_⟩
    · have hm : D.j₀ (sheet a (A.map a.1 p)) = (T.side (.inl a) (A.slit a.1 ⟨p, hp⟩)).1 :=
        (congrFun (congrFun hT (.inl a)) _).symm
      exact (s.follow_of_mem (hm ▸ Subtype.mem _)).trans ((congrArg (fun y => (s.map y : Q.space.W))
        (Subtype.ext hm)).trans ((congrArg Subtype.val (h₀ a ⟨p, hp⟩)).trans
          (congrFun (congrFun hT' _) _)))
    · have hm : D.j₁ (sheet a (A'.map a.1 p)) = (T.side (.inr a) (A'.slit a.1 ⟨p, hp⟩)).1 :=
        (congrFun (congrFun hT (.inr a)) _).symm
      exact (s.follow_of_mem (hm ▸ Subtype.mem _)).trans ((congrArg (fun y => (s.map y : Q.space.W))
        (Subtype.ext hm)).trans ((congrArg Subtype.val (h₁ a ⟨p, hp⟩)).trans
          (congrFun (congrFun hT' _) _)))
  rw [hslits, e, e'] at key
  obtain ⟨s, h₀, h₁⟩ := key
  exact ⟨⟨s, h₀, h₁⟩⟩

end FurtherTheory.GraphHQFT.ColouredCobordism.Composite

end

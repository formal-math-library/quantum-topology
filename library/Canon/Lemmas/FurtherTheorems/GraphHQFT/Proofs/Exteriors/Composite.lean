/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.End
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Pair
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Sheets
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard

/-!
# The exteriors of a composite

If the strips of the graph of a composite are those of both parts, then the blocks of this graph and
those of the graphs of both parts are thickenings of the same slits.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_thickenings`: the thickenings.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.apply_sheet₀`, `apply_sheet₁`: maps between
  them over the manifold carry sheets to sheets.
-/

open Set Filter Topology Manifold RibbonGraphB CategoryTheory TensorCat HQFT FieldTheoryResults.CutOpen
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W W' V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Γ' : RibbonGraph W'}
  {Δ : RibbonGraph V}

/-- The strips of a graph in other coordinates. -/
theorem StripMap.iUnion_image (A : Γ.StripMap) :
    ⋃ h, (fun p => block (h, false) ((A.map h p).1, 0, (A.map h p).2)) '' stripBox = Γ.core := by
  ext w
  rw [core, mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨h, p, hp, rfl⟩
    have hm := (A.bijOn h).mapsTo hp
    exact ⟨(h, false), mem_image_of_mem _ ⟨hm.1, rfl, hm.2⟩⟩
  · rintro ⟨⟨h, o⟩, ⟨s, y, ζ⟩, ⟨hs, rfl : y = 0, hζ⟩, rfl⟩
    have hm : (s, ζ) ∈ stripBox := ⟨hs, hζ⟩
    obtain ⟨p, hp, e⟩ := (A.bijOn h).surjOn hm
    refine ⟨h, p, hp, ?_⟩
    simp only [e]
    exact block_zero_eq h false o hm

/-- The strips of a graph are those of two others, if they are so in some coordinates. -/
theorem core_eq_union {j : W.W → V.W} {j' : W'.W → V.W} {arc : Fin Γ.arcs → Fin Δ.arcs}
    {arc' : Fin Γ'.arcs → Fin Δ.arcs} (hs : Function.Surjective (Sum.elim arc arc'))
    {A : Γ.StripMap} {A' : Γ'.StripMap} {B : Δ.StripMap} (hA : ∀ h, ∀ p ∈ stripBox,
      block ((arc h.1, h.2), false) ((B.map (arc h.1, h.2) p).1, 0, (B.map (arc h.1, h.2) p).2) =
        j (block (h, false) ((A.map h p).1, 0, (A.map h p).2)))
    (hA' : ∀ h, ∀ p ∈ stripBox, block ((arc' h.1, h.2), false)
      ((B.map (arc' h.1, h.2) p).1, 0, (B.map (arc' h.1, h.2) p).2) =
        j' (block (h, false) ((A'.map h p).1, 0, (A'.map h p).2))) :
    Δ.core = j '' Γ.core ∪ j' '' Γ'.core := by
  rw [← A.iUnion_image, ← A'.iUnion_image, ← B.iUnion_image, image_iUnion, image_iUnion]
  refine Subset.antisymm (iUnion_subset fun ⟨r, e⟩ => ?_)
    (union_subset (iUnion_subset fun h => ?_) (iUnion_subset fun h => ?_))
  · obtain ⟨r | r, rfl⟩ := hs r <;> rintro _ ⟨p, hp, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨(r, e), _, mem_image_of_mem _ hp, (hA (r, e) p hp).symm⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(r, e), _, mem_image_of_mem _ hp, (hA' (r, e) p hp).symm⟩)
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨(arc h.1, h.2), p, hp, hA h p hp⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨(arc' h.1, h.2), p, hp, hA' h p hp⟩

end RibbonGraph

/-- Between its ends a block of one part meets only the two blocks of its half of an arc. -/
theorem IsSplit.exists_eq_inl {W W' V : HQFT.Cobordism.{0} 2} {S ι : Type*} {i : S → W.W}
    {i' : S → W'.W} {j : W.W → V.W} {j' : W'.W → V.W} (h : IsSplit i i' j j')
    {tile : ι → ℝ × ℝ → S} {Γ : RibbonGraph W} {Γ' : RibbonGraph W'} {t : ι → Fin Γ.arcs × Bool}
    (hΓ : Γ.IsTiled i tile t) (hc : ∀ c, ∃ top, Γ.legs c top ≠ []) {a : Γ.Flank}
    {b : Γ.Flank ⊕ Γ'.Flank} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (hs : p.1 ∈ Ioo (0 : ℝ) 1)
    (e : unionBlock Γ Γ' j j' (.inl a) p = unionBlock Γ Γ' j j' b q) : ∃ o, b = .inl (a.1, o) := by
  rcases b with b | b
  · have e := RibbonGraph.half_eq_of_block_eq hp hq (h.isClosedEmbedding.injective e) hs
    exact ⟨b.2, congrArg Sum.inl (Prod.ext e.1.symm rfl)⟩
  · obtain ⟨m, e, -⟩ := h.exists_eq _ _ e
    exact (hs.2.ne (hΓ.exists_eq_flank hc hp e).1).elim

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The graph ends in the tiles of a frame. -/
theorem ColouredSurface.EndIso.Fits.isTiled {M : ColouredSurface S φ} {P : ColouredXGraph S φ}
    {o : Bool} {f : M.EndIso P o} {a : Frame M} (h : f.Fits a) :
    P.graph.IsTiled f.toFun a.tile f.tip :=
  f.isTiled fun m q hq => (h m).self_of_nhdsSet q hq

namespace ColouredCobordism.Composite

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {P' : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (D : P.Composite P' Q) {A : P.graph.StripMap}
  {A' : P'.graph.StripMap} {B : Q.graph.StripMap}


/-- **Two thickenings of the strips of a composite**: by the blocks of both parts, and by those of
the composite.  They agree on the boundary. -/
theorem exists_thickenings {a : Frame L} {b : Frame M} {c : Frame N} (ha : P.source.Fits a)
    (hb : P.target.Fits b) (hb' : P'.source.Fits b) (hc : P'.target.Fits c) (ha' : Q.source.Fits a)
    (hc' : Q.target.Fits c) (hP : P.graph.IsTied) (hP' : P'.graph.IsTied) (hQ : Q.graph.IsTied)
    (hcore : Q.graph.core = D.j₀ '' P.graph.core ∪ D.j₁ '' P'.graph.core) :
    ∃ (T : Thickening Q.space.W (P.graph.Flank ⊕ P'.graph.Flank))
      (T' : Thickening Q.space.W Q.graph.Flank),
      T.block = unionBlock P.graph P'.graph D.j₀ D.j₁ ∧ T'.block = RibbonGraph.block ∧
      T.exterior = D.j₀ '' P.graph.exterior ∪ D.j₁ '' P'.graph.exterior ∧
      T'.exterior = Q.graph.exterior ∧ LocallyConnectedSpace T.exterior ∧
      LocallyConnectedSpace T'.exterior ∧ T.slits = T'.slits ∧
      T.Agree T' ((𝓡∂ (2 + 1)).boundary Q.space.W) ∧
      (∀ t w, T.flow t w ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ↔
        w ∈ (𝓡∂ (2 + 1)).boundary Q.space.W) ∧
      (∀ (w : T.exterior) l, T.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ↔
        (w : Q.space.W) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W) ∧
      ∀ (w : T'.exterior) l, T'.press (w, l) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ↔
        (w : Q.space.W) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W := by
  have hs : D.j₀ ∘ P.source.toFun = Q.source.toFun := funext fun m => (D.source_eq.1 m).symm
  have ht : D.j₁ ∘ P'.target.toFun = Q.target.toFun := funext fun m => (D.target_eq.1 m).symm
  have hd : Disjoint (range P.source.toFun) (range P.target.toFun) := by
    rw [P.source.range_toFun, P.target.range_toFun]
    exact P.space.disjoint_range
  have hd' : Disjoint (range P'.target.toFun) (range P'.source.toFun) := by
    rw [P'.source.range_toFun, P'.target.range_toFun]
    exact P'.space.disjoint_range.symm
  exact D.isSplit.exists_thickenings hb.isTiled hb'.isTiled ha.isTiled hc.isTiled
    (hs ▸ ha'.isTiled) (ht ▸ hc'.isTiled) (Q.space.range_union.symm.trans (congrArg₂ (· ∪ ·)
      (Q.source.range_toFun.symm.trans (congrArg range hs.symm))
      (Q.target.range_toFun.symm.trans (congrArg range ht.symm)))) hd hd' hP hP' hQ hcore

variable {T : Thickening Q.space.W (P.graph.Flank ⊕ P'.graph.Flank)}
  {T' : Thickening Q.space.W Q.graph.Flank} (hT : T.block = unionBlock P.graph P'.graph D.j₀ D.j₁)
  (hT' : T'.block = RibbonGraph.block) {Θ : T.exterior ≃ₜ T'.exterior}
  (hΘ : ∀ x, T'.close (Θ x) = T.close x) {b : Frame M}

include hT hT' hΘ

/-- **The sheets of the first part** are carried to sheets of the composite. -/
theorem apply_sheet₀ (hb : P.target.Fits b) (hP : P.graph.IsTied)
    (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox,
      RibbonGraph.block ((D.part₀.arc h.1, h.2), false) ((B.map (D.part₀.arc h.1, h.2) p).1, 0,
        (B.map (D.part₀.arc h.1, h.2) p).2) =
          D.j₀ (RibbonGraph.block (h, false) ((A.map h p).1, 0, (A.map h p).2)))
    (a : P.graph.Flank) (p : Slit) : Θ (T.side (.inl a) (A.slit a.1 p)) =
      T'.side ((D.part₀.arc a.1.1, a.1.2), a.2) (B.slit (D.part₀.arc a.1.1, a.1.2) p) :=
  RibbonGraph.apply_sheet (σ := Sum.inl) D.isClosedEmbedding₀.injective
    (fun a p => congrFun (congrFun hT (.inl a)) p)
    (fun _ _ _ hp _ hq hs e => D.isSplit.exists_eq_inl hb.isTiled hP hp hq hs (hT ▸ e)) hT'
    (fun r p hp => (D.part₀.isPart.2.2.1 r p hp).imp fun _ h => ⟨h.1, h.2.1⟩) hA hΘ a p

/-- **The sheets of the second part** are carried to sheets of the composite. -/
theorem apply_sheet₁ (hb : P'.source.Fits b) (hP : P'.graph.IsTied)
    (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox,
      RibbonGraph.block ((D.part₁.arc h.1, h.2), false) ((B.map (D.part₁.arc h.1, h.2) p).1, 0,
        (B.map (D.part₁.arc h.1, h.2) p).2) =
          D.j₁ (RibbonGraph.block (h, false) ((A'.map h p).1, 0, (A'.map h p).2)))
    (a : P'.graph.Flank) (p : Slit) : Θ (T.side (.inr a) (A'.slit a.1 p)) =
      T'.side ((D.part₁.arc a.1.1, a.1.2), a.2) (B.slit (D.part₁.arc a.1.1, a.1.2) p) := by
  refine RibbonGraph.apply_sheet (σ := Sum.inr) D.isClosedEmbedding₁.injective
    (fun a p => congrFun (congrFun hT (.inr a)) p) (fun a b p hp q hq hs e => ?_) hT'
    (fun r p hp => (D.part₁.isPart.2.2.1 r p hp).imp fun _ h => ⟨h.1, h.2.1⟩) hA hΘ a p
  rw [hT] at e
  obtain ⟨o, e⟩ := D.isSplit.symm.exists_eq_inl hb.isTiled hP (a := a) (b := b.swap) hp hq hs
    (by cases b <;> exact e)
  exact ⟨o, Sum.swap_leftInverse.injective e⟩

end ColouredCobordism.Composite

end FurtherTheory.GraphHQFT

end

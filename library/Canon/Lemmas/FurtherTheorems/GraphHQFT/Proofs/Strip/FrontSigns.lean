/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Signs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetSign

/-!
# The signs of the triangles in front of a stratum and behind it

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.withMap`: the triangles at a vertex of a region with another
  map.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.hasSigns_frontStar`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.hasSigns_backStar`: the signs.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

/-- **The triangles at a vertex** of a region with another graph, map and paths. -/
def FurtherTheorems.GraphHQFT.Region.Star.withMap {X : Type v'} [TopologicalSpace X] {x : X}
    {P : FurtherTheorems.GraphHQFT.Region X x} {w : P.around.W} {l : Fin 3} {ι α β : Type}
    (K : P.Star w l ι α β) (S : Set P.around.W) (g : C(↥Sᶜ, X)) (η : ∀ q, Path (g q) x) :
    (P.withMap S g η).Star w l ι α β where
  tri := K.tri
  injective_tri := K.injective_tri
  face_vertex := K.face_vertex
  exists_tri := K.exists_tri
  fst := K.fst
  snd := K.snd
  surjective_fst := K.surjective_fst
  surjective_snd := K.surjective_snd
  mid := K.mid
  injective_mid := K.injective_mid
  face_fst := K.face_fst
  face_snd := K.face_snd

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ} {P : ColouredCobordism M N}
  {a : Frame M} {b : Frame N} {d : P.Choice a b} {e : P.graph.Stratum} {κ β : Type}
  {half : κ → Fin P.graph.arcs × Bool} {gap : κ × Bool → β}

/-- **The signs of the triangles in front of a stratum**: those on the left sides of the halves of
arcs are positive. -/
theorem hasSigns_frontStar (hd : d.strips = .refl P.graph) (H : P.graph.IsAround e half gap)
    (hz : d.IsClear e true) (η : ∀ q, Path (d.map.1.1 q) x) :
    ((frontStar H hz).withMap P.graph.support d.map.1.1 η).HasSigns φ fun i => !i.2 := by
  intro T i c hc hq
  refine RibbonGraph.outgoing_sheetFace (Γ := P.graph) (g := d.map.1.1) (η := η) T
    (half i.1, !i.2) (d.rises (half i.1, !i.2)) e.isRight hc fun q => (hq q).trans ?_
  change d.strips.face d.rises _ q = _
  rw [hd]
  rfl

/-- **The signs of the triangles behind a stratum.** -/
theorem hasSigns_backStar (hd : d.strips = .refl P.graph) (H : P.graph.IsAround e half gap)
    (hz : d.IsClear e false) (η : ∀ q, Path (d.map.1.1 q) x) :
    ((backStar H hz).withMap P.graph.support d.map.1.1 η).HasSigns φ fun i => !i.2 := by
  intro T i c hc hq
  refine RibbonGraph.outgoing_sheetFace (Γ := P.graph) (g := d.map.1.1) (η := η) T
    (half i.1, !i.2) (d.rises (half i.1, !i.2)) e.isRight hc fun q => (hq q).trans ?_
  change d.strips.face d.rises _ q = _
  rw [hd]
  rfl

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end

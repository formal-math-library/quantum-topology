/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Outgoing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetSign

/-!
# The signs of the triangles on the sheets of a choice

Systems of tetrahedra outside the graph of a coloured cobordism leave it by the triangles of the
sheets on the left, looking from the ends of the arcs, and enter it by those on the right.  With all
triangles read backwards it is the other way round.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsOutgoing.backwards`: the sign of a triangle read backwards.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.isOutgoing_sheet`: the signs on the sheets.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open FurtherTheorems.GraphHQFT (backwards map_rev_succAbove)

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A triangle read backwards has the opposite sign.** -/
theorem IsOutgoing.backwards {i : P.Index} {b : Bool} (h : P.IsOutgoing φ i b) (hP : P.IsRegular) :
    (P.withTriangles fun i => GraphHQFT.backwards (P.face i)).IsOutgoing φ i !b := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP.isProper i
  intro S' e he hei
  have hu : ∀ j : Fin 4, DualModel.isUpper j.rev = !DualModel.isUpper j := by decide
  rw [← h S a ha hai]
  refine (outgoing_eq hP.backwards rfl (S.backwards hP) S' (a := (a.1, a.2.rev)) ?_ he
    fun q => ?_).symm.trans ?_
  · simp [System.backwards, ha]
  · refine Eq.trans ?_ (hei q).symm
    refine (congrArg (S.place ∘ S.system.cell a.1) (map_rev_succAbove a.2.rev q)).trans ?_
    rw [Fin.rev_rev]
    exact hai _
  · simp only [System.backwards, TetraSystem.outgoing, hu]
    cases S.system.positive a.1 <;> cases DualModel.isUpper a.2 <;> rfl

end FurtherTheorems.GraphHQFT.Region

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b)
  (hP : P.graph.IsTied) (ha : P.source.Fits a) (hb : P.target.Fits b) (c : P.graph.Flank × Bool)

include hP ha hb

/-- **The sign of a triangle on a sheet** is the side of the arc. -/
theorem isOutgoing_sheet : d.region.IsOutgoing T.fundamentalGroupEquiv (.inl c) c.1.2 :=
  d.nonempty_rimIsotopy.some.isOutgoing (i := .inl c) (d.straight.isRegular_region hP ha hb)
    fun U _ he h => RibbonGraph.outgoing_sheetFace U c.1 (d.rises c.1) c.2 he h

/-- The sign of a free face on a sheet. -/
theorem outgoing_sheet (U : d.region.System T.fundamentalGroupEquiv) {e : Fin U.system.card × Fin 4}
    (he : U.system.mate e = none) (h : ∀ q, U.place (faceMapping U.system e q) = d.sheet c q) :
    U.system.outgoing e = c.1.2 :=
  d.isOutgoing_sheet hP ha hb c U e he h

/-- The sign of a free face on a sheet read backwards. -/
theorem outgoing_backwards_sheet (U : (d.region.withTriangles fun i =>
      backwards (d.region.face i)).System T.fundamentalGroupEquiv)
    {e : Fin U.system.card × Fin 4} (he : U.system.mate e = none)
    (h : ∀ q, U.place (faceMapping U.system e q) = backwards (d.sheet c) q) :
    U.system.outgoing e = !c.1.2 :=
  (d.isOutgoing_sheet hP ha hb c).backwards (d.isRegular_region hP ha hb) U e he h

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end

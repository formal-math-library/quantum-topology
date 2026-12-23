/-
Some ribbons of a graph in a bordism with colours of their own.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.RibbonEnds
import Canon.Lemmas.RibbonGraph.ColouredPart

/-!
# Some ribbons of a graph in a bordism with colours of their own

Some ribbons of a ribbon graph in a bordism, with all coupons, are again a ribbon graph there, with
colours in any category.  It ends at the marked points where these ribbons end, if they have the
colours of the ribbons.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.partGraph`: the graph of some ribbons.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {E E' : ExtendedSurface} {W : BordismB E.surface E'.surface}
  {M : Set (MarkedPoint C E.surface)} {hM : M.Finite} {hM' : InjOn MarkedPoint.pt M}
  {N : Set (MarkedPoint C E'.surface)} {hN : N.Finite} {hN' : InjOn MarkedPoint.pt N}
  {M₁ : Set (MarkedPoint V E.surface)} {hM₁ : M₁.Finite} {hM₁' : InjOn MarkedPoint.pt M₁}
  {N₁ : Set (MarkedPoint V E'.surface)} {hN₁ : N₁.Finite} {hN₁' : InjOn MarkedPoint.pt N₁}

/-- **Some ribbons of a graph in a bordism**, with the colours `X` of the ribbons and `f` of the
coupons.  The marked points are those where these ribbons end, with their colours. -/
def partGraph (G : CobordismGraph (S := ⟨E, M, hM, hM'⟩) (S' := ⟨E', N, hN, hN'⟩) W)
    (K : G.diagram.Restriction) (X : Fin K.num → V)
    (f : ∀ c, K.graph.baseColour X c false ⟶ K.graph.baseColour X c true)
    (hin : ∀ p₁, p₁ ∈ M₁ ↔ ∃ p ∈ M, ∃ i, EndsAt G (K.ι i) W.inCollar false p ∧
      p₁ = ⟨p.pt, p.positive, p.vec, p.vec_ne_zero, X i⟩)
    (hout : ∀ p₁, p₁ ∈ N₁ ↔ ∃ p ∈ N, ∃ i, EndsAt G (K.ι i) W.outCollar true p ∧
      p₁ = ⟨p.pt, p.positive, p.vec, p.vec_ne_zero, X i⟩) :
    CobordismGraph (S := ⟨E, M₁, hM₁, hM₁'⟩) (S' := ⟨E', N₁, hN₁, hN₁'⟩) W where
  bottom := K.colouredFace X false
  top := K.colouredFace X true
  diagram := K.colouredDiagram X f
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := (inter_subset_inter_left _ (K.support_colouredDiagram_subset X f)).trans
    G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end := by
    rintro _ ⟨a, ha, i, e, hi, rfl⟩
    obtain ⟨p, hp, h, hpe⟩ := G.bottom_end a ha
    exact ⟨_, (hin _).2 ⟨p, hp, i, ⟨a, ha, e, hi, h, hpe⟩, rfl⟩, h, rfl, hpe.2⟩
  marks_bottom := by
    intro p₁ hp₁
    obtain ⟨p, -, i, ⟨a, ha, e, hi, h, hpe⟩, rfl⟩ := (hin _).1 hp₁
    exact ⟨_, ⟨a, ha, i, e, hi, rfl⟩, h, rfl, hpe.2⟩
  top_end := by
    rintro _ ⟨a, ha, i, e, hi, rfl⟩
    obtain ⟨p, hp, h, hpe⟩ := G.top_end a ha
    exact ⟨_, (hout _).2 ⟨p, hp, i, ⟨a, ha, e, hi, h, hpe⟩, rfl⟩, h, rfl, hpe.2⟩
  marks_top := by
    intro p₁ hp₁
    obtain ⟨p, -, i, ⟨a, ha, e, hi, h, hpe⟩, rfl⟩ := (hout _).1 hp₁
    exact ⟨_, ⟨a, ha, i, e, hi, rfl⟩, h, rfl, hpe.2⟩

end FurtherTheorems.GeneralisedOrbifolds

end

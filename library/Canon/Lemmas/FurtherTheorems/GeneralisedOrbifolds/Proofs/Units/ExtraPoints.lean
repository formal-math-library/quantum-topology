/-
Marked points of the unit colour begin and end at coupons that are not visible.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.Comparison
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.Stubs

/-!
# Marked points of the unit colour

In a strict model of a modular category marked points of the unit colour, and the coupons at which
they can begin and end, are not visible.  So what is visible of the cylinders that add such points
to a surface, or take them away, is an identity cylinder.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_visible_beginning`, `exists_visible_ending`: these
  cylinders.
* `FurtherTheorems.GeneralisedOrbifolds.isMappingCylinder_visible`: what is visible of a cylinder.
-/

open CategoryTheory DefectTQFT DefectTQFT.RT DGGPR MonoidalCategory Set
open DefectTQFT.RT.Recolour (mark surfaceWith)
open LatticeConjectures.Skein (mapFigure)
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue (HasPrimeUnit)
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {V : Type (v + 1)} [Category.{v} V] [MonoidalCategory V]

/-- What is left of vertical ribbons is vertical. -/
theorem eraseFigure_verticalFigure (S : DecoratedSurface V) {A : Set (MarkedPoint V S.surface)}
    (hA : A = {p ∈ S.marks | p.colour ≠ 𝟙_ V}) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (j : ℝ → S.surface.carrier → X) :
    eraseFigure (verticalFigure S j) = verticalFigure (eraseSurface S A hA) j := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (sep_empty _)
  · rintro ⟨⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩, hz⟩
    exact ⟨p, hA.ge ⟨hp, hz⟩, t, ht, a, ha, b, hb, c, rfl⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    exact ⟨⟨p, (hA.le hp).1, t, ht, a, ha, b, hb, c, rfl⟩, (hA.le hp).2⟩

variable {C : Type u} [Category.{v} C] {F : V ⥤ C} [MonoidalCategory C] [BraidedCategory V]
  [RigidCategory V] [IsStrict V] [HasPrimeUnit V] [BraidedCategory C] [RigidCategory C]
  [F.Braided]

/-- What is visible of a mapping cylinder is a mapping cylinder. -/
theorem isMappingCylinder_visible {S S' : DecoratedSurface (IsoGraph F)}
    {A : Set (MarkedPoint V S.surface)} {A' : Set (MarkedPoint V S'.surface)}
    (hA : A = visibleMarks S) (hA' : A' = visibleMarks S')
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier} {M : DecoratedCobordism S S'}
    (h : M.IsMappingCylinder f) :
    DecoratedCobordism.IsMappingCylinder (S := eraseSurface (surfaceWith IsoGraph.fst S _ rfl) A hA)
      (S' := eraseSurface (surfaceWith IsoGraph.fst S' _ rfl) A' hA') f (visible M hA hA') := by
  obtain ⟨ψ, hψ, hfig, hw⟩ := Recolour.isMappingCylinder isStrictOnObjects_fst (hA := rfl)
    (hB := rfl) h
  exact ⟨ψ, hψ, (figure_eraseGraph hA hA' _).trans
    ((congrArg eraseFigure hfig).trans (eraseFigure_verticalFigure _ hA' _)), hw⟩

omit [IsStrict V] in
/-- A marked point of the unit colour can begin or end at a coupon that is not visible. -/
theorem exists_unit_arrow {R : BordismB.ClosedOrientedManifold 2} (p : MarkedPoint (IsoGraph F) R)
    (h : p.colour = 𝟙_ (IsoGraph F)) :
    (∃ e : 𝟙_ (IsoGraph F) ⟶ markObj p,
      Arrow.mk (IsoGraph.fst.map e) = Arrow.mk (𝟙 (𝟙_ V))) ∧
    ∃ e : markObj p ⟶ 𝟙_ (IsoGraph F), Arrow.mk (IsoGraph.fst.map e) = Arrow.mk (𝟙 (𝟙_ V)) := by
  have key : ∀ X : IsoGraph F, X.left = 𝟙_ V → (∃ e : 𝟙_ (IsoGraph F) ⟶ X,
      Arrow.mk (IsoGraph.fst.map e) = Arrow.mk (𝟙 (𝟙_ V))) ∧
        ∃ e : X ⟶ 𝟙_ (IsoGraph F), Arrow.mk (IsoGraph.fst.map e) = Arrow.mk (𝟙 (𝟙_ V)) := by
    rintro ⟨X, Y, e⟩ (rfl : X = 𝟙_ V)
    exact ⟨⟨𝟙 (𝟙_ V), rfl⟩, ⟨𝟙 (𝟙_ V), rfl⟩⟩
  have hl : p.colour.left = 𝟙_ V := congrArg IsoGraph.left h
  refine key _ ?_
  unfold markObj
  split_ifs
  exacts [hl, HasPrimeUnit.dual_eq_unit_iff.2 hl]

variable (S : DecoratedSurface (IsoGraph F)) {A : Set (MarkedPoint (IsoGraph F) S.surface)}
  (hA : A ⊆ S.marks) (h1 : ∀ p ∈ S.marks \ A, p.colour = 𝟙_ (IsoGraph F))

include h1

omit [RigidCategory V] [IsStrict V] [HasPrimeUnit V] [RigidCategory C] in
/-- The points of the unit colour are not visible. -/
theorem visibleMarks_part : visibleMarks S = visibleMarks (partSurface S A hA) := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩
    by_cases hpA : p ∈ A
    · exact ⟨⟨p, hpA, rfl⟩, hz⟩
    · exact absurd (congrArg IsoGraph.left (h1 p ⟨hp, hpA⟩)) hz
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩
    exact ⟨⟨p, hA hp, rfl⟩, hz⟩

omit [RigidCategory V] [IsStrict V] [HasPrimeUnit V] [RigidCategory C] in
/-- If besides the vertical ribbons over `A` nothing is visible in a cylinder, then what is
visible is vertical. -/
theorem eraseFigure_cylinder {T : BordismFigure (IsoGraph F) (BordismB.cylinder S.surface).carrier}
    (hE : ∃ E, T.1 = (verticalFigure (partSurface S A hA) (CGP.cylinderPoint S.surface)).1 ∪ E ∧
      ∀ z ∈ E, ∃ p ∈ S.marks \ A, z.2.2.2 = p.colour)
    (hw : ∀ w ∈ T.2, IsoGraph.fst.mapArrow.obj w.2 = Arrow.mk (𝟙 (𝟙_ V))) :
    eraseFigure (mapFigure IsoGraph.fst T) =
      verticalFigure (eraseSurface (surfaceWith IsoGraph.fst S _ rfl) (visibleMarks S) rfl)
        (CGP.cylinderPoint S.surface) := by
  obtain ⟨E, hE, hE1⟩ := hE
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    rcases hE.subset hy with ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩ | hy
    · exact ⟨mark IsoGraph.fst p, ⟨⟨p, hA hp, rfl⟩, hz⟩, t, ht, a, ha, b, hb, c, rfl⟩
    · obtain ⟨p, hp, e⟩ := hE1 y hy
      exact absurd (congrArg IsoGraph.left (e.trans (h1 p hp))) hz
  · rintro ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨⟨p, hp, rfl⟩, hz⟩ := (visibleMarks_part S hA h1).subset hq
    exact ⟨⟨_, hE.ge (Or.inl ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩), rfl⟩, hz⟩
  · rintro _ ⟨⟨w, hw', rfl⟩, h⟩
    exact h (hw w hw')

/-- **New points of the unit colour** begin at coupons that are not visible. -/
theorem exists_visible_beginning : ∃ U : DecoratedCobordism (partSurface S A hA) S,
    DecoratedCobordism.IsMappingCylinder
      (S := eraseSurface (surfaceWith IsoGraph.fst S _ rfl) (visibleMarks S) rfl)
      (S' := eraseSurface (surfaceWith IsoGraph.fst S _ rfl) (visibleMarks S) rfl)
      (Diffeomorph.refl _ S.surface.carrier _)
      (visible U (visibleMarks_part S hA h1) rfl) := by
  choose e he using fun p hp => (exists_unit_arrow p (h1 p hp)).1
  obtain ⟨G, hE, hw⟩ := exists_beginning S hA e
  refine ⟨⟨BordismB.cylinder S.surface, G, 0⟩, BordismB.cylinderDiffeomorph S.surface,
    CGP.isCylinderMap_cylinder S.surface, (figure_visible _ _ _).trans
      (eraseFigure_cylinder S hA h1 hE fun w h => ?_), rfl⟩
  obtain ⟨p, hp, e⟩ := hw w h
  exact (congrArg IsoGraph.fst.mapArrow.obj e).trans (he p hp)

/-- **Points of the unit colour** end at coupons that are not visible. -/
theorem exists_visible_ending : ∃ U : DecoratedCobordism S (partSurface S A hA),
    DecoratedCobordism.IsMappingCylinder
      (S := eraseSurface (surfaceWith IsoGraph.fst S _ rfl) (visibleMarks S) rfl)
      (S' := eraseSurface (surfaceWith IsoGraph.fst S _ rfl) (visibleMarks S) rfl)
      (Diffeomorph.refl _ S.surface.carrier _)
      (visible U rfl (visibleMarks_part S hA h1)) := by
  choose e he using fun p hp => (exists_unit_arrow p (h1 p hp)).2
  obtain ⟨G, hE, hw⟩ := exists_ending S hA e
  refine ⟨⟨BordismB.cylinder S.surface, G, 0⟩, BordismB.cylinderDiffeomorph S.surface,
    CGP.isCylinderMap_cylinder S.surface, (figure_visible _ _ _).trans
      (eraseFigure_cylinder S hA h1 hE fun w h => ?_), rfl⟩
  obtain ⟨p, hp, e⟩ := hw w h
  exact (congrArg IsoGraph.fst.mapArrow.obj e).trans (he p hp)

end FurtherTheorems.GeneralisedOrbifolds

end

import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.CospanApexLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CospanLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents

/-!
# Components glued over a square

Let a square of functors of shapes over a square `S` be given, with values `Y`, `X`, `U`, `W`.
A component `z` of `Y` at the end of `S` is glued from a component `x` of `W` at the apex when
`x` extends to the whole square, its restrictions to the two legs lift to `X` and `U`, and the
ends of the lifts, with the paths between them, are those of `z`.

## Main definitions

* `LanglandsSpectral.IsGluedFrom`: the relation.

## Main results

* `LanglandsSpectral.exists_isGluedFrom`, `LanglandsSpectral.IsGluedFrom.unique`;
* `LanglandsSpectral.IsGluedFrom.map`, `LanglandsSpectral.IsGluedFrom.of_map`: along maps of
  squares of functors.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat
open HigherCat (hoPullback IsWeakEquivalence)

noncomputable section

namespace LanglandsSpectral

/-- The square, as a shape over itself. -/
abbrev wholeShape : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) :=
  Over.mk (𝟙 _)

/-- The apex of the square. -/
abbrev apexShape : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) :=
  Over.mk (SSet.const (X := Δ[0]) squareApex)

/-- The left leg of the square. -/
abbrev leftShape : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) :=
  Over.mk (SSet.leftLeg.{u + 1}.ι ≫ cospanShape)

/-- The right leg of the square. -/
abbrev rightShape : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) :=
  Over.mk (SSet.rightLeg.{u + 1}.ι ≫ cospanShape)

/-- The end of the square. -/
abbrev endShape : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) :=
  Over.mk (SSet.const (X := Δ[0]) (cospanShape.app (op ⦋0⦌)
    (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))))

/-- A shape in the square. -/
abbrev toWholeShape
    (j : Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1})) :
    j ⟶ wholeShape :=
  Over.homMk j.hom (Category.comp_id _)

/-- The end, in the left leg. -/
abbrev endToLeft : endShape.{u} ⟶ leftShape :=
  Over.homMk (SSet.const leftEnd) (SSet.const_comp _ _)

/-- The end, in the right leg. -/
abbrev endToRight : endShape.{u} ⟶ rightShape :=
  Over.homMk (SSet.const rightEnd) (SSet.const_comp _ _)

/-- The glued corner of a square. -/
abbrev gluedCorner : WithInitial WalkingCospan :=
  WithInitial.star

/-- The first part of a square. -/
abbrev leftCorner : WithInitial WalkingCospan :=
  WithInitial.incl.obj WalkingCospan.left

/-- The second part of a square. -/
abbrev rightCorner : WithInitial WalkingCospan :=
  WithInitial.incl.obj WalkingCospan.right

/-- The overlap of a square. -/
abbrev overlapCorner : WithInitial WalkingCospan :=
  WithInitial.incl.obj WalkingCospan.one

section Relation

variable (G : WithInitial WalkingCospan ⥤
  (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ ⥤ SSet.{u + 1})


/-- The first map to `W` at the end. -/
abbrev leftToEnd : (G.obj leftCorner).obj (op endShape) ⟶ (G.obj overlapCorner).obj (op endShape) :=
  (G.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app (op endShape)

/-- The second map to `W` at the end. -/
abbrev rightToEnd : (G.obj rightCorner).obj (op endShape) ⟶
    (G.obj overlapCorner).obj (op endShape) :=
  (G.map (WithInitial.incl.map WalkingCospan.Hom.inr)).app (op endShape)

/-- Pairs of values of `W` on the legs, with a path at the end. -/
abbrev legValues : SSet.{u + 1} :=
  hoPullback ((G.obj overlapCorner).map endToLeft.op) ((G.obj overlapCorner).map endToRight.op)

/-- Values of `X` and `U` on the legs, with a path in `W` at the end. -/
abbrev liftedValues : SSet.{u + 1} :=
  hoPullback ((G.obj leftCorner).map endToLeft.op ≫ leftToEnd G)
    ((G.obj rightCorner).map endToRight.op ≫ rightToEnd G)

/-- Values of `X` and `U` at the end, with a path in `W`. -/
abbrev endValues : SSet.{u + 1} :=
  hoPullback (leftToEnd G) (rightToEnd G)

/-- The legs of a value of `W` on the square. -/
def squareLegs : (G.obj overlapCorner).obj (op wholeShape) ⟶ legValues G :=
  hoPullback.lift (a := (G.obj overlapCorner).map (toWholeShape leftShape).op)
    (b := (G.obj overlapCorner).map (toWholeShape rightShape).op) (by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      exact congrArg (fun f => (G.obj _).map f.op) (Over.OverMorphism.ext
        ((Category.comp_id _).symm.trans (((endToLeft ≫ toWholeShape leftShape).w).trans
          ((endToRight ≫ toWholeShape rightShape).w.symm.trans (Category.comp_id _))))))

/-- The images of lifted values on the legs. -/
def liftedToLegs : liftedValues G ⟶ legValues G :=
  hoPullback.map ((G.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app (op leftShape))
    ((G.map (WithInitial.incl.map WalkingCospan.Hom.inr)).app (op rightShape)) (𝟙 _)
    ((Category.comp_id _).trans (NatTrans.naturality _ _))
    ((Category.comp_id _).trans (NatTrans.naturality _ _))

/-- The ends of lifted values. -/
def liftedToEnds : liftedValues G ⟶ endValues G :=
  hoPullback.map ((G.obj leftCorner).map endToLeft.op) ((G.obj rightCorner).map endToRight.op) (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)

/-- A value of `Y` at the end, by its images. -/
def endLift : (G.obj gluedCorner).obj (op endShape) ⟶ endValues G :=
  hoPullback.lift (a := (G.map (WithInitial.homTo WalkingCospan.left)).app (op endShape))
    (b := (G.map (WithInitial.homTo WalkingCospan.right)).app (op endShape)) (by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← G.map_comp, ← G.map_comp]
      exact congrArg (fun f => (G.map f).app _) (WithInitial.starInitial.hom_ext _ _))

/-- `z` is glued from `x`: `x` extends to the square, and lifts of its legs end as `z` does. -/
def IsGluedFrom (x : SSet.π₀ ((G.obj overlapCorner).obj (op apexShape)))
    (z : SSet.π₀ ((G.obj gluedCorner).obj (op endShape))) : Prop :=
  ∃ (s : SSet.π₀ ((G.obj overlapCorner).obj (op wholeShape))) (w : SSet.π₀ (liftedValues G)),
    SSet.mapπ₀ ((G.obj overlapCorner).map (toWholeShape apexShape).op) s = x ∧
      SSet.mapπ₀ (liftedToLegs G) w = SSet.mapπ₀ (squareLegs G) s ∧
      SSet.mapπ₀ (liftedToEnds G) w = SSet.mapπ₀ (endLift G) z

variable {G}

/-- Every component at the apex is glued into one at the end. -/
theorem exists_isGluedFrom
    (hapex : Function.Surjective
      (SSet.mapπ₀ ((G.obj overlapCorner).map (toWholeShape apexShape).op)))
    (hlegs : Function.Surjective (SSet.mapπ₀ (liftedToLegs G)))
    (hend : Function.Surjective (SSet.mapπ₀ (endLift G)))
    (x : SSet.π₀ ((G.obj overlapCorner).obj (op apexShape))) : ∃ z, IsGluedFrom G x z := by
  obtain ⟨s, hs⟩ := hapex x
  obtain ⟨w, hw⟩ := hlegs (SSet.mapπ₀ (squareLegs G) s)
  obtain ⟨z, hz⟩ := hend (SSet.mapπ₀ (liftedToEnds G) w)
  exact ⟨z, s, w, hs, hw, hz.symm⟩

/-- What is glued from a component is unique. -/
theorem IsGluedFrom.unique
    (hapex : Function.Injective
      (SSet.mapπ₀ ((G.obj overlapCorner).map (toWholeShape apexShape).op)))
    (hlegs : Function.Injective (SSet.mapπ₀ (liftedToLegs G)))
    (hend : Function.Injective (SSet.mapπ₀ (endLift G)))
    {x : SSet.π₀ ((G.obj overlapCorner).obj (op apexShape))}
    {z z' : SSet.π₀ ((G.obj gluedCorner).obj (op endShape))}
    (h : IsGluedFrom G x z) (h' : IsGluedFrom G x z') : z = z' := by
  obtain ⟨s, w, hs, hw, hz⟩ := h
  obtain ⟨s', w', hs', hw', hz'⟩ := h'
  obtain rfl := hapex (hs.trans hs'.symm)
  obtain rfl := hlegs (hw.trans hw'.symm)
  exact hend (hz.symm.trans hz')

variable {G' : WithInitial WalkingCospan ⥤
  (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ ⥤ SSet.{u + 1}}
  (τ : G ⟶ G')

/-- The map of lifted values. -/
def liftedValuesMap : liftedValues G ⟶ liftedValues G' :=
  hoPullback.map ((τ.app leftCorner).app (op leftShape)) ((τ.app rightCorner).app (op rightShape))
    ((τ.app overlapCorner).app (op endShape))
    (by rw [Category.assoc, ← NatTrans.comp_app, τ.naturality, NatTrans.comp_app,
      NatTrans.naturality_assoc])
    (by rw [Category.assoc, ← NatTrans.comp_app, τ.naturality, NatTrans.comp_app,
      NatTrans.naturality_assoc])

/-- The map of leg values. -/
def legValuesMap : legValues G ⟶ legValues G' :=
  hoPullback.map ((τ.app overlapCorner).app (op leftShape))
    ((τ.app overlapCorner).app (op rightShape))
    ((τ.app overlapCorner).app (op endShape)) ((τ.app _).naturality _) ((τ.app _).naturality _)

/-- The map of end values. -/
def endValuesMap : endValues G ⟶ endValues G' :=
  hoPullback.map ((τ.app leftCorner).app (op endShape)) ((τ.app rightCorner).app (op endShape))
    ((τ.app overlapCorner).app (op endShape))
    (by rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app])

/-- Lifted values go to legs naturally. -/
theorem liftedToLegs_naturality :
    liftedToLegs G ≫ legValuesMap τ = liftedValuesMap τ ≫ liftedToLegs G' := by
  simp only [liftedToLegs, legValuesMap, liftedValuesMap, hoPullback.map_comp]
  congr 1
  · rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app]
  · rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app]

/-- Lifted values go to ends naturally. -/
theorem liftedToEnds_naturality :
    liftedToEnds G ≫ endValuesMap τ = liftedValuesMap τ ≫ liftedToEnds G' := by
  simp only [liftedToEnds, endValuesMap, liftedValuesMap, hoPullback.map_comp]
  congr 1
  · exact (τ.app _).naturality _
  · exact (τ.app _).naturality _

/-- Squares go to legs naturally. -/
theorem squareLegs_naturality :
    squareLegs G ≫ legValuesMap τ = (τ.app overlapCorner).app (op wholeShape) ≫ squareLegs G' := by
  simp only [squareLegs, legValuesMap, hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ ((τ.app _).naturality _) ((τ.app _).naturality _)

/-- Values go to ends naturally. -/
theorem endLift_naturality :
    endLift G ≫ endValuesMap τ = (τ.app gluedCorner).app (op endShape) ≫ endLift G' := by
  simp only [endLift, endValuesMap, hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_ <;>
    rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app]

/-- A square of maps, on components. -/
theorem mapπ₀_square {A B C D : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ D} {f' : A ⟶ C} {g' : C ⟶ D}
    (h : f ≫ g = f' ≫ g') (a : SSet.π₀ A) :
    SSet.mapπ₀ g (SSet.mapπ₀ f a) = SSet.mapπ₀ g' (SSet.mapπ₀ f' a) := by
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, h]

/-- **Gluing is natural.** -/
theorem IsGluedFrom.map {x : SSet.π₀ ((G.obj overlapCorner).obj (op apexShape))}
    {z : SSet.π₀ ((G.obj gluedCorner).obj (op endShape))} (h : IsGluedFrom G x z) :
    IsGluedFrom G' (SSet.mapπ₀ ((τ.app overlapCorner).app (op apexShape)) x)
      (SSet.mapπ₀ ((τ.app gluedCorner).app (op endShape)) z) := by
  obtain ⟨s, w, hs, hw, hz⟩ := h
  refine ⟨SSet.mapπ₀ ((τ.app overlapCorner).app (op wholeShape)) s,
    SSet.mapπ₀ (liftedValuesMap τ) w, ?_, ?_, ?_⟩
  · rw [← hs]
    exact mapπ₀_square ((τ.app overlapCorner).naturality _).symm s
  · rw [← mapπ₀_square (liftedToLegs_naturality τ) w, hw, mapπ₀_square (squareLegs_naturality τ) s]
  · rw [← mapπ₀_square (liftedToEnds_naturality τ) w, hz, mapπ₀_square (endLift_naturality τ) z]

/-- **Gluing is reflected by weak equivalences.** -/
theorem IsGluedFrom.of_map (hτ : ∀ c j, IsWeakEquivalence ((τ.app c).app j))
    (hG : ∀ c j, SSet.KanComplex ((G.obj c).obj j))
    (hG' : ∀ c j, SSet.KanComplex ((G'.obj c).obj j))
    {x : SSet.π₀ ((G.obj overlapCorner).obj (op apexShape))}
    {z : SSet.π₀ ((G.obj gluedCorner).obj (op endShape))}
    (h : IsGluedFrom G' (SSet.mapπ₀ ((τ.app overlapCorner).app (op apexShape)) x)
      (SSet.mapπ₀ ((τ.app gluedCorner).app (op endShape)) z)) :
    IsGluedFrom G x z := by
  obtain ⟨s, w, hs, hw, hz⟩ := h
  have hlift : IsWeakEquivalence (liftedValuesMap τ) := by
    refine HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hτ _ _) (hτ _ _)
      (hτ _ _) _ _
  have hleg : IsWeakEquivalence (legValuesMap τ) := by
    refine HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hτ _ _) (hτ _ _)
      (hτ _ _) _ _
  have hend : IsWeakEquivalence (endValuesMap τ) := by
    refine HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hτ _ _) (hτ _ _)
      (hτ _ _) _ _
  obtain ⟨s, rfl⟩ := (hτ _ _).bijective_mapπ₀.2 s
  obtain ⟨w, rfl⟩ := hlift.bijective_mapπ₀.2 w
  refine ⟨s, w, (hτ _ _).bijective_mapπ₀.1 ?_, hleg.bijective_mapπ₀.1 ?_,
    hend.bijective_mapπ₀.1 ?_⟩
  · rw [← hs]
    exact mapπ₀_square ((τ.app overlapCorner).naturality _) s
  · rw [mapπ₀_square (liftedToLegs_naturality τ) w, hw, mapπ₀_square (squareLegs_naturality τ) s]
  · rw [mapπ₀_square (liftedToEnds_naturality τ) w, hz, mapπ₀_square (endLift_naturality τ) z]

end Relation

end LanglandsSpectral

end

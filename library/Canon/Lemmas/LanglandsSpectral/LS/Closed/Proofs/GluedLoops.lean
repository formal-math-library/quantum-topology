import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.MapOverGluing
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.SectionsAt
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreProductComponents

/-!
# Glued components and loops at the end

For a square of left fibrations with sections at two of its corners, a component at the apex
that restricts on the legs to a loop at the end is glued into the boundary of that loop.

## Main definitions

* `LanglandsSpectral.squareLegsAtEnd`.

## Main results

* `LanglandsSpectral.IsGluedFrom.lift_eq_gluingBoundary`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory
open HigherCat (hoPullback IsWeakEquivalence)
open SSet (leftFibrations overFibreMap mapπ₀)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u + 1}}
  {δ : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶ B}
  {b : B _⦋0⦌}

/-- The values of a point at its unique vertex. -/
theorem const_app_point {S : SSet.{u}} (v : S _⦋0⦌) (w : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (SSet.const (X := Δ[0]) v).app _ w = v := by
  simp

/-- The only vertex of a point is left anodyne. -/
theorem leftAnodyne_const_point (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ Δ[0]) := by
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const v) (𝟙 _)]
  exact MorphismProperty.id_mem _ _

/-- The left leg ends at the end. -/
theorem leftShape_app_leftEnd {ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hve : (endShape.{u}.hom ≫ δ).app _ ve = b) : (leftShape.{u}.hom ≫ δ).app _ leftEnd = b :=
  ((congrArg ((leftShape.{u}.hom ≫ δ).app (op ⦋0⦌)) (const_app_point leftEnd ve).symm).trans
    (congrArg (fun m => m.app (op ⦋0⦌) ve) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ δ) (Over.w endToLeft.{u}))))).trans hve

/-- The right leg ends at the end. -/
theorem rightShape_app_rightEnd {ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hve : (endShape.{u}.hom ≫ δ).app _ ve = b) : (rightShape.{u}.hom ≫ δ).app _ rightEnd = b :=
  ((congrArg ((rightShape.{u}.hom ≫ δ).app (op ⦋0⦌)) (const_app_point rightEnd ve).symm).trans
    (congrArg (fun m => m.app (op ⦋0⦌) ve) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ δ) (Over.w endToRight.{u}))))).trans hve

/-- The restrictions to the legs of a map over the square, in the fibre at the end. -/
def squareLegsAtEnd (W : Over B) {ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hve : (endShape.{u}.hom ≫ δ).app _ ve = b) :
    mapOver (wholeShape.{u}.hom ≫ δ) W.hom ⟶
      hoPullback (mapOver.evalTo W.hom (leftShape_app_leftEnd hve))
        (mapOver.evalTo W.hom (rightShape_app_rightEnd hve)) :=
  hoPullback.lift
    (a := mapOver.precomp (toWholeShape leftShape.{u}).left
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) (Over.w (toWholeShape leftShape.{u}))))
      W.hom)
    (b := mapOver.precomp (toWholeShape rightShape.{u}).left
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) (Over.w (toWholeShape rightShape.{u}))))
      W.hom)
    (by
      refine (mapOver.precomp_evalTo W.hom _ _ rfl ?_ _).trans ?_
      · exact leftShape_app_leftEnd hve
      · refine Eq.symm ?_
        exact mapOver.precomp_evalTo W.hom _ _ rfl _ _)

variable {D X U W : Over B} {a : D ⟶ X} {c : D ⟶ U} {f : X ⟶ W} {g : U ⟶ W}
  {tX : Over.mk (𝟙 B) ⟶ X} {tU : Over.mk (𝟙 B) ⟶ U} {tW : Over.mk (𝟙 B) ⟶ W}

/-- **A component whose legs are a loop at the end is glued into the boundary of the loop.** -/
theorem IsGluedFrom.lift_eq_gluingBoundary {h : a ≫ f = c ≫ g}
    {x : SSet.π₀ (((gluingSquare h ⋙ squareSpaces δ).obj overlapCorner).obj (op apexShape))}
    {z : SSet.π₀ (((gluingSquare h ⋙ squareSpaces δ).obj gluedCorner).obj (op endShape))}
    (hz : IsGluedFrom (gluingSquare h ⋙ squareSpaces δ) x z)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hW : leftFibrations W.hom)
    (hinj : Function.Injective (mapπ₀ (liftedToLegs (gluingSquare h ⋙ squareSpaces δ))))
    (hf : tX ≫ f = tW) (hg : tU ≫ g = tW) {ba : B _⦋0⦌}
    {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌} (hva : (apexShape.{u}.hom ≫ δ).app _ va = ba)
    (hapex : (wholeShape.{u}.hom ≫ δ).app _ squareApex = ba)
    (hve : (endShape.{u}.hom ≫ δ).app _ ve = b)
    (l : SSet.π₀ (pullback (pathFibreProduct tW tW).hom (SSet.const (X := Δ[0]) b)))
    (hl : ∀ s : SSet.π₀ (mapOver (wholeShape.{u}.hom ≫ δ) W.hom),
      mapπ₀ (mapOver.evalTo W.hom hapex) s = mapπ₀ (mapOver.evalTo W.hom hva) x →
        mapπ₀ (squareLegsAtEnd W hve) s =
          mapπ₀ (loopsAtEnd (leftShape_app_leftEnd hve) (rightShape_app_rightEnd hve) tW) l) :
    mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) b) (mapπ₀ (mapOver.evalTo D.hom hve) z) =
      mapπ₀ (overFibreMap (gluingBoundary hf hg) b) l := by
  have hel := leftShape_app_leftEnd hve
  have her := rightShape_app_rightEnd hve
  let G := gluingSquare h ⋙ squareSpaces δ
  have el : ∀ Z : Over B, mapOver.precomp endToLeft.{u}.left
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) (Over.w endToLeft.{u}))) Z.hom ≫
        mapOver.evalTo Z.hom hve = mapOver.evalTo Z.hom hel := fun Z =>
    mapOver.precomp_evalTo Z.hom _ _ (const_app_point leftEnd ve) hel hve
  have er : ∀ Z : Over B, mapOver.precomp endToRight.{u}.left
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) (Over.w endToRight.{u}))) Z.hom ≫
        mapOver.evalTo Z.hom hve = mapOver.evalTo Z.hom her := fun Z =>
    mapOver.precomp_evalTo Z.hom _ _ (const_app_point rightEnd ve) her hve
  -- values on the legs and at the end, in the fibres at the end
  let evLegs : legValues G ⟶ hoPullback (mapOver.evalTo W.hom hel) (mapOver.evalTo W.hom her) :=
    hoPullback.map (𝟙 _) (𝟙 _) (mapOver.evalTo W.hom hve)
      ((el W).trans (Category.id_comp _).symm) ((er W).trans (Category.id_comp _).symm)
  let evLifted : liftedValues G ⟶ hoPullback (mapOver.evalTo X.hom hel ≫ overFibreMap f b)
      (mapOver.evalTo U.hom her ≫ overFibreMap g b) :=
    hoPullback.map (𝟙 _) (𝟙 _) (mapOver.evalTo W.hom hve)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (mapOver.postcomp_evalTo X.hom f.left (Over.w f) hve)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (el X))))).trans
        (Category.id_comp _).symm)
      (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (mapOver.postcomp_evalTo U.hom g.left (Over.w g) hve)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (er U))))).trans
        (Category.id_comp _).symm)
  let evEnds : endValues G ⟶ hoPullback (overFibreMap f b) (overFibreMap g b) :=
    hoPullback.map (mapOver.evalTo X.hom hve) (mapOver.evalTo U.hom hve)
      (mapOver.evalTo W.hom hve) (mapOver.postcomp_evalTo X.hom f.left (Over.w f) hve)
      (mapOver.postcomp_evalTo U.hom g.left (Over.w g) hve)
  let toLegs : hoPullback (mapOver.evalTo X.hom hel ≫ overFibreMap f b)
      (mapOver.evalTo U.hom her ≫ overFibreMap g b) ⟶
      hoPullback (mapOver.evalTo W.hom hel) (mapOver.evalTo W.hom her) :=
    hoPullback.map (mapOver.postcomp _ f.left (Over.w f)) (mapOver.postcomp _ g.left (Over.w g))
      (𝟙 _) ((Category.comp_id _).trans (mapOver.postcomp_evalTo X.hom f.left (Over.w f) hel).symm)
      ((Category.comp_id _).trans (mapOver.postcomp_evalTo U.hom g.left (Over.w g) her).symm)
  let toEnds : hoPullback (mapOver.evalTo X.hom hel ≫ overFibreMap f b)
      (mapOver.evalTo U.hom her ≫ overFibreMap g b) ⟶
      hoPullback (overFibreMap f b) (overFibreMap g b) :=
    hoPullback.map (mapOver.evalTo X.hom hel) (mapOver.evalTo U.hom her) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)
  have hmap : ∀ {P Q R P' Q' R' : SSet.{u + 1}} {p : P ⟶ R} {q : Q ⟶ R} {p' : P' ⟶ R'}
      {q' : Q' ⟶ R'} {α α' : P ⟶ P'} {β β' : Q ⟶ Q'} {γ γ' : R ⟶ R'} (e₁ : p ≫ γ = α ≫ p')
      (e₂ : q ≫ γ = β ≫ q') (e₁' : p ≫ γ' = α' ≫ p') (e₂' : q ≫ γ' = β' ≫ q'),
      α = α' → β = β' → γ = γ' →
        hoPullback.map α β γ e₁ e₂ = hoPullback.map α' β' γ' e₁' e₂' := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  have eLegs : liftedToLegs G ≫ evLegs = evLifted ≫ toLegs :=
    (hoPullback.map_comp ..).trans ((hmap _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (hoPullback.map_comp ..).symm)
  have eEnds : liftedToEnds G ≫ evEnds = evLifted ≫ toEnds :=
    (hoPullback.map_comp ..).trans ((hmap _ _ _ _
      ((el X).trans (Category.id_comp _).symm) ((er U).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (hoPullback.map_comp ..).symm)
  have eSquare : squareLegs G ≫ evLegs = squareLegsAtEnd W hve :=
    (hoPullback.lift_map ..).trans
      (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _))
  have eLift : endLift G ≫ evEnds = mapOver.evalTo D.hom hve ≫
      overFibreMap (pathFibreProduct.lift a c h) b ≫
        pathFibreProduct.toFibreHoPullback f g b :=
    (hoPullback.lift_map ..).trans (((congrArg (mapOver.evalTo D.hom hve ≫ ·)
      (pathFibreProduct.toFibreHoPullback_lift a c h b)).trans
        ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _
          (mapOver.postcomp_evalTo D.hom a.left (Over.w a) hve).symm
          (mapOver.postcomp_evalTo D.hom c.left (Over.w c) hve).symm))).symm)
  -- the loop, as lifted values
  let Ψ : pullback (pathFibreProduct tW tW).hom (SSet.const (X := Δ[0]) b) ⟶
      hoPullback (mapOver.evalTo X.hom hel ≫ overFibreMap f b)
        (mapOver.evalTo U.hom her ≫ overFibreMap g b) :=
    pathFibreProduct.toFibreHoPullback tW tW b ≫
      hoPullback.map (sectionMapOver _ tX _) (sectionMapOver _ tU _) (𝟙 _)
        (((Category.comp_id _).trans (by
          rw [← pathFibreProduct.overFibreMap_comp_eq, hf])).trans
            ((congrArg (· ≫ overFibreMap f b) (sectionMapOver_evalTo tX hel)).symm.trans
              (Category.assoc _ _ _)))
        (((Category.comp_id _).trans (by
          rw [← pathFibreProduct.overFibreMap_comp_eq, hg])).trans
            ((congrArg (· ≫ overFibreMap g b) (sectionMapOver_evalTo tU her)).symm.trans
              (Category.assoc _ _ _)))
  have hΨlegs : Ψ ≫ toLegs = loopsAtEnd hel her tW :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((hoPullback.map_comp ..).trans
      (hmap _ _ _ _ (sectionMapOver_postcomp tX _ f hf) (sectionMapOver_postcomp tU _ g hg)
        (Category.comp_id _))))
  have hΨends : Ψ ≫ toEnds =
      overFibreMap (gluingBoundary hf hg) b ≫ pathFibreProduct.toFibreHoPullback f g b :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((hoPullback.map_comp ..).trans
      (hmap _ _ _ _ (sectionMapOver_evalTo tX hel) (sectionMapOver_evalTo tU her)
        ((Category.comp_id _).trans (pullbackFibreMap_id_left W b).symm))))).trans
      (pathFibreProduct.toFibreHoPullback_map _
        (pathFibreProduct.mapTerms_fst tX tU (𝟙 W) _ _) (pathFibreProduct.mapTerms_snd ..)
        (pathFibreProduct.mapTerms_homotopy ..) ((Category.comp_id tW).trans hf.symm)
        ((Category.comp_id tW).trans hg.symm) b).symm
  -- kan complexes
  have : ∀ j, SSet.KanComplex ((G.obj leftCorner).obj j) := kanComplex_squareSpaces δ hX
  have : ∀ j, SSet.KanComplex ((G.obj rightCorner).obj j) := kanComplex_squareSpaces δ hU
  have : ∀ j, SSet.KanComplex ((G.obj overlapCorner).obj j) := kanComplex_squareSpaces δ hW
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW b
  have := hW.kanComplex_mapOver (leftShape.{u}.hom ≫ δ)
  have := hW.kanComplex_mapOver (rightShape.{u}.hom ≫ δ)
  have := hX.kanComplex_mapOver (leftShape.{u}.hom ≫ δ)
  have := hU.kanComplex_mapOver (rightShape.{u}.hom ≫ δ)
  have := hW.kanComplex_mapOver (endShape.{u}.hom ≫ δ)
  have hend := mapOver.isWeakEquivalence_evalTo hW hve (leftAnodyne_const_point ve)
  have hLifted : IsWeakEquivalence evLifted :=
    HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) hend _ _
  have hLegs : IsWeakEquivalence evLegs :=
    HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) hend _ _
  obtain ⟨s, w, hs, hw, hwz⟩ := hz
  have hs' : mapπ₀ (mapOver.evalTo W.hom hapex) s = mapπ₀ (mapOver.evalTo W.hom hva) x := by
    refine Eq.trans ?_ (congrArg (mapπ₀ (mapOver.evalTo W.hom hva)) hs)
    refine Eq.trans ?_ (SSet.mapπ₀_comp_apply _ _ s)
    exact congrArg (fun m => mapπ₀ m s)
      (mapOver.precomp_evalTo W.hom (p' := apexShape.{u}.hom ≫ δ) _
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ δ) (Category.comp_id _)))
        (const_app_point squareApex va) hapex hva).symm
  obtain ⟨w₁, hw₁⟩ := hLifted.bijective_mapπ₀.2 (mapπ₀ Ψ l)
  obtain rfl : w₁ = w := by
    refine hinj (hLegs.bijective_mapπ₀.1 ?_)
    refine ((mapπ₀_square eLegs w₁).trans ((congrArg (mapπ₀ toLegs) hw₁).trans ?_))
    refine ((SSet.mapπ₀_comp_apply _ _ l).symm.trans
      (congrArg (fun m => mapπ₀ m l) hΨlegs)).trans ?_
    refine (hl s hs').symm.trans ?_
    refine Eq.trans ?_ (congrArg (mapπ₀ evLegs) hw).symm
    exact (congrArg (fun m => mapπ₀ m s) eSquare).symm.trans (SSet.mapπ₀_comp_apply _ _ s)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback f g b)).bijective_mapπ₀.1 ?_
  have hlhs : mapπ₀ evEnds (mapπ₀ (endLift G) z) = mapπ₀ (pathFibreProduct.toFibreHoPullback f g b)
      (mapπ₀ (overFibreMap (pathFibreProduct.lift a c h) b)
        (mapπ₀ (mapOver.evalTo D.hom hve) z)) :=
    ((SSet.mapπ₀_comp_apply _ _ z).symm.trans (congrArg (fun m => mapπ₀ m z) eLift)).trans
      ((SSet.mapπ₀_comp_apply _ _ z).trans (SSet.mapπ₀_comp_apply _ _ _))
  refine hlhs.symm.trans (((congrArg (mapπ₀ evEnds) hwz).symm.trans
    (mapπ₀_square eEnds w₁)).trans ((congrArg (mapπ₀ toEnds) hw₁).trans ?_))
  exact ((SSet.mapπ₀_comp_apply _ _ l).symm.trans
    (congrArg (fun m => mapπ₀ m l) hΨends)).trans (SSet.mapπ₀_comp_apply _ _ l)

end LanglandsSpectral

end

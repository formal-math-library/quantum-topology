import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.CospanLoops

/-!
# Sections at a parameter as maps over the base

The sections of a left fibration over a family of diagrams, at a parameter, are maps over the base
from the diagram there.  For a cospan this turns the sections over the legs with a path at the
end, and the loops at a section, into pairs of maps over the legs with a path in the fibre at the
end.

## Main definitions

* `LanglandsSpectral.sectionsAtParameter`, `LanglandsSpectral.sectionMapOver`;
* `LanglandsSpectral.legsToMapOver`, `LanglandsSpectral.loopsAtEnd`.

## Main results

* `LanglandsSpectral.lift_legsToMapOver`, `LanglandsSpectral.loopsToLegs_legsToMapOver`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open HigherCat (hoPullback)

noncomputable section

namespace LanglandsSpectral

section Shape

variable {A B S S' : SSet.{u}} (θ : S ⊗ A ⟶ B) (D : Over B) {a : A _⦋0⦌} {p : S ⟶ B}

/-- **The sections at a parameter**, as maps over the base from the diagram there. -/
def sectionsAtParameter (hp : diagramAt θ a = p) :
    pullback (shapeSections.proj D.hom θ) (SSet.const (X := Δ[0]) a) ⟶ mapOver p D.hom :=
  mapOver.curry p D.hom (S ◁ pullback.fst _ _ ≫ shapeSections.value D.hom θ) (by
    rw [Category.assoc, shapeSections.value_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      pullback.condition, SSet.comp_const, ← hp]
    simp only [diagramAt, ← Category.assoc]
    congr 1)

/-- The sections at a parameter have the values at the vertices. -/
theorem sectionsAtParameter_evalTo_fst (hp : diagramAt θ a = p) {v : S _⦋0⦌} {b : B _⦋0⦌}
    (hv : p.app _ v = b) :
    sectionsAtParameter θ D hp ≫ mapOver.evalTo D.hom hv ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ shapeSections.evalAt D.hom θ v := by
  have e : ∀ {Z Z' : SSet.{u}} (g : Z ⟶ Z'), g ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ S ◁ g := fun g => by
    ext : 1 <;> simp [SSet.comp_const]
  rw [mapOver.evalTo_fst, shapeSections.evalAt, reassoc_of% e, sectionsAtParameter,
    mapOver.whiskerLeft_curry_ev, reassoc_of% e]

/-- Restriction of sections is restriction of maps. -/
theorem restrict_sectionsAtParameter (hp : diagramAt θ a = p) (j : S' ⟶ S) {p' : S' ⟶ B}
    (hp' : diagramAt (j ▷ A ≫ θ) a = p') (hj : j ≫ p = p') :
    SSet.pullbackFibreMap (shapeSections.restrict D.hom θ j)
        (shapeSections.restrict_proj D.hom θ j) (SSet.const (X := Δ[0]) a) ≫
        sectionsAtParameter (j ▷ A ≫ θ) D hp' =
      sectionsAtParameter θ D hp ≫ mapOver.precomp j hj D.hom := by
  have h : S' ◁ shapeSections.restrict D.hom θ j ≫ shapeSections.value D.hom (j ▷ A ≫ θ) =
      j ▷ shapeSections D.hom θ ≫ shapeSections.value D.hom θ := by
    rw [shapeSections.value, ← MonoidalClosed.uncurry_natural_left, shapeSections.restrict,
      pullback.lift_fst, MonoidalClosed.uncurry_pre_app]
    rfl
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, sectionsAtParameter,
    sectionsAtParameter, mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_curry_ev,
    ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.pullbackFibreMap_fst,
    MonoidalCategory.whiskerLeft_comp_assoc, h, whisker_exchange_assoc]

variable {D} (t : Over.mk (𝟙 B) ⟶ D)

variable (p) in
/-- **The map over the base of a section**, on any parameters. -/
def sectionMapOver (T : SSet.{u}) : T ⟶ mapOver p D.hom :=
  mapOver.curry p D.hom (CartesianMonoidalCategory.fst S T ≫ p ≫ t.left) (by
    rw [Category.assoc, Category.assoc, Over.w t]
    exact congrArg (CartesianMonoidalCategory.fst S T ≫ ·) (Category.comp_id p))

/-- The maps of sections restrict to those of sections. -/
theorem sectionMapOver_precomp (T : SSet.{u}) (j : S' ⟶ S) {p' : S' ⟶ B} (hj : j ≫ p = p') :
    sectionMapOver p t T ≫ mapOver.precomp j hj D.hom = sectionMapOver p' t T := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, sectionMapOver, sectionMapOver, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc, ← hj, Category.assoc]

/-- The maps of sections go to those of their images. -/
theorem sectionMapOver_postcomp (T : SSet.{u}) {D' : Over B} (f : D ⟶ D')
    {t' : Over.mk (𝟙 B) ⟶ D'} (e : t ≫ f = t') :
    sectionMapOver p t T ≫ mapOver.postcomp p f.left (Over.w f) = sectionMapOver p t' T := by
  subst e
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_postcomp_ev, sectionMapOver,
    sectionMapOver, ← Category.assoc (S ◁ _), mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_curry_ev, Over.comp_left, Category.assoc, Category.assoc]

/-- The values of the maps of a section are its values. -/
theorem sectionMapOver_evalTo {v : S _⦋0⦌} {b : B _⦋0⦌} (hv : p.app _ v = b) :
    sectionMapOver p t (pullback (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) ≫
        mapOver.evalTo D.hom hv = overFibreMap t b := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e : ∀ {Z Z' : SSet.{u}} (g : Z ⟶ Z'), g ≫ lift (SSet.const v) (𝟙 _) =
      lift (SSet.const v) (𝟙 _) ≫ S ◁ g := fun g => by
    ext : 1 <;> simp [SSet.comp_const]
  rw [Category.assoc, mapOver.evalTo_fst, reassoc_of% e, sectionMapOver,
    mapOver.whiskerLeft_curry_ev, lift_fst_assoc, ← Category.assoc, SSet.const_comp, hv,
    overFibreMap, pullback.map, pullback.lift_fst]
  refine congrArg (· ≫ t.left) ?_
  exact ((Category.comp_id (pullback.fst (Over.mk (𝟙 B)).hom _)).symm.trans
    (pullback.condition.trans (SSet.comp_const _ _))).symm

/-- The sections of a section are its maps. -/
theorem sectionOfSection_sectionsAtParameter (hp : diagramAt θ a = p) {T : SSet.{u}}
    (m : T ⟶ pullback (shapeSections.proj D.hom θ) (SSet.const (X := Δ[0]) a)) {h : T ⟶ A}
    (hm : m ≫ pullback.fst _ _ = h ≫ (sectionOfSection θ t).left) :
    m ≫ sectionsAtParameter θ D hp = sectionMapOver p t T := by
  let σ : A ⟶ shapeSections D.hom θ := (sectionOfSection θ t).left
  have hσ : σ ≫ shapeSections.proj D.hom θ = 𝟙 A := Over.w (sectionOfSection θ t)
  have hh : h = SSet.const a := by
    have h' := congrArg (· ≫ shapeSections.proj D.hom θ) hm
    rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const] at h'
    exact (h'.trans ((Category.assoc _ _ _).trans
      ((congrArg (h ≫ ·) hσ).trans (Category.comp_id h)))).symm
  have hv : S ◁ σ ≫ shapeSections.value D.hom θ = θ ≫ t.left := by
    rw [shapeSections.value, ← MonoidalClosed.uncurry_natural_left,
      show σ = pullback.lift _ _ _ from rfl, pullback.lift_fst, MonoidalClosed.uncurry_curry]
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, sectionsAtParameter, sectionMapOver,
    mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_curry_ev,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hm, MonoidalCategory.whiskerLeft_comp_assoc]
  refine (congrArg (S ◁ h ≫ ·) hv).trans ?_
  rw [hh, ← hp]
  simp only [diagramAt, ← Category.assoc]
  congr 2

end Shape

section Legs

variable {A B : SSet.{u}} {θ : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⊗ A ⟶ B} (W : Over B)
  {a : A _⦋0⦌} {b : B _⦋0⦌} {pl : (leftLeg.{u} : SSet.{u}) ⟶ B}
  {pr : (rightLeg.{u} : SSet.{u}) ⟶ B} (hpl : diagramAt (leftLeg.ι ▷ A ≫ θ) a = pl)
  (hpr : diagramAt (rightLeg.ι ▷ A ≫ θ) a = pr) (hb : (cospanEnd θ).app _ a = b)
  (hl : pl.app _ leftEnd = b) (hr : pr.app _ rightEnd = b)

/-- The fibre of the pulled back map, in the fibre at the end. -/
def endValue : pullback (pullbackOver (cospanEnd θ) W).hom (SSet.const (X := Δ[0]) a) ⟶
    pullback W.hom (SSet.const (X := Δ[0]) b) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
    rw [Category.assoc, pullback.condition]
    refine (pullback.condition_assoc _).trans ?_
    rw [SSet.const_comp, hb])

/-- The values at the end of the sections over the left leg are those of their maps. -/
theorem leftValue_endValue :
    SSet.pullbackFibreMap (leftValue (D := W) θ).left (Over.w _) (SSet.const (X := Δ[0]) a) ≫
        endValue W hb =
      sectionsAtParameter _ W hpl ≫ mapOver.evalTo W.hom hl := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, sectionsAtParameter_evalTo_fst, endValue, pullback.lift_fst]
  exact (SSet.pullbackFibreMap_fst_assoc _ _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (evalOver_fst _ _ _))

/-- The values at the end of the sections over the right leg are those of their maps. -/
theorem rightValue_endValue :
    SSet.pullbackFibreMap (rightValue (D := W) θ).left (Over.w _) (SSet.const (X := Δ[0]) a) ≫
        endValue W hb =
      sectionsAtParameter _ W hpr ≫ mapOver.evalTo W.hom hr := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, sectionsAtParameter_evalTo_fst, endValue, pullback.lift_fst]
  exact (SSet.pullbackFibreMap_fst_assoc _ _ _ _).trans
    (congrArg (pullback.fst _ _ ≫ ·) (evalOver_fst _ _ _))

/-- **Sections over the legs with a path at the end**, as maps over the legs with a path in the
fibre at the end. -/
def legsToMapOver : pullback (pathFibreProduct (leftValue (D := W) θ) (rightValue θ)).hom
      (SSet.const (X := Δ[0]) a) ⟶
    hoPullback (mapOver.evalTo W.hom hl) (mapOver.evalTo W.hom hr) :=
  pathFibreProduct.toFibreHoPullback _ _ a ≫
    hoPullback.map (sectionsAtParameter _ W hpl) (sectionsAtParameter _ W hpr) (endValue W hb)
      (leftValue_endValue W hpl hb hl) (rightValue_endValue W hpr hb hr)

/-- A strict cone of sections over the legs goes to the maps with a constant path. -/
theorem lift_legsToMapOver {T : Over A}
    (α : T ⟶ Over.mk (shapeSections.proj W.hom (leftLeg.ι ▷ A ≫ θ)))
    (β : T ⟶ Over.mk (shapeSections.proj W.hom (rightLeg.ι ▷ A ≫ θ)))
    (h : α ≫ leftValue θ = β ≫ rightValue θ)
    {α' : pullback T.hom (SSet.const (X := Δ[0]) a) ⟶ mapOver pl W.hom}
    {β' : pullback T.hom (SSet.const (X := Δ[0]) a) ⟶ mapOver pr W.hom}
    (hα : overFibreMap α a ≫ sectionsAtParameter _ W hpl = α')
    (hβ : overFibreMap β a ≫ sectionsAtParameter _ W hpr = β')
    (w : α' ≫ mapOver.evalTo W.hom hl = β' ≫ mapOver.evalTo W.hom hr) :
    overFibreMap (pathFibreProduct.lift α β h) a ≫ legsToMapOver W hpl hpr hb hl hr =
      hoPullback.lift w := by
  subst hα hβ
  rw [legsToMapOver]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [show overFibreMap (pathFibreProduct.lift α β h) a ≫ pathFibreProduct.toFibreHoPullback _ _ a
    = _ from pathFibreProduct.toFibreHoPullback_lift α β h a, hoPullback.lift_map]

/-- Sections over cospans go to their restrictions to the legs, with a constant path. -/
theorem cospanToLegs_legsToMapOver {pc : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B}
    (hpc : diagramAt θ a = pc) (hjl : leftLeg.ι ≫ pc = pl) (hjr : rightLeg.ι ≫ pc = pr)
    (w : mapOver.precomp leftLeg.ι hjl W.hom ≫ mapOver.evalTo W.hom hl =
      mapOver.precomp rightLeg.ι hjr W.hom ≫ mapOver.evalTo W.hom hr) :
    overFibreMap (cospanToLegs (D := W) θ) a ≫ legsToMapOver W hpl hpr hb hl hr =
      sectionsAtParameter θ W hpc ≫ hoPullback.lift w := by
  rw [cospanToLegs]
  refine (lift_legsToMapOver W hpl hpr hb hl hr _ _ _
    (α' := sectionsAtParameter θ W hpc ≫ mapOver.precomp leftLeg.ι hjl W.hom)
    (β' := sectionsAtParameter θ W hpc ≫ mapOver.precomp rightLeg.ι hjr W.hom) ?_ ?_ ?_).trans ?_
  · exact restrict_sectionsAtParameter θ W hpc leftLeg.ι hpl hjl
  · exact restrict_sectionsAtParameter θ W hpc rightLeg.ι hpr hjr
  · rw [Category.assoc, Category.assoc, w]
  · exact (hoPullback.comp_lift w (sectionsAtParameter θ W hpc)).symm

variable {W} (t : Over.mk (𝟙 B) ⟶ W)

/-- Loops at a section, as pairs of its maps over the legs with a path in the fibre at the
end. -/
def loopsAtEnd : pullback (pathFibreProduct t t).hom (SSet.const (X := Δ[0]) b) ⟶
    hoPullback (mapOver.evalTo W.hom hl) (mapOver.evalTo W.hom hr) :=
  pathFibreProduct.toFibreHoPullback t t b ≫
    hoPullback.map (sectionMapOver pl t _) (sectionMapOver pr t _) (𝟙 _)
      ((Category.comp_id _).trans (sectionMapOver_evalTo t hl).symm)
      ((Category.comp_id _).trans (sectionMapOver_evalTo t hr).symm)

/-- **Loops at the ends go to the legs** as their loops in the fibre at the end. -/
theorem loopsToLegs_legsToMapOver {w : A ⟶ B} (hw : w = cospanEnd θ)
    (n : pullback (pullbackOver w (pathFibreProduct t t)).hom (SSet.const (X := Δ[0]) a) ⟶
      pullback (pathFibreProduct t t).hom (SSet.const (X := Δ[0]) b))
    (hn : n ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _) :
    overFibreMap (eqToHom (congrArg (fun v => pullbackOver v (pathFibreProduct t t)) hw) ≫
          loopsToLegs θ t) a ≫ legsToMapOver W hpl hpr hb hl hr =
      n ≫ loopsAtEnd hl hr t := by
  subst hw
  rw [eqToHom_refl, Category.id_comp, legsToMapOver, loopsAtEnd]
  refine hoPullback.hom_ext ?_ ?_ (MonoidalClosed.uncurry_injective ?_)
  · simp only [Category.assoc, hoPullback.map_fst, pathFibreProduct.toFibreHoPullback,
      hoPullback.mk_fst_assoc]
    rw [← Category.assoc, ← Category.assoc n]
    refine (sectionOfSection_sectionsAtParameter (leftLeg.ι ▷ A ≫ θ) t hpl _
      (h := pullback.fst _ _ ≫ pullback.snd _ _) ?_).trans ?_
    · refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.pullbackFibreMap_fst _ _ _))).trans ?_
      refine ((SSet.pullbackFibreMap_fst_assoc _ (Over.w _) _ _).trans ?_).trans
        (Category.assoc _ _ _).symm
      refine congrArg (pullback.fst _ _ ≫ ·) ?_
      have e := congrArg CommaMorphism.left (pathFibreProduct.mapTerms_fst
        (f := pullbackSection (cospanEnd θ) t) (g := pullbackSection (cospanEnd θ) t)
        (f' := leftValue θ) (g' := rightValue θ)
        (sectionOfSection (leftLeg.ι ▷ A ≫ θ) t) (sectionOfSection (rightLeg.ι ▷ A ≫ θ) t)
        (𝟙 (pullbackOver (cospanEnd θ) W))
        ((Category.comp_id _).trans (sectionOfSection_evalOver _ t _ _).symm)
        ((Category.comp_id _).trans (sectionOfSection_evalOver _ t _ _).symm))
      exact ((Category.assoc _ _ _).trans
        (congrArg ((loopsAlong (cospanEnd θ) t).left ≫ ·) e)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            ((congrArg (_ ≫ ·) (loops_legs _).1).trans (Over.w (loopsAlong (cospanEnd θ) t)))))
    · apply mapOver.hom_ext
      simp [sectionMapOver, mapOver.whiskerLeft_curry_ev]
  · simp only [Category.assoc, hoPullback.map_snd, pathFibreProduct.toFibreHoPullback,
      hoPullback.mk_snd_assoc]
    rw [← Category.assoc, ← Category.assoc n]
    refine (sectionOfSection_sectionsAtParameter (rightLeg.ι ▷ A ≫ θ) t hpr _
      (h := pullback.fst _ _ ≫ pullback.snd _ _) ?_).trans ?_
    · refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (SSet.pullbackFibreMap_fst _ _ _))).trans ?_
      refine ((SSet.pullbackFibreMap_fst_assoc _ (Over.w _) _ _).trans ?_).trans
        (Category.assoc _ _ _).symm
      refine congrArg (pullback.fst _ _ ≫ ·) ?_
      have e := congrArg CommaMorphism.left (pathFibreProduct.mapTerms_snd
        (f := pullbackSection (cospanEnd θ) t) (g := pullbackSection (cospanEnd θ) t)
        (f' := leftValue θ) (g' := rightValue θ)
        (sectionOfSection (leftLeg.ι ▷ A ≫ θ) t) (sectionOfSection (rightLeg.ι ▷ A ≫ θ) t)
        (𝟙 (pullbackOver (cospanEnd θ) W))
        ((Category.comp_id _).trans (sectionOfSection_evalOver _ t _ _).symm)
        ((Category.comp_id _).trans (sectionOfSection_evalOver _ t _ _).symm))
      exact ((Category.assoc _ _ _).trans
        (congrArg ((loopsAlong (cospanEnd θ) t).left ≫ ·) e)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            ((congrArg (_ ≫ ·) (loops_legs _).2).trans (Over.w (loopsAlong (cospanEnd θ) t)))))
    · apply mapOver.hom_ext
      simp [sectionMapOver, mapOver.whiskerLeft_curry_ev]
  · simp only [Category.assoc, hoPullback.map_path, pathFibreProduct.toFibreHoPullback,
      hoPullback.mk_path_assoc, ← MonoidalClosed.curry_natural_right,
      ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry]
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, endValue, pullback.lift_fst, pathFibreProduct.fibrePath,
      Category.id_comp]
    refine ((congrArg (_ ≫ ·) (pullback.lift_fst_assoc _ _ _ _)).trans ?_)
    simp only [Category.assoc]
    refine (BraidedCategory.braiding_naturality_right_assoc _ _ _).trans
      (Eq.trans ?_ (BraidedCategory.braiding_naturality_right_assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ?_
    refine ((comp_whiskerRight_assoc _ _ _ _).symm.trans
      (congrArg (fun m => m ▷ Δ[1] ≫ _) (SSet.pullbackFibreMap_fst _ (Over.w _) _))).trans ?_
    refine Eq.trans ?_ ((comp_whiskerRight_assoc _ _ _ _).symm.trans
      (congrArg (fun m => m ▷ Δ[1] ≫ _) hn)).symm
    refine ((comp_whiskerRight_assoc _ _ _ _).trans ?_).trans (comp_whiskerRight_assoc _ _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    rw [loopsToLegs, Over.comp_left, comp_whiskerRight_assoc,
      pathFibreProduct.mapTerms_homotopy_assoc, Over.id_left, Category.id_comp,
      loopsAlong_homotopy]

end Legs

end LanglandsSpectral

end

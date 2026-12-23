import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.InfinityCat.CospanApexLoops
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LoopsPullback
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.DiagramSections

/-!
# Sections over cospans with contractible feet as loops at the end

Let `θ` be a family of cospans in `B` parametrised by `A` and `D` a left fibration over `B` with
weakly contractible fibres over the feet.  For a section `s` of `D` the sections over the cospans
and the loops at `s` at their common ends have weakly equivalent fibres over `A`, by two maps into
one fibre product by paths.

## Main definitions

* `LanglandsSpectral.sectionOfSection`, `LanglandsSpectral.evalOver`.
* `LanglandsSpectral.cospanToLegs`, `LanglandsSpectral.loopsToLegs`: the two maps.

## Main results

* `LanglandsSpectral.isWeakEquivalence_fibre_cospanToLegs`.
* `LanglandsSpectral.isWeakEquivalence_fibre_loopsToLegs`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat

noncomputable section

namespace LanglandsSpectral

section Evaluation

variable {A B S S' : SSet.{u}} (θ : S ⊗ A ⟶ B) {D : Over B} (j : S' ⟶ S)

/-- The images of the parameters at a vertex of a smaller shape. -/
theorem restrict_alongVertex (v : S' _⦋0⦌) {v₀ : S _⦋0⦌} (hv : j.app _ v = v₀) :
    alongVertex (j ▷ A ≫ θ) v = alongVertex θ v₀ := by
  subst hv
  rw [alongVertex, alongVertex, ← SSet.const_comp v j, ← Category.assoc, lift_whiskerRight]

/-- The value at a vertex, as a map to the pulled back left fibration. -/
def evalOver (v : S _⦋0⦌) {w : A ⟶ B} (h : alongVertex θ v = w) :
    Over.mk (shapeSections.proj D.hom θ) ⟶ pullbackOver w D :=
  Over.homMk (pullback.lift (shapeSections.evalAt D.hom θ v) (shapeSections.proj D.hom θ)
    (by rw [shapeSections.evalAt_comp, h])) (pullback.lift_snd _ _ _)

/-- The first projection of the value. -/
@[reassoc (attr := simp)]
theorem evalOver_fst (v : S _⦋0⦌) {w : A ⟶ B} (h : alongVertex θ v = w) :
    (evalOver (D := D) θ v h).left ≫ pullback.fst D.hom w = shapeSections.evalAt D.hom θ v :=
  pullback.lift_fst _ _ _

/-- On maps out of the diagram the value is evaluation. -/
theorem fibreIso_evalOver (a : A _⦋0⦌)
    (e : (InfinityCat.mapOver (diagramAt θ a) D.hom : SSet.{u}) ≅
      pullback (shapeSections.proj D.hom θ) (SSet.const (X := Δ[0]) a))
    (he : e.hom ≫ pullback.fst _ _ ≫ pullback.fst _ _ = InfinityCat.mapOver.toIhom _ D.hom)
    (v : S _⦋0⦌) {w : A ⟶ B} (h : alongVertex θ v = w)
    (hv : (diagramAt θ a).app _ v = w.app _ a) :
    e.hom ≫ SSet.pullbackFibreMap (evalOver (D := D) θ v h).left (Over.w _)
        (SSet.const (X := Δ[0]) a) ≫ fibreMapAlong (X := pullbackOver w D) (Y := D)
          (pullback.fst D.hom w) (pullback.condition (f := D.hom)) a =
      InfinityCat.mapOver.evalTo D.hom hv := by
  subst h
  refine Eq.trans (congrArg (e.hom ≫ ·) ?_) (shapeSections.fibreIso_evalAt D.hom θ a e he v)
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, fibreMapAlong_fst, SSet.pullbackFibreMap_fst_assoc, evalOver_fst]
  exact (fibreMapAlong_fst (X := Over.mk (shapeSections.proj D.hom θ)) (Y := D) _ _ a).symm

/-- A section of `D` gives sections over all diagrams. -/
def sectionOfSection (s : Over.mk (𝟙 B) ⟶ D) :
    Over.mk (𝟙 A) ⟶ Over.mk (shapeSections.proj D.hom θ) :=
  Over.homMk (pullback.lift (MonoidalClosed.curry (θ ≫ s.left)) (𝟙 A) (by
    rw [← MonoidalClosed.curry_natural_right, Category.assoc, Over.w s]
    exact (congrArg MonoidalClosed.curry (Category.comp_id θ)).trans (Category.id_comp _).symm))
    (pullback.lift_snd _ _ _)

/-- The values of the sections of a section are its values. -/
theorem sectionOfSection_evalOver (s : Over.mk (𝟙 B) ⟶ D) (v : S _⦋0⦌) {w : A ⟶ B}
    (h : alongVertex θ v = w) :
    sectionOfSection θ s ≫ evalOver θ v h = pullbackSection w s := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · rw [Over.comp_left, Category.assoc, evalOver_fst, pullbackSection_fst]
    subst h
    let σ : A ⟶ shapeSections D.hom θ := (sectionOfSection (D := D) θ s).left
    change σ ≫ _ = _
    have e' : σ ≫ lift (SSet.const v) (𝟙 (shapeSections D.hom θ)) =
        lift (SSet.const v) (𝟙 A) ≫ S ◁ σ := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [shapeSections.evalAt, reassoc_of% e', shapeSections.value,
      ← MonoidalClosed.uncurry_natural_left,
      show σ = pullback.lift _ _ _ from rfl, pullback.lift_fst, MonoidalClosed.uncurry_curry,
        ← Category.assoc]
  · exact (Over.w (sectionOfSection θ s ≫ evalOver θ v h)).trans (Over.w (pullbackSection w s)).symm

end Evaluation

/-- Maps over the base from equal diagrams are the same. -/
theorem isWeakEquivalence_precomp_of_eq {K B W : SSet.{u}} {p p' : K ⟶ B} (q : W ⟶ B) (h : p = p') :
    HigherCat.IsWeakEquivalence (mapOver.precomp (𝟙 K) ((Category.id_comp p).trans h) q) := by
  subst h
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp (HigherCat.isWeakEquivalence_id _)
  exact (precomp_id (Over.mk p) (Over.mk q)).symm

/-- Restriction to the legs of a cospan with contractible feet is homotopy cartesian over the
value at the end. -/
theorem isWeakEquivalence_lift_legs {B : SSet.{u}}
    {d : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B} {D : Over B} (hD : leftFibrations D.hom)
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0])
      (d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0])
      (d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
    {b : B _⦋0⦌}
    (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) = b)
    {vl : (leftLeg.{u} : SSet.{u}) _⦋0⦌} {vr : (rightLeg.{u} : SSet.{u}) _⦋0⦌}
    (hvl : vl.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    (hvr : vr.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    (hbl : (leftLeg.ι ≫ d).app _ vl = b) (hbr : (rightLeg.ι ≫ d).app _ vr = b)
    (w : mapOver.precomp leftLeg.ι rfl D.hom ≫ mapOver.evalTo D.hom hbl =
      mapOver.precomp rightLeg.ι rfl D.hom ≫ mapOver.evalTo D.hom hbr) :
    HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w) := by
  subst hb
  obtain rfl : vl = objectVertex (P := {c | c ≠ WalkingCospan.right}) (z := WalkingCospan.one)
      nofun := Subtype.ext hvl
  obtain rfl : vr = objectVertex (P := {c | c ≠ WalkingCospan.left}) (z := WalkingCospan.one)
      nofun := Subtype.ext hvr
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hD.kanComplex_mapOver g
  have hj : IsLocalAlong (𝟙 (Over.mk d)) D := by
    rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence, precomp_id]
    exact HigherCat.isWeakEquivalence_id _
  have key := (IsLocalAlong.apexSquare (j := 𝟙 (Over.mk d)) hD hj hl hr).1
  refine (congrArg HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift_congr _ ?_ ?_)).mp key
  · exact (congrArg (· ≫ _) (precomp_id (Over.mk d) D)).trans (Category.id_comp _)
  · exact (congrArg (· ≫ _) (precomp_id (Over.mk d) D)).trans (Category.id_comp _)

variable {A B : SSet.{u}} (θ : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⊗ A ⟶ B) {D : Over B}

/-- The common ends of the cospans. -/
abbrev cospanEnd : A ⟶ B :=
  alongVertex θ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))

/-- The end, in the left leg. -/
abbrev leftEnd : (leftLeg.{u} : SSet.{u}) _⦋0⦌ :=
  objectVertex (P := {c | c ≠ WalkingCospan.right}) (z := WalkingCospan.one) nofun

/-- The end, in the right leg. -/
abbrev rightEnd : (rightLeg.{u} : SSet.{u}) _⦋0⦌ :=
  objectVertex (P := {c | c ≠ WalkingCospan.left}) (z := WalkingCospan.one) nofun

/-- The values at the end of the sections over the left legs. -/
abbrev leftValue : Over.mk (shapeSections.proj D.hom (leftLeg.ι ▷ A ≫ θ)) ⟶
    pullbackOver (cospanEnd θ) D :=
  evalOver _ leftEnd (restrict_alongVertex θ leftLeg.ι leftEnd rfl)

/-- The values at the end of the sections over the right legs. -/
abbrev rightValue : Over.mk (shapeSections.proj D.hom (rightLeg.ι ▷ A ≫ θ)) ⟶
    pullbackOver (cospanEnd θ) D :=
  evalOver _ rightEnd (restrict_alongVertex θ rightLeg.ι rightEnd rfl)

/-- Sections over the cospans, by their restrictions to the legs. -/
def cospanToLegs : Over.mk (shapeSections.proj D.hom θ) ⟶
    pathFibreProduct (leftValue (D := D) θ) (rightValue θ) :=
  pathFibreProduct.lift
    (Over.homMk (shapeSections.restrict D.hom θ leftLeg.ι) (shapeSections.restrict_proj _ _ _))
    (Over.homMk (shapeSections.restrict D.hom θ rightLeg.ι)
      (shapeSections.restrict_proj _ _ _))
    (by
      refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
      · simp only [Over.comp_left, Category.assoc, Over.homMk_left, evalOver_fst,
          shapeSections.restrict_evalAt]
        rfl
      · simp only [Over.comp_left, Category.assoc, Over.homMk_left]
        erw [Over.w (leftValue (D := D) θ), Over.w (rightValue (D := D) θ)]
        exact (shapeSections.restrict_proj _ _ _).trans
          (shapeSections.restrict_proj _ _ _).symm)

/-- Loops at a section at the ends, by the sections over the legs. -/
def loopsToLegs (s : Over.mk (𝟙 B) ⟶ D) :
    pullbackOver (cospanEnd θ) (pathFibreProduct s s) ⟶
      pathFibreProduct (leftValue (D := D) θ) (rightValue θ) :=
  loopsAlong _ s ≫ pathFibreProduct.mapTerms (sectionOfSection _ s) (sectionOfSection _ s)
    (𝟙 (pullbackOver (cospanEnd θ) D))
    ((Category.comp_id _).trans (sectionOfSection_evalOver _ s _ _).symm)
    ((Category.comp_id _).trans (sectionOfSection_evalOver _ s _ _).symm)

variable (hD : leftFibrations D.hom) (a : A _⦋0⦌)
  (hl : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0])
    ((alongVertex θ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left))).app _ a)))))
  (hr : HigherCat.IsWeakEquivalence (toUnit (pullback D.hom (SSet.const (X := Δ[0])
    ((alongVertex θ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right))).app _ a)))))

include hD hl hr

/-- **Sections over a cospan with contractible feet are the pairs of sections over the legs and a
path at the end.** -/
theorem isWeakEquivalence_fibre_cospanToLegs :
    HigherCat.IsWeakEquivalence (overFibreMap (cospanToLegs (D := D) θ) a) := by
  have hX := shapeSections.leftFibrations_proj D.hom (leftLeg.ι ▷ A ≫ θ) hD
  have hU := shapeSections.leftFibrations_proj D.hom (rightLeg.ι ▷ A ≫ θ) hD
  have hV : leftFibrations (pullbackOver (cospanEnd θ) D).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hD
  have : SSet.KanComplex (pullback (Over.mk (shapeSections.proj D.hom (leftLeg.ι ▷ A ≫ θ))).hom
      (SSet.const (X := Δ[0]) a)) := kanComplex_fibre_of_leftFibration hX a
  have : SSet.KanComplex (pullback (Over.mk (shapeSections.proj D.hom (rightLeg.ι ▷ A ≫ θ))).hom
      (SSet.const (X := Δ[0]) a)) := kanComplex_fibre_of_leftFibration hU a
  have := kanComplex_fibre_of_leftFibration hX a
  have := kanComplex_fibre_of_leftFibration hU a
  have := kanComplex_fibre_of_leftFibration hV a
  have := kanComplex_fibre_of_leftFibration hD ((cospanEnd θ).app _ a)
  have := hD.kanComplex_mapOver (leftLeg.ι ≫ diagramAt θ a)
  have := hD.kanComplex_mapOver (rightLeg.ι ≫ diagramAt θ a)
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback _ _ a)) ?_
  rw [cospanToLegs, overFibreMap, pathFibreProduct.toFibreHoPullback_lift]
  -- the fibre of the pulled back map
  let ν := fibreMapAlong (X := pullbackOver (cospanEnd θ) D) (Y := D) (pullback.fst _ _)
    (pullback.condition (f := D.hom)) a
  have hν : IsIso ν := isIso_fibreMapAlong_fst _ D a
  obtain ⟨e, he⟩ := shapeSections.exists_fibreIso D.hom θ a
  obtain ⟨el, hel⟩ := shapeSections.exists_fibreIso D.hom (leftLeg.ι ▷ A ≫ θ) a
  obtain ⟨er, her⟩ := shapeSections.exists_fibreIso D.hom (rightLeg.ι ▷ A ≫ θ) a
  have cl := comp_diagramAt θ leftLeg.ι a
  have cr := comp_diagramAt θ rightLeg.ι a
  let αl := mapOver.precomp (𝟙 _) ((Category.id_comp _).trans cl) D.hom ≫ el.hom
  let αr := mapOver.precomp (𝟙 _) ((Category.id_comp _).trans cr) D.hom ≫ er.hom
  have hαl : HigherCat.IsWeakEquivalence αl :=
    (isWeakEquivalence_precomp_of_eq D.hom cl).comp (HigherCat.isWeakEquivalence_of_isIso _)
  have hαr : HigherCat.IsWeakEquivalence αr :=
    (isWeakEquivalence_precomp_of_eq D.hom cr).comp (HigherCat.isWeakEquivalence_of_isIso _)
  have hend : (diagramAt θ a).app (op ⦋0⦌) (ComposableArrows.mk₀
    (AsSmall.up.obj WalkingCospan.one)) =
      (cospanEnd θ).app _ a := diagramAt_app θ _ a
  have hbl : (leftLeg.ι ≫ diagramAt θ a).app _ leftEnd = (cospanEnd θ).app _ a := hend
  have hbr : (rightLeg.ι ≫ diagramAt θ a).app _ rightEnd = (cospanEnd θ).app _ a := hend
  have fl : mapOver.evalTo D.hom hbl =
      αl ≫ SSet.pullbackFibreMap (leftValue (D := D) θ).left (Over.w _) _ ≫ ν := by
    have hv : (diagramAt (leftLeg.ι ▷ A ≫ θ) a).app _ leftEnd = (cospanEnd θ).app _ a :=
      (diagramAt_app _ _ a).trans
        (congrArg (fun f => f.app (op ⦋0⦌) a) (restrict_alongVertex θ leftLeg.ι leftEnd rfl))
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreIso_evalOver (D := D) _ a el
      hel leftEnd (restrict_alongVertex θ leftLeg.ι leftEnd rfl) hv)).trans ?_)).symm
    exact mapOver.precomp_evalTo D.hom (𝟙 _) ((Category.id_comp _).trans cl) rfl _ _
  have fr : mapOver.evalTo D.hom hbr =
      αr ≫ SSet.pullbackFibreMap (rightValue (D := D) θ).left (Over.w _) _ ≫ ν := by
    have hv : (diagramAt (rightLeg.ι ▷ A ≫ θ) a).app _ rightEnd = (cospanEnd θ).app _ a :=
      (diagramAt_app _ _ a).trans
        (congrArg (fun f => f.app (op ⦋0⦌) a) (restrict_alongVertex θ rightLeg.ι rightEnd rfl))
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreIso_evalOver (D := D) _ a er
      her rightEnd (restrict_alongVertex θ rightLeg.ι rightEnd rfl) hv)).trans ?_)).symm
    exact mapOver.precomp_evalTo D.hom (𝟙 _) ((Category.id_comp _).trans cr) rfl _ _
  have sl : mapOver.precomp leftLeg.ι rfl D.hom ≫ αl = e.hom ≫ SSet.pullbackFibreMap
      (shapeSections.restrict D.hom θ leftLeg.ι) (shapeSections.restrict_proj _ _ _)
      (SSet.const (X := Δ[0]) a) := by
    rw [shapeSections.fibreIso_restrict D.hom θ leftLeg.ι a e he el hel, ← Category.assoc,
      mapOver.precomp_precomp]
    simp only [Category.id_comp]
  have sr : mapOver.precomp rightLeg.ι rfl D.hom ≫ αr = e.hom ≫ SSet.pullbackFibreMap
      (shapeSections.restrict D.hom θ rightLeg.ι) (shapeSections.restrict_proj _ _ _)
      (SSet.const (X := Δ[0]) a) := by
    rw [shapeSections.fibreIso_restrict D.hom θ rightLeg.ι a e he er her, ← Category.assoc,
      mapOver.precomp_precomp]
    simp only [Category.id_comp]
  have wm : mapOver.precomp leftLeg.ι rfl D.hom ≫ mapOver.evalTo D.hom hbl =
      mapOver.precomp rightLeg.ι rfl D.hom ≫ mapOver.evalTo D.hom hbr := by
    exact (mapOver.precomp_evalTo D.hom leftLeg.ι rfl rfl hend hbl).trans
      (mapOver.precomp_evalTo D.hom rightLeg.ι rfl rfl hend hbr).symm
  have key := isWeakEquivalence_lift_legs hD (b := (cospanEnd θ).app _ a)
    ((congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (pullback D.hom
      (SSet.const (X := Δ[0]) x)))) (diagramAt_app θ _ a)).mpr hl)
    ((congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (pullback D.hom
      (SSet.const (X := Δ[0]) x)))) (diagramAt_app θ _ a)).mpr hr) hend rfl rfl hbl hbr wm
  have wn : (mapOver.precomp leftLeg.ι rfl D.hom ≫ αl) ≫
      SSet.pullbackFibreMap (leftValue (D := D) θ).left (Over.w _) _ ≫ ν =
      (mapOver.precomp rightLeg.ι rfl D.hom ≫ αr) ≫
      SSet.pullbackFibreMap (rightValue (D := D) θ).left (Over.w _) _ ≫ ν := by
    simpa only [fl, fr, Category.assoc] using wm
  have key₂ := (HigherCat.isWeakEquivalence_hoPullback_lift_comp_iff hαl hαr
    (HigherCat.isWeakEquivalence_id _) ((Category.comp_id _).trans fl)
    ((Category.comp_id _).trans fr) wm wn).2 key
  have wf : SSet.pullbackFibreMap (shapeSections.restrict D.hom θ leftLeg.ι)
        (shapeSections.restrict_proj _ _ _) (SSet.const (X := Δ[0]) a) ≫
        SSet.pullbackFibreMap (leftValue (D := D) θ).left (Over.w _) _ ≫ ν =
      SSet.pullbackFibreMap (shapeSections.restrict D.hom θ rightLeg.ι)
        (shapeSections.restrict_proj _ _ _) (SSet.const (X := Δ[0]) a) ≫
        SSet.pullbackFibreMap (rightValue (D := D) θ).left (Over.w _) _ ≫ ν := by
    rw [sl, sr] at wn
    simpa only [Category.assoc, cancel_epi] using wn
  refine (HigherCat.isWeakEquivalence_hoPullback_lift_comp_iff
    (f' := SSet.pullbackFibreMap (leftValue (D := D) θ).left (Over.w _) _ ≫ ν)
    (g' := SSet.pullbackFibreMap (rightValue (D := D) θ).left (Over.w _) _ ≫ ν)
    (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _)
    (HigherCat.isWeakEquivalence_of_isIso ν) (Category.id_comp _).symm (Category.id_comp _).symm
    _ (by rw [Category.comp_id, Category.comp_id]; exact wf)).1 ?_
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp key₂
  rw [HigherCat.hoPullback.comp_lift]
  exact HigherCat.hoPullback.lift_congr _ (by rw [Category.comp_id]; exact sl)
    (by rw [Category.comp_id]; exact sr)

/-- **Loops at a section at the end are the pairs of sections over the legs and a path.** -/
theorem isWeakEquivalence_fibre_loopsToLegs (s : Over.mk (𝟙 B) ⟶ D) :
    HigherCat.IsWeakEquivalence (overFibreMap (loopsToLegs θ s) a) := by
  have hX := shapeSections.leftFibrations_proj D.hom (leftLeg.ι ▷ A ≫ θ) hD
  have hU := shapeSections.leftFibrations_proj D.hom (rightLeg.ι ▷ A ≫ θ) hD
  have hV : leftFibrations (pullbackOver (cospanEnd θ) D).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hD
  have hA : leftFibrations (Over.mk (𝟙 A)).hom := (SSet.leftHornInclusions.rlp).id_mem A
  have := kanComplex_fibre_of_leftFibration hX a
  have := kanComplex_fibre_of_leftFibration hU a
  have := kanComplex_fibre_of_leftFibration hV a
  have := kanComplex_fibre_of_leftFibration hA a
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, -⟩ := exists_leg_vertices.{u}
  have hAa : HigherCat.IsWeakEquivalence (toUnit (pullback (Over.mk (𝟙 A)).hom
      (SSet.const (X := Δ[0]) a))) := by
    have : IsIso (pullback.snd (Over.mk (𝟙 A)).hom (SSet.const (X := Δ[0]) a)) :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 A) _))
    exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
      (pullback.snd (Over.mk (𝟙 A)).hom (SSet.const (X := Δ[0]) a)))).2
      HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
  have hpt : ∀ {X : SSet.{u}} (f : pullback (Over.mk (𝟙 A)).hom (SSet.const (X := Δ[0]) a) ⟶ X),
      HigherCat.IsWeakEquivalence (toUnit X) → HigherCat.IsWeakEquivalence f := fun f hX =>
    HigherCat.IsWeakEquivalence.of_comp_right hX ((congrArg HigherCat.IsWeakEquivalence
      (toUnit_unique _ _)).mp hAa)
  have hfl : HigherCat.IsWeakEquivalence (toUnit (pullback
      (shapeSections.proj D.hom (leftLeg.ι ▷ A ≫ θ)) (SSet.const (X := Δ[0]) a))) := by
    refine (HigherCat.isWeakEquivalence_toUnit_iff
      (shapeSections.isWeakEquivalence_fibre_evalAt D.hom _ hD vl al a)).2 ?_
    rw [restrict_alongVertex θ leftLeg.ι vl hvl]
    exact hl
  have hfr : HigherCat.IsWeakEquivalence (toUnit (pullback
      (shapeSections.proj D.hom (rightLeg.ι ▷ A ≫ θ)) (SSet.const (X := Δ[0]) a))) := by
    refine (HigherCat.isWeakEquivalence_toUnit_iff
      (shapeSections.isWeakEquivalence_fibre_evalAt D.hom _ hD vr ar a)).2 ?_
    rw [restrict_alongVertex θ rightLeg.ι vr hvr]
    exact hr
  rw [loopsToLegs, pathFibreProduct.overFibreMap_comp_eq]
  have : IsIso (loopsAlong (cospanEnd θ) s).left :=
    inferInstanceAs (IsIso ((Over.forget A).map (loopsAlong (cospanEnd θ) s)))
  refine (HigherCat.isWeakEquivalence_of_isIso
    (overFibreMap (loopsAlong (cospanEnd θ) s) a)).comp ?_
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pathFibreProduct.toFibreHoPullback _ _ a)) ?_
  rw [overFibreMap, pathFibreProduct.toFibreHoPullback_map _ (pathFibreProduct.mapTerms_fst ..)
    (pathFibreProduct.mapTerms_snd ..) (pathFibreProduct.mapTerms_homotopy ..)
    ((Category.comp_id _).trans (sectionOfSection_evalOver _ s _ _).symm)
    ((Category.comp_id _).trans (sectionOfSection_evalOver _ s _ _).symm)]
  refine (HigherCat.isWeakEquivalence_of_isIso _).comp
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hpt _ hfl) (hpt _ hfr) ?_
      _ _)
  convert HigherCat.isWeakEquivalence_id _
  exact pullback.hom_ext (by simp) (by simp)

end LanglandsSpectral

end

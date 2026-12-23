import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsPullback
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsModel
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsNaturality

/-!
# Components as loops over the delooping

Let a left fibration over simplicial modules be local along pullback squares with a surjective
leg, with contractible fibres over the paths of complexes and over zero.  Its components on a
simplicial module are those of its loops at a section over the delooping, naturally in the module
and in the left fibration.

## Main definitions

* `LanglandsSpectral.deloopingComponentsIso`, with `deloopingComponentsIso_naturality`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open scoped ZeroObject

noncomputable section

namespace LanglandsSpectral

/-- Loops over a map equal to the ends go to the legs naturally. -/
theorem loopsToLegs_eqToHom_naturality {A B : SSet.{u}} {D D' : Over B} (r : D ⟶ D')
    (θ : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⊗ A ⟶ B) (s : Over.mk (𝟙 B) ⟶ D) {w : A ⟶ B}
    (e : w = cospanEnd θ)
    (h : pullbackOver w (pathFibreProduct s s) = pullbackOver (cospanEnd θ) (pathFibreProduct s s))
    (h' : pullbackOver w (pathFibreProduct (s ≫ r) (s ≫ r)) =
      pullbackOver (cospanEnd θ) (pathFibreProduct (s ≫ r) (s ≫ r))) :
    pullbackMap (loopsMap r (rfl : s ≫ r = _)) w ≫ eqToHom h' ≫ loopsToLegs θ (s ≫ r) =
      (eqToHom h ≫ loopsToLegs θ s) ≫ legsMap r θ := by
  subst e
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.id_comp, loopsToLegs_naturality]

/-- Equal simplicial sets over the base have equivalent fibres. -/
theorem isWeakEquivalence_overFibreMap_eqToHom {B : SSet.{u}} {X Y : Over B} (h : X = Y)
    (b : B _⦋0⦌) : HigherCat.IsWeakEquivalence (overFibreMap (eqToHom h) b) := by
  subst h
  have : IsIso (eqToHom (rfl : X = X)).left := inferInstanceAs (IsIso (𝟙 X.left))
  exact HigherCat.isWeakEquivalence_of_isIso _

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D D' : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

variable (K) in
/-- The delooping of normalised chains. -/
abbrev deloopingFunctor :
    SimplicialObject (ModuleCat.{u} K) ⥤ SimplicialObject (ModuleCat.{u} K) :=
  normalisedChains K ⋙ deloopedModules K

/-- The ends of the cospans of paths are the deloopings. -/
theorem cospanEnd_cospanDiagramFamily :
    cospanEnd (cospanDiagramFamily (K := K)) = nerveMap (deloopingFunctor K) :=
  alongVertex_cospanDiagramFamily WalkingCospan.one

/-- The value at the apex is the parameter. -/
theorem alongVertex_apex : alongVertex (squareFamily (K := K)) squareApex = 𝟙 _ :=
  (diagramFamily_at_object _ WithInitial.star).trans rfl

/-- The apex value of sections over the squares. -/
def apexValue (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :
    Over.mk (shapeSections.proj D.hom (squareFamily (K := K))) ⟶ D :=
  Over.homMk (shapeSections.evalAt D.hom squareFamily squareApex)
    ((shapeSections.evalAt_comp _ _ _).trans
      ((congrArg (shapeSections.proj D.hom squareFamily ≫ ·) alongVertex_apex).trans
        (Category.comp_id _)))

/-- Sections over squares, restricted to the legs. -/
def squareToLegs (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :
    Over.mk (shapeSections.proj D.hom (squareFamily (K := K))) ⟶
      pathFibreProduct (leftValue (D := D) (cospanDiagramFamily (K := K)))
        (rightValue cospanDiagramFamily) :=
  (Over.homMk (shapeSections.restrict D.hom squareFamily cospanShape)
      (shapeSections.restrict_proj _ _ _) :
    Over.mk (shapeSections.proj D.hom (squareFamily (K := K))) ⟶
      Over.mk (shapeSections.proj D.hom (cospanDiagramFamily (K := K)))) ≫
    cospanToLegs cospanDiagramFamily

/-- Loops over the delooping, by the sections over the legs. -/
def deloopingToLegs
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    pullbackOver (nerveMap (deloopingFunctor K)) (pathFibreProduct s s) ⟶
      pathFibreProduct (leftValue (D := D) (cospanDiagramFamily (K := K)))
        (rightValue cospanDiagramFamily) :=
  eqToHom (congrArg (fun w => pullbackOver w (pathFibreProduct s s))
    cospanEnd_cospanDiagramFamily.symm) ≫ loopsToLegs cospanDiagramFamily s

/-- The legs form a left fibration. -/
theorem leftFibrations_legs (hD : leftFibrations D.hom) :
    leftFibrations (pathFibreProduct (leftValue (D := D) (cospanDiagramFamily (K := K)))
      (rightValue cospanDiagramFamily)).hom :=
  pathFibreProduct.leftFibrations_hom _ _ (shapeSections.leftFibrations_proj _ _ hD)
    (shapeSections.leftFibrations_proj _ _ hD) (leftFibrations_pullbackOver _ hD)

variable (h : IsLocalOverModules D)
include h

/-- The feet of the cospans have contractible fibres. -/
theorem IsLocalOverModules.feet (M : SimplicialObject (ModuleCat.{u} K)) (c : WalkingCospan)
    (hc : c ≠ WalkingCospan.one) :
    HigherCat.IsWeakEquivalence (toUnit (Limits.pullback D.hom (SSet.const (X := Δ[0])
      ((alongVertex cospanDiagramFamily (ComposableArrows.mk₀ (AsSmall.up.obj c))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ M))))) := by
  rw [alongVertex_cospanDiagramFamily c]
  refine (congrArg (fun x => HigherCat.IsWeakEquivalence (toUnit (Limits.pullback D.hom
    (SSet.const (X := Δ[0]) x)))) (ComposableArrows.ext₀ rfl :
      (nerveMap ((moduleSquares K).obj (WithInitial.incl.obj c))).app (op ⦋0⦌)
        (ComposableArrows.mk₀ M) = moduleVertex (((moduleSquares K).obj
          (WithInitial.incl.obj c)).obj M))).mpr ?_
  rcases c with _ | _ | _
  · exact absurd rfl hc
  · exact h.isWeakEquivalence_toUnit_pathModules _
  · have hc : IsZero ((Functor.const SimplexCategoryᵒᵖ).obj (0 : ModuleCat.{u} K)) :=
      Functor.isZero _ fun _ => isZero_zero _
    exact (h.isWeakEquivalence_toUnit_iff_of_quasiIso (hc.iso
      ((Functor.isZero_iff _).1 (isZero_zero _) M)).hom inferInstance).1 (h.zero (isZero_zero _))

/-- The apex value is bijective on components. -/
theorem IsLocalOverModules.bijective_apexValue (M : SimplicialObject (ModuleCat.{u} K)) :
    Function.Bijective (mapπ₀ (overFibreMap (apexValue D) (objectVertex M))) :=
  (isWeakEquivalence_overFibreMap_of_along alongVertex_apex (shapeSections.evalAt_comp _ _ _)
    (apexValue D) rfl _ (shapeSections.isWeakEquivalence_fibre_evalAt D.hom squareFamily
      h.leftFibration squareApex
      (CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial) _)).bijective_mapπ₀

/-- Restriction to the legs is bijective on components. -/
theorem IsLocalOverModules.bijective_squareToLegs (M : SimplicialObject (ModuleCat.{u} K)) :
    Function.Bijective (mapπ₀ (overFibreMap (squareToLegs D) (objectVertex M))) := by
  have hD := h.leftFibration
  rw [squareToLegs, pathFibreProduct.overFibreMap_comp_eq]
  refine (HigherCat.IsWeakEquivalence.comp ?_ (isWeakEquivalence_fibre_cospanToLegs
    cospanDiagramFamily hD
    _ (h.feet M _ nofun) (h.feet M _ nofun))).bijective_mapπ₀
  refine shapeSections.isWeakEquivalence_fibre_restrict D.hom squareFamily cospanShape _ ?_
  have hS := h.pullback _ (isPullback_moduleSquare M) (fun n => surjective_moduleSquare M n)
  have key : ∀ (d : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ _)
      (d' : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ _) (e : cospanShape ≫ d = d'),
      d = moduleDiagram ((moduleSquares K).flip.obj M) →
        HigherCat.IsWeakEquivalence (mapOver.precomp cospanShape e D.hom) := by
    intro d d' e hd
    subst e hd
    have hloc := hS
    have := fun {A : SSet.{u + 1}}
      (g : A ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) =>
        hD.kanComplex_mapOver g
    rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hloc
    exact hloc
  exact key _ _ _ (diagramFamily_at_parameter _ M)

/-- The loops over the delooping are bijective on components to the legs. -/
theorem IsLocalOverModules.bijective_deloopingToLegs
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D)
    (M : SimplicialObject (ModuleCat.{u} K)) :
    Function.Bijective (mapπ₀ (overFibreMap (deloopingToLegs s) (objectVertex M))) := by
  rw [deloopingToLegs, pathFibreProduct.overFibreMap_comp_eq]
  exact ((isWeakEquivalence_overFibreMap_eqToHom _ _).comp (isWeakEquivalence_fibre_loopsToLegs
    cospanDiagramFamily h.leftFibration _ (h.feet M _ nofun) (h.feet M _ nofun) s)).bijective_mapπ₀

/-- **The components on simplicial modules are those of the loops over their deloopings.** -/
def deloopingComponentsIso
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    componentsFunctor h.leftFibration ≅ deloopingFunctor K ⋙ componentsFunctor
      (pathFibreProduct.leftFibrations_hom s s ((SSet.leftHornInclusions.rlp).id_mem _)
        ((SSet.leftHornInclusions.rlp).id_mem _) h.leftFibration) :=
  (componentsIso (shapeSections.leftFibrations_proj _ _ h.leftFibration) h.leftFibration
      (apexValue D) h.bijective_apexValue).symm ≪≫
    componentsIso _ (leftFibrations_legs h.leftFibration) (squareToLegs D)
      h.bijective_squareToLegs ≪≫
    (componentsIso (leftFibrations_pullbackOver _ (pathFibreProduct.leftFibrations_hom s s
      ((SSet.leftHornInclusions.rlp).id_mem _) ((SSet.leftHornInclusions.rlp).id_mem _)
        h.leftFibration)) _ (deloopingToLegs s) (h.bijective_deloopingToLegs s)).symm ≪≫
    componentsPullbackIso _ (deloopingFunctor K)

/-- The identification, on components with a value over a square and a loop over its legs. -/
theorem deloopingComponentsIso_apexValue
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D)
    {M : SimplicialObject (ModuleCat.{u} K)}
    {q : SSet.π₀ (objectFibre (Over.mk (shapeSections.proj D.hom (squareFamily (K := K)))) M)}
    {p : SSet.π₀ (objectFibre (pullbackOver (nerveMap (deloopingFunctor K))
      (pathFibreProduct s s)) M)}
    (hpq : mapπ₀ (overFibreMap (deloopingToLegs s) (objectVertex M)) p =
      mapπ₀ (overFibreMap (squareToLegs D) (objectVertex M)) q) :
    (deloopingComponentsIso h s).hom.app M
        (mapπ₀ (overFibreMap (apexValue D) (objectVertex M)) q) =
      mapπ₀ (pullbackFibre (deloopingFunctor K) (pathFibreProduct s s) M) p := by
  simp only [deloopingComponentsIso, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  refine congrArg (mapπ₀ (pullbackFibre (deloopingFunctor K) (pathFibreProduct s s) M)) ?_
  refine ((componentsIso _ _ (deloopingToLegs s) _).app M).toEquiv.symm_apply_eq.2 ?_
  exact (congrArg (mapπ₀ (overFibreMap (squareToLegs D) (objectVertex M)))
    (((componentsIso _ _ (apexValue D) _).app M).toEquiv.symm_apply_apply q)).trans hpq.symm

omit h in
/-- The apex value is natural. -/
theorem sectionsMap_apexValue (r : D ⟶ D') :
    sectionsMap r (squareFamily (K := K)) ≫ apexValue D' = apexValue D ≫ r :=
  Over.OverMorphism.ext (sectionsMap_evalAt r squareFamily squareApex)

omit h in
/-- Restriction of squares to the legs is natural. -/
theorem sectionsMap_squareToLegs (r : D ⟶ D') :
    sectionsMap r (squareFamily (K := K)) ≫ squareToLegs D' =
      squareToLegs D ≫ legsMap r cospanDiagramFamily := by
  rw [squareToLegs, squareToLegs]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
    (cospanToLegs_naturality r cospanDiagramFamily)).trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) (Over.OverMorphism.ext (sectionsMap_restrict r squareFamily cospanShape))

omit h in
/-- The loops over the delooping go to the legs naturally. -/
theorem deloopingToLegs_naturality (r : D ⟶ D')
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D) :
    pullbackMap (loopsMap r (rfl : s ≫ r = _)) (nerveMap (deloopingFunctor K)) ≫
        deloopingToLegs (s ≫ r) =
      deloopingToLegs s ≫ legsMap r cospanDiagramFamily := by
  rw [deloopingToLegs, deloopingToLegs]
  exact loopsToLegs_eqToHom_naturality r _ s cospanEnd_cospanDiagramFamily.symm _ _

/-- **The identification is natural in the left fibration.** -/
theorem deloopingComponentsIso_naturality (h' : IsLocalOverModules D') (r : D ⟶ D')
    (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D)
    (M : SimplicialObject (ModuleCat.{u} K))
    (z : SSet.π₀ (objectFibre D M)) :
    (deloopingComponentsIso h' (s ≫ r)).hom.app M
        (mapπ₀ (overFibreMap r (objectVertex M)) z) =
      mapπ₀ (overFibreMap (loopsMap r rfl) (objectVertex ((deloopingFunctor K).obj M)))
        ((deloopingComponentsIso h s).hom.app M z) := by
  obtain ⟨q, rfl⟩ := (h.bijective_apexValue M).2 z
  obtain ⟨p, hp⟩ := (h.bijective_deloopingToLegs s M).2
    (mapπ₀ (overFibreMap (squareToLegs D) (objectVertex M)) q)
  have sq : ∀ {X Y Z W : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
      (a : X ⟶ Y) (b : Y ⟶ W) (a' : X ⟶ Z) (b' : Z ⟶ W) (_ : a ≫ b = a' ≫ b')
      (x : SSet.π₀ (objectFibre X M)),
      mapπ₀ (overFibreMap b (objectVertex M)) (mapπ₀ (overFibreMap a (objectVertex M)) x) =
        mapπ₀ (overFibreMap b' (objectVertex M)) (mapπ₀ (overFibreMap a' (objectVertex M)) x) := by
    intro X Y Z W a b a' b' e x
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, ← pathFibreProduct.overFibreMap_comp_eq,
      ← pathFibreProduct.overFibreMap_comp_eq, e]
  have h₁ := sq _ _ _ _ (sectionsMap_apexValue r).symm q
  have h₂ := sq _ _ _ _ (sectionsMap_squareToLegs r) q
  have h₃ := sq _ _ _ _ (deloopingToLegs_naturality r s) p
  rw [hp, ← h₂] at h₃
  rw [h₁, deloopingComponentsIso_apexValue h' _ h₃, deloopingComponentsIso_apexValue h s hp,
    ← mapπ₀_comp_apply, ← mapπ₀_comp_apply]
  refine congrArg (fun m => mapπ₀ m p) ?_
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, pullbackFibre_fst, SSet.pullbackFibreMap_fst_assoc,
    SSet.pullbackFibreMap_fst, pullbackFibre_fst_assoc, pullbackMap_fst]
  all_goals exact Over.w _

end LanglandsSpectral

end

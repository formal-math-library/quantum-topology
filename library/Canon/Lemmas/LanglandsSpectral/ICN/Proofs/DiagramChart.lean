import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.DiagramMaps
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.Proofs.ChartTransports

/-!
# Diagrams of classical points in an open chart

A diagram of classical points of a scheme whose points lie in an open chart is one of the chart,
and what it generates maps to the de Rham prestack of the chart, uniquely over that of the scheme,
as the de Rham prestack of the chart is a monomorphism and a left fibration over it.

## Main results

* `LanglandsSpectral.leftFibrations_chartDeRhamMap`
* `LanglandsSpectral.exists_diagramToChart`
-/

universe u

open CategoryTheory Simplicial AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement
open DeRhamLine (finiteTypeAlgebras)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {U X : Over (Spec (CommRingCat.of k))} (j : U ⟶ X)
  [IsOpenImmersion j.left]

omit [CharZero k] in
/-- The de Rham prestack of an open is a left fibration over that of the scheme. -/
theorem leftFibrations_chartDeRhamMap : SSet.leftFibrations (chartDeRhamMap j).left := by
  have := mono_chartDeRhamMap j
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  obtain ⟨e, he⟩ := mappingFibration.exists_iso_of_range_eq (chartDeRhamMap j).left
    (A := fullSubcomplex _ (deRhamImage ((Scheme.schemePoints (CommRingCat.of k)).map j)))
    (range_deRhamMap_ofFunctorMap _ (Scheme.injective_schemePoints_map j))
  rw [← he]
  exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
    (MorphismProperty.of_isIso _ _)
    (leftFibrations_fullSubcomplex_ι _ fun _ _ a hx => (isZariskiOpen_chart j).mem_of_edge a hx)

omit [CharZero k] in
/-- Maps to the de Rham prestack of an open agree when they agree in that of the scheme. -/
theorem eq_of_comp_chartDeRhamMap {N : Over (animatedAlgebras k : SSet.{u + 1})}
    {θ θ' : N ⟶ (schemeDeRham U).obj} (h : θ ≫ chartDeRhamMap j = θ' ≫ chartDeRhamMap j) :
    θ = θ' :=
  have := mono_chartDeRhamMap j
  Over.OverMorphism.ext ((cancel_mono (chartDeRhamMap j).left).1 (congrArg CommaMorphism.left h))

/-- A chain of elements in the image of an injective natural transformation lifts. -/
theorem exists_comp_elementsMap {C : Type*} [Category C] {F F' : C ⥤ Type u} (α : F ⟶ F')
    (hα : ∀ R, Function.Injective (α.app R)) {J : Type*} [Category J] (σ : J ⥤ F'.Elements)
    (h : ∀ v, ∃ a, α.app (σ.obj v).1 a = (σ.obj v).2) :
    ∃ τ : J ⥤ F.Elements, τ ⋙ CategoryOfElements.map α = σ := by
  choose a ha using h
  let τ : J ⥤ F.Elements :=
    { obj := fun v => ⟨(σ.obj v).1, a v⟩
      map := fun {v w} f => CategoryOfElements.homMk _ _ (σ.map f).1 <| hα _ <| by
        rw [NatTrans.naturality_apply, ha, ha]
        exact (σ.map f).2
      map_id := fun v => CategoryOfElements.ext F _ _ <| by
        change (σ.map (𝟙 v)).1 = _
        rw [σ.map_id]
        rfl
      map_comp := fun f g => CategoryOfElements.ext F _ _ <| by
        change (σ.map (f ≫ g)).1 = _
        rw [σ.map_comp]
        rfl }
  refine ⟨τ, CategoryTheory.Functor.ext (fun v => congrArg (Sigma.mk (σ.obj v).1) (ha v))
    fun v w f => CategoryOfElements.ext F' _ _ ?_⟩
  have key : ∀ {s t s' t' : F'.Elements} (hs : s = s') (ht : t' = t) (g : s' ⟶ t'),
      (eqToHom hs ≫ g ≫ eqToHom ht).1 =
        eqToHom (congrArg Sigma.fst hs) ≫ g.1 ≫ eqToHom (congrArg Sigma.fst ht) := by
    intro s t s' t' hs ht g
    subst hs ht
    simp
  refine Eq.trans ?_ (key _ _ _).symm
  change (σ.map f).1 = 𝟙 _ ≫ (σ.map f).1 ≫ 𝟙 _
  simp

omit [CharZero k] in
/-- A diagram of points in an open is a diagram of the open. -/
theorem exists_functor_of_mem_chart {J : Type (u + 1)} [Category.{u} J]
    (F : J ⥤ ReductionPoint X) (hF : ∀ v, ∃ a, a ≫ j = (F.obj v).2) :
    ∃ G : J ⥤ ReductionPoint U, G ⋙ ReductionPoint.map j = F :=
  have : Mono j := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono j.left))
  exists_comp_elementsMap (Functor.whiskerLeft ((finiteTypeAlgebras k).ι ⋙
    CommAlgCat.nilradicalReduction k) ((Scheme.schemePoints (CommRingCat.of k)).map j))
    (fun _ => Scheme.injective_schemePoints_map j _) F hF

variable {J : Type (u + 1)} [Category.{u} J]

omit [CharZero k] in
/-- **What a diagram of points in an open generates lies in its de Rham prestack.** -/
theorem exists_diagramToChart (F : J ⥤ ReductionPoint X) (hF : ∀ v, ∃ a, a ≫ j = (F.obj v).2) :
    ∃ θ : diagramSupport F ⟶ (schemeDeRham U).obj,
      θ ≫ chartDeRhamMap j = diagramToDeRham F := by
  obtain ⟨G, rfl⟩ := exists_functor_of_mem_chart j F hF
  have w : (nerveMap G ≫ (classicalPointsMap U).left) ≫ (chartDeRhamMap j).left =
      (diagramUnit (G ⋙ ReductionPoint.map j)).left ≫
        (diagramToDeRham (G ⋙ ReductionPoint.map j)).left := by
    refine (Category.assoc _ _ _).trans ((congrArg (nerveMap G ≫ ·)
      (congrArg CommaMorphism.left (classicalPointsMap_natural j))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (leftAnodyneFactorisation.fac_app (f := diagramArrow (G ⋙ ReductionPoint.map j))).symm
  have := leftAnodyne_diagramUnit (G ⋙ ReductionPoint.map j) _
    (leftFibrations_chartDeRhamMap j)
  obtain ⟨⟨l⟩⟩ := this.sq_hasLift (CommSq.mk w)
  refine ⟨Over.homMk l.l ?_, Over.OverMorphism.ext l.fac_right⟩
  rw [← Over.w (chartDeRhamMap j), reassoc_of% l.fac_right]
  exact Over.w (diagramToDeRham (G ⋙ ReductionPoint.map j))

end LanglandsSpectral

end

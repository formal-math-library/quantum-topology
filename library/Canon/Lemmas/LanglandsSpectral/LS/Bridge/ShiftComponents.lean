import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftTransport
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFamilies
import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.RK1.ShiftFormsNatural
import Canon.Lemmas.SSet.NerveHomotopyZero

/-!
# Components of deformations over suspended modules and deformations over `K ⊕ V[1]`

A deformation over the model of `K ⊕ V[1]` has the component of its correspondent over `K ⊕ ΣV`.
This is bijective up to isomorphism, and takes pushforwards along linear maps of `V` to the maps
of the functor of components.

## Main definitions and results

* `LanglandsSpectral.bridgeComponent`, with `LanglandsSpectral.bridgeComponent_eq`,
  `LanglandsSpectral.bridgeComponent_eq_iff`, `LanglandsSpectral.surjective_bridgeComponent`;
* `LanglandsSpectral.componentsFunctor_map_bridgeComponent`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

section Families

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- An edge of a nerve with the class of an arrow is the edge of the arrow. -/
theorem edge_eq_edgeMk_of_edgeClass_eq {C : Type (u + 1)} [Category.{u} C] {x y : C} {f : x ⟶ y}
    {e : Edge (objectVertex x) (objectVertex y)} (h : edgeClass e = arrowClass f) :
    e = nerve.edgeMk f :=
  nerve.homEquiv.injective ((SSet.nerveToCat_homMk e).symm.trans
    ((congrArg (SSet.nerveToCat C).map h).trans (SSet.nerveToCat_homMk _)))

variable (K Y σ) in
/-- The paths of all deformations, as a family. -/
def pathFamily : (Δ[1] : SSet.{u + 1}) ⊗ (deformationsOver K Y σ).left ⟶ Y.points :=
  MonoidalClosed.uncurry ((deformations K Y σ).ι ≫ pullback.fst _ _)

/-- The paths lie over the augmentations. -/
theorem pathFamily_proj :
    pathFamily K Y σ ≫ Y.proj = augmentationFamily (deformationsOver K Y σ).hom := by
  rw [pathFamily, ← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    augmentationFamily]
  rfl

/-- The paths end at the point. -/
theorem intervalEnd_pathFamily :
    intervalEnd 1 (deformationsOver K Y σ).left ≫ pathFamily K Y σ = SSet.const σ := by
  rw [pathFamily, intervalEnd_uncurry, Category.assoc]
  exact deformations_end

/-- The path of a deformation is its member of the family. -/
theorem deformationPath_eq_pathFamily {M : SimplicialObject (ModuleCat.{u} K)}
    (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    deformationPath z = lift (𝟙 _) (SSet.const ((pullback.fst _ _ :
      moduleFibre (deformationsOver K Y σ) M ⟶ _).app _ z)) ≫ pathFamily K Y σ := by
  rw [deformationPath, deformationEdges, MonoidalClosed.uncurry_natural_left, pathFamily,
    lift_whiskerLeft_assoc, SSet.const_comp]

/-- **A transport of deformations gives a square of their paths.** -/
theorem exists_square_of_transports {M M' : SimplicialObject (ModuleCat.{u} K)} {f : M ⟶ M'}
    {z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K Y σ) M') _⦋0⦌}
    (h : Transports (W := deformationsOver K Y σ) (arrowClass f) z z') :
    ∃ H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points,
      ι₀ ≫ H = deformationPath z ∧ ι₁ ≫ H = deformationPath z' ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
        SSet.yonedaEquiv.symm (Edge.id σ).edge ∧
      SSet.yonedaEquiv
          (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H ≫ Y.proj) =
        ((nerve.edgeMk (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
          (squareZeroOfModule K)).map f)).map
            (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
  obtain ⟨ε, e, hε, he⟩ := h
  obtain rfl := edge_eq_edgeMk_of_edgeClass_eq he
  let g : (Δ[1] : SSet.{u + 1}) ⟶ (deformationsOver K Y σ).left := SSet.yonedaEquiv.symm ε.edge
  have hend : ∀ (i : Fin 2) (w : (deformationsOver K Y σ).left _⦋0⦌),
      (deformationsOver K Y σ).left.δ i.rev ε.edge = w →
        SSet.const (X := Δ[1]) (stdSimplex.obj₀Equiv.symm i) ≫ g = SSet.const w := by
    intro i w hw
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    refine Eq.trans ?_ hw
    rw [← SSet.yonedaEquiv_const (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)),
      ← SSet.const_comp, show SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) =
          stdSimplex.δ i.rev from SSet.yonedaEquiv.injective
            (by fin_cases i <;> ext j <;> fin_cases j <;> rfl),
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  refine ⟨(Δ[1] : SSet.{u + 1}) ◁ g ≫ pathFamily K Y σ, ?_, ?_, ?_, ?_⟩
  · rw [deformationPath_eq_pathFamily, ← Category.assoc]
    exact congrArg (· ≫ _) ((lift_whiskerLeft _ _ _).trans
      (congrArg (lift _) (hend 0 _ ε.src_eq)))
  · rw [deformationPath_eq_pathFamily, ← Category.assoc]
    exact congrArg (· ≫ _) ((lift_whiskerLeft _ _ _).trans
      (congrArg (lift _) (hend 1 _ ε.tgt_eq)))
  · have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫
        (Δ[1] : SSet.{u + 1}) ◁ g = g ≫ intervalEnd 1 _ := by
      rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
      rfl
    rw [reassoc_of% e, intervalEnd_pathFamily, SSet.comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, Edge.id_edge]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.points.map φ.op σ)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  · have e : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        (Δ[1] : SSet.{u + 1}) ◁ g = g ≫ intervalEnd 0 _ := by
      rw [lift_whiskerLeft, Category.id_comp, comp_lift, SSet.comp_const, Category.comp_id]
    rw [Category.assoc, reassoc_of% e, pathFamily_proj, intervalEnd_zero_augmentationFamily,
      ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (congrArg ((extensionsDiagram K).app _) hε).trans (extensionsDiagram_app_edge f)

end Families

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- **Transports along linear maps go to pushforwards.** -/
theorem Corresponds.isPushforward_of_transports {W : Type u} [AddCommGroup W] [Module k W]
    [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W] [IsScalarTower k K W] {ψ : V →ₗ[K] W}
    {d : ShiftDeformation K V σ} {d' : ShiftDeformation K W σ}
    {z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K W))) _⦋0⦌}
    (hd : Corresponds d z) (hd' : Corresponds d' z')
    (h : Transports (W := deformationsOver K Y σ)
      (arrowClass ((suspendedModules K).map (ModuleCat.ofHom ψ))) z z') :
    d'.IsPushforward (x := resolvedDGPoint d.point) d.map
      (resolutionProj _ ≫ coefficientMap ψ) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨H, h₀, h₁, hend, hstart⟩ := exists_square_of_transports h
  obtain ⟨η, hη, hm⟩ := exists_startEdge_of_square H h₀ h₁ (Edge.id σ) hend
  have := Corresponds.isPushforward hd hd' (coefficientMap ψ) _ (shiftSimplicialMap_natural ψ) η
    ((congrArg (Y.proj.app _) hη).trans ((SSet.yonedaEquiv_comp _ Y.proj).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans hstart))) _ hm
  exact (congrArg (fun a => d'.IsPushforward (x := resolvedDGPoint d.point) a _)
    ((congrArg (d.map ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id d.map))).mp this

variable (hσ : Y.proj.app _ σ = constantVertex K)

/-- **The component of a deformation over the model.** -/
def bridgeComponent (d : ShiftDeformation K V σ) :
    π₀ (objectFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) :=
  π₀.mk (exists_corresponds hσ d).choose

section Field

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y : Prestack k} {σ : Y.points _⦋0⦌}
  (hσ : Y.proj.app _ σ = constantVertex K)

/-- A deformation is isomorphic to itself. -/
theorem ShiftDeformation.rel_refl (d : ShiftDeformation K V σ) : d.Rel d :=
  ⟨Edge.id _, (congrArg (Y.proj.app _) (Edge.id_edge _)).trans
    ((σ_naturality_apply Y.proj 0 _).trans (congrArg ((animatedAlgebras k).σ 0)
      (proj_resolvedDGPoint d.point))),
    (congrArg (· ≫ d.map) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)⟩

/-- **It is that of every correspondent.** -/
theorem bridgeComponent_eq {d : ShiftDeformation K V σ}
    {z : (moduleFibre (deformationsOver K Y σ)
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    (h : Corresponds d z) : bridgeComponent hσ d = π₀.mk z :=
  ((exists_corresponds hσ d).choose_spec.rel_iff hσ h).1 d.rel_refl

/-- **It classifies deformations up to isomorphism.** -/
theorem bridgeComponent_eq_iff {d d' : ShiftDeformation K V σ} :
    bridgeComponent hσ d = bridgeComponent hσ d' ↔ d.Rel d' :=
  ((exists_corresponds hσ d).choose_spec.rel_iff hσ (exists_corresponds hσ d').choose_spec).symm

/-- **Every component is that of a deformation.** -/
theorem surjective_bridgeComponent :
    Function.Surjective (bridgeComponent (V := V) hσ) := fun c => by
  obtain ⟨z, rfl⟩ := π₀.mk_surjective c
  obtain ⟨d, hd⟩ := exists_corresponds_deformation hσ z
  exact ⟨d, bridgeComponent_eq hσ hd⟩

/-- **It is natural in linear maps.** -/
theorem componentsFunctor_map_bridgeComponent
    (hD : SSet.leftFibrations (deformationsOver K Y σ).hom) {W : Type u} [AddCommGroup W]
    [Module k W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W] [IsScalarTower k K W]
    (ψ : V →ₗ[K] W) {d : ShiftDeformation K V σ} {d' : ShiftDeformation K W σ}
    (h : d'.IsPushforward (x := resolvedDGPoint d.point) d.map
      (resolutionProj _ ≫ coefficientMap ψ)) :
    (componentsFunctor hD).map ((suspendedModules K).map (ModuleCat.ofHom ψ))
        (bridgeComponent hσ d) = bridgeComponent hσ d' := by
  obtain ⟨z'', hz⟩ := Transports.exists_right hD
    (arrowClass ((suspendedModules K).map (ModuleCat.ofHom ψ)))
    (exists_corresponds hσ d).choose
  obtain ⟨d'', hd''⟩ := exists_corresponds_deformation hσ z''
  refine (componentsFunctor_map_mk hD _ hz).trans ((bridgeComponent_eq hσ hd'').symm.trans ?_)
  exact (bridgeComponent_eq_iff hσ).2 (rel_of_isPushforward
    ((exists_corresponds hσ d).choose_spec.isPushforward_of_transports hd'' hz) h)

end Field

end LanglandsSpectral

end

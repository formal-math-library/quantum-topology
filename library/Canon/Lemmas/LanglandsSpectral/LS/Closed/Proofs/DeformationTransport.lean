import Canon.Lemmas.LanglandsSpectral.LS.Bridge.SquareTransport
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.CylinderPoints
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.SemilinearSquares
import Canon.Lemmas.LanglandsSpectral.LS.Closed.StepCylinder
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspensionComponents
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Pushforwards of glued deformations

Let a semilinear map of coefficients along `γ : T ⟶ K` and a square of points at the apex over
its cylinder of augmentations be given.  A deformation glued from the start of the square then
has a pushforward glued from its end.

## Main definitions and results

* `LanglandsSpectral.algebraCylinder`, with its sides;
* `LanglandsSpectral.π₀_mk_eq_of_deformationPath`, `LanglandsSpectral.exists_evalTo_eq`;
* `LanglandsSpectral.exists_isPushforward_of_gluedSquare`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (mapπ₀ π₀ hoObj edgeClass ι₀ ι₁)

noncomputable section

namespace LanglandsSpectral

section Cylinder

variable {k : Type u} [CommRing k] {J : Type} [SmallCategory J] {T K : CommAlgCat.{u} k}
  {S : J ⥤ SimplicialObject (ModuleCat.{u} T)} {S' : J ⥤ SimplicialObject (ModuleCat.{u} K)}
  (γ : T ⟶ K)
  (φ : S ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T) ⟶
    S' ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K))
  (hφ : ∀ c, φ.app c ≫ (simplicialAugmentation K).app _ =
    (simplicialAugmentation T).app _ ≫ (Functor.const _).map γ)

/-- A map of algebras, as a path of animated algebras. -/
abbrev algebraPath : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  SSet.yonedaEquiv.symm (nerve.edgeMk ((Functor.const SimplexCategoryᵒᵖ).map γ)).edge ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k

/-- The start of the path is the source. -/
theorem const_zero_algebraPath :
    SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ algebraPath γ =
      SSet.const (constantPoint T) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
    (ComposableArrows.ext₀ rfl)

/-- The end of the path is the target. -/
theorem const_one_algebraPath :
    SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ algebraPath γ =
      SSet.const (constantPoint K) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app _)
    (ComposableArrows.ext₀ rfl)

/-- The cylinder of augmentations of a map of square-zero extensions over a map of algebras. -/
def algebraCylinder :
    (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ nerve (AsSmall.{u + 1} J)) ⟶
      animatedAlgebras k :=
  stepCylinder φ ((Functor.const SimplexCategoryᵒᵖ).map γ) (diagramAugmentation S)
      (diagramAugmentation S') (NatTrans.ext (funext hφ)) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k

/-- Its end is the path. -/
theorem whiskerLeft_one_algebraCylinder :
    (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ algebraCylinder γ φ hφ =
      fst _ _ ≫ algebraPath γ := by
  rw [algebraCylinder, ← Category.assoc, whiskerLeft_one_stepCylinder, Category.assoc]

/-- It starts at the augmentations over the source. -/
theorem intervalEnd_zero_algebraCylinder :
    intervalEnd 0 _ ≫ algebraCylinder γ φ hφ = augmentationFamily (moduleDiagram S) := by
  rw [algebraCylinder, ← Category.assoc, intervalEnd_zero_stepCylinder,
    augmentationFamily_moduleDiagram]

/-- It ends at the augmentations over the target. -/
theorem intervalEnd_one_algebraCylinder :
    intervalEnd 1 _ ≫ algebraCylinder γ φ hφ = augmentationFamily (moduleDiagram S') := by
  rw [algebraCylinder, ← Category.assoc, intervalEnd_one_stepCylinder,
    augmentationFamily_moduleDiagram]

/-- Before the augmentations, at an object, it is the component. -/
theorem vertex_algebraCylinder (j : J) :
    SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j)))) ≫ algebraCylinder γ φ hφ) =
      ((nerve.edgeMk (φ.app j)).map (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
  rw [algebraCylinder, ← Category.assoc, vertex_stepCylinder, SSet.yonedaEquiv_comp,
    Equiv.apply_symm_apply]
  rfl

end Cylinder

section Components

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y : Prestack k} {σ : Y.points _⦋0⦌}

/-- The value of maps over the base out of a vertex is an isomorphism with the fibre. -/
theorem isIso_evalTo_vertex {M : SimplicialObject (ModuleCat.{u} K)}
    {e : (Δ[0] : SSet.{u + 1}) ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {t : (Δ[0] : SSet.{u + 1}) _⦋0⦌} (ht : e.app _ t = moduleVertex M) :
    IsIso (mapOver.evalTo (deformationsOver K Y σ).hom ht) := by
  have h₁ : (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₂ : 𝟙 _ ≫ SSet.const (moduleVertex M) = e := by
    rw [← mapOver.const_comp_eq ht, ← Category.assoc, h₁, Category.id_comp, Category.id_comp]
  have : IsIso (mapOver.precomp (SSet.const t) (mapOver.const_comp_eq ht)
      (deformationsOver K Y σ).hom) := by
    refine ⟨mapOver.precomp (𝟙 _) h₂ _, ?_, ?_⟩ <;>
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_ <;>
    change _ ▷ _ ≫ _ ▷ _ ≫ x.1 = x.1 <;>
    rw [h₁, id_whiskerRight, Category.id_comp, Category.id_comp]
  exact IsIso.comp_isIso

/-- The value of maps over the base out of a vertex is bijective on components. -/
theorem bijective_evalTo_vertex {M : SimplicialObject (ModuleCat.{u} K)}
    {e : (Δ[0] : SSet.{u + 1}) ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {t : (Δ[0] : SSet.{u + 1}) _⦋0⦌} (ht : e.app _ t = moduleVertex M) :
    Function.Bijective (mapπ₀ (mapOver.evalTo (deformationsOver K Y σ).hom ht)) :=
  have := isIso_evalTo_vertex (Y := Y) (σ := σ) ht
  (HigherCat.isWeakEquivalence_of_isIso _).bijective_mapπ₀

/-- Every deformation is the value at a vertex of a family. -/
theorem exists_evalTo_eq {M : SimplicialObject (ModuleCat.{u} K)}
    {e : (Δ[0] : SSet.{u + 1}) ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {t : (Δ[0] : SSet.{u + 1}) _⦋0⦌} (ht : e.app _ t = moduleVertex M)
    (z : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌) :
    ∃ x, (mapOver.evalTo (deformationsOver K Y σ).hom ht).app _ x = z :=
  have := isIso_evalTo_vertex (Y := Y) (σ := σ) ht
  ⟨(inv (mapOver.evalTo (deformationsOver K Y σ).hom ht)).app _ z, ConcreteCategory.congr_hom
    (NatTrans.congr_app (IsIso.inv_hom_id (mapOver.evalTo (deformationsOver K Y σ).hom ht))
      (op ⦋0⦌)) z⟩

/-- Deformations with one path are in one component. -/
theorem π₀_mk_eq_of_deformationPath (hσ : Y.proj.app _ σ = pointVertex K)
    {M : SimplicialObject (ModuleCat.{u} K)}
    {z z' : (moduleFibre (deformationsOver K Y σ) M) _⦋0⦌}
    (h : deformationPath z = deformationPath z') : π₀.mk z = π₀.mk z' := by
  refine (π₀_mk_eq_iff_exists_square hσ z z').2 ⟨fst _ _ ≫ deformationPath z, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, deformationPath_proj]
  · exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  · exact ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).trans h
  · refine (lift_fst_assoc _ _ _).trans ?_
    rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})),
      Category.assoc, deformationPath_end, SSet.comp_const]

/-- Families at a vertex with one path are in one component. -/
theorem π₀_mk_eq_of_deformationPath_evalTo (hσ : Y.proj.app _ σ = pointVertex K)
    {M : SimplicialObject (ModuleCat.{u} K)}
    {e : (Δ[0] : SSet.{u + 1}) ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {t : (Δ[0] : SSet.{u + 1}) _⦋0⦌} (ht : e.app _ t = moduleVertex M)
    {x x' : (mapOver e (deformationsOver K Y σ).hom) _⦋0⦌}
    (h : deformationPath ((mapOver.evalTo (deformationsOver K Y σ).hom ht).app _ x) =
      deformationPath ((mapOver.evalTo (deformationsOver K Y σ).hom ht).app _ x')) :
    π₀.mk x = π₀.mk x' :=
  (bijective_evalTo_vertex ht).1 ((SSet.mapπ₀_mk _ x).trans
    ((π₀_mk_eq_of_deformationPath hσ h).trans (SSet.mapπ₀_mk _ x').symm))

end Components

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {T K : CommAlgCat.{u} k} {γ : T ⟶ K}
  {V V' : Type u} [AddCommGroup V] [Module k V] [Module T V] [Module Tᵐᵒᵖ V]
  [IsCentralScalar T V] [IsScalarTower k T V] [AddCommGroup V'] [Module k V'] [Module K V']
  [Module Kᵐᵒᵖ V'] [IsCentralScalar K V'] [IsScalarTower k K V'] {ψ : V →+ V'}
  (hψ : ∀ (t : T) (v : V), ψ (t • v) = γ.hom t • ψ v)

/-- The semilinear map of an additive one. -/
abbrev coefficientHom : ModuleCat.of T V ⟶ (scalarsAlong γ).obj (ModuleCat.of K V') :=
  semilinearHom (γ := γ) { ψ with map_smul' := hψ }

variable (T V) in
/-- The square of paths of the constant module. -/
abbrev constantSquare : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} T) :=
  (moduleSquares T).flip.obj ((Functor.const SimplexCategoryᵒᵖ).obj (ModuleCat.of T V))

omit [Algebra ℚ k] in
/-- A vertex of a shape goes to its module. -/
theorem shapeVertex_moduleDiagram {j : WithInitial WalkingCospan}
    {v : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) _⦋0⦌}
    (hv : v = ComposableArrows.mk₀ (AsSmall.up.obj j))
    (S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} T))
    (t : (Δ[0] : SSet.{u + 1}) _⦋0⦌) :
    (SSet.const (X := Δ[0]) v ≫ moduleDiagram S).app _ t = moduleVertex (S.obj j) := by
  subst hv
  exact (congrArg ((moduleDiagram S).app _) (SSet.const_app_vertex _ _)).trans
    (moduleDiagram_app_mk₀ S j)

variable {Y X U W : Prestack k} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g)
  {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσY : Y.proj.app _ σY = pointVertex T)
  (hσX : X.proj.app _ σX = pointVertex T) (hσU : U.proj.app _ σU = pointVertex T)
  (hσW : W.proj.app _ σW = pointVertex T)
  {τY : Y.points _⦋0⦌} {τX : X.points _⦋0⦌} {τU : U.points _⦋0⦌} {τW : W.points _⦋0⦌}
  (ha' : a.left.app _ τY = τX) (hc' : c.left.app _ τY = τU) (hf' : f.left.app _ τX = τW)
  (hg' : g.left.app _ τU = τW) (hτY : Y.proj.app _ τY = pointVertex K)
  (hτX : X.proj.app _ τX = pointVertex K) (hτU : U.proj.app _ τU = pointVertex K)
  (hτW : W.proj.app _ τW = pointVertex K)
  (ε : SSet.Edge σY τY)
  (hε : Y.proj.app _ ε.edge = ((nerve.edgeMk ((Functor.const SimplexCategoryᵒᵖ).map γ)).map
    (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge)

include hσY hσX hσU hσW hτY hτX hτU hτW hε in
/-- **A glued deformation has a pushforward glued from the end of a square at the apex.** -/
theorem exists_isPushforward_of_gluedSquare
    {vt : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    {x : (((deformationsSquare T h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      (constantSquare T V))).obj overlapCorner).obj (op apexShape)) _⦋0⦌}
    {x' : (((deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
      (constantSquare K V'))).obj overlapCorner).obj (op apexShape)) _⦋0⦌}
    (P : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ W.points)
    {φ : constantSquare T V ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
        (squareZeroOfModule T) ⟶
      constantSquare K V' ⋙ (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
        (squareZeroOfModule K)}
    (hφ : ∀ c, φ.app c ≫ (simplicialAugmentation K).app _ =
      (simplicialAugmentation T).app _ ≫ (Functor.const _).map γ)
    {β : (suspendedModules T).obj (ModuleCat.of T V) ⟶
      (suspendedModules K).obj (ModuleCat.of K V') ⋙ scalarsAlong γ}
    (hβ : suspendedGenerator (ModuleCat.of T V) ≫ β.app _ =
      coefficientHom hψ ≫ (scalarsAlong γ).map (suspendedGenerator (ModuleCat.of K V')))
    (hend : φ.app (WithInitial.of WalkingCospan.one) ≫ Functor.whiskerRight
        ((deloopedConstIso K).hom.app (ModuleCat.of K V')) (squareZeroOfModule K) =
      Functor.whiskerRight ((deloopedConstIso T).hom.app (ModuleCat.of T V))
        (squareZeroOfModule T) ≫ semilinearExtensions β)
    (hP : P ≫ W.proj = lift (snd _ _) (lift (fst _ _) (SSet.const squareApex)) ≫
      algebraCylinder γ φ hφ)
    (hPε : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ P =
      SSet.yonedaEquiv.symm ε.edge ≫ a.left ≫ f.left)
    (hP₀ : ι₀ ≫ P = deformationPath ((mapOver.evalTo (deformationsOver T W σW).hom
      (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare T V) vt)).app _ x))
    (hP₁ : ι₁ ≫ P = deformationPath ((mapOver.evalTo (deformationsOver K W τW).hom
      (shapeVertex_moduleDiagram (j := WithInitial.star) rfl (constantSquare K V') vt)).app _ x'))
    {z : π₀ (((deformationsSquare T h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      (constantSquare T V))).obj gluedCorner).obj (op endShape))}
    (hz : IsGluedFrom (deformationsSquare T h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      (constantSquare T V))) (π₀.mk x) z)
    (hD : SSet.leftFibrations (deformationsOver T Y σY).hom)
    (hD' : SSet.leftFibrations (deformationsOver K Y τY).hom)
    {d : ShiftDeformation T V σY}
    {w : (moduleFibre (deformationsOver T Y σY)
      ((suspendedModules T).obj (ModuleCat.of T V))) _⦋0⦌}
    (hd : Corresponds d w)
    (hw : (componentsFunctor hD).map ((deloopedConstIso T).hom.app (ModuleCat.of T V))
      (mapπ₀ (mapOver.evalTo (deformationsOver T Y σY).hom
        (shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
          (ComposableArrows.ext₀ rfl) (constantSquare T V) vt)) z) = π₀.mk w) :
    ∃ (z' : π₀ (((deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        (constantSquare K V'))).obj gluedCorner).obj (op endShape)))
      (d' : ShiftDeformation K V' τY)
      (w' : (moduleFibre (deformationsOver K Y τY)
        ((suspendedModules K).obj (ModuleCat.of K V'))) _⦋0⦌),
      IsGluedFrom (deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        (constantSquare K V'))) (π₀.mk x') z' ∧ Corresponds d' w' ∧
      (componentsFunctor hD').map ((deloopedConstIso K).hom.app (ModuleCat.of K V'))
        (mapπ₀ (mapOver.evalTo (deformationsOver K Y τY).hom
          (shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
            (ComposableArrows.ext₀ rfl) (constantSquare K V') vt)) z') = π₀.mk w' ∧
      d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ edgeClass ε)
        (resolutionProj _ ≫ shiftNat γ.hom ψ hψ 1) := by
  let εY : Over.mk (algebraPath γ) ⟶ Y.obj := Over.homMk (SSet.yonedaEquiv.symm ε.edge) (by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    refine hε.trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    rw [Equiv.apply_symm_apply]
    rfl)
  have hεT : εY.left.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = σY :=
    SSet.Edge.yonedaEquiv_symm_app_zero ε
  have hεK : εY.left.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = τY :=
    SSet.Edge.yonedaEquiv_symm_app_one ε
  have hp₀ := const_zero_algebraPath γ
  have hp₁ := const_one_algebraPath γ
  have hGe := whiskerLeft_one_algebraCylinder γ φ hφ
  have hG₀ := intervalEnd_zero_algebraCylinder γ φ hφ
  have hG₁ := intervalEnd_one_algebraCylinder γ φ hφ
  obtain ⟨xc, zc, hxc, hzc, hglue⟩ := exists_isGluedFrom_changeOfAlgebra (algebraPath γ) hp₀ hp₁
    (algebraCylinder γ φ hφ) hGe hG₀ hG₁ h εY ha hc hf hg hσY hσX hσU hσW hεT ha' hc' hf' hg'
    hτY hτX hτU hτW hεK hz
  obtain ⟨q, hq⟩ := exists_squareOfPoint_eq (algebraPath γ) (algebraCylinder γ φ hφ) hGe
    (Under.mk (εY ≫ a ≫ f)) P hP hPε
  let r := stepTo (algebraPath γ) hp₀ (algebraCylinder γ φ hφ) hGe hG₀ h εY ha hc hf hg hσY hσX
    hσU hσW hεT
  let r' := stepTo (algebraPath γ) hp₁ (algebraCylinder γ φ hφ) hGe hG₁ h εY ha' hc' hf' hg'
    hτY hτX hτU hτW hεK
  have hside := stepTo_deformationsToRelative (algebraPath γ) hp₀ (algebraCylinder γ φ hφ) hGe hG₀
    h εY ha hc hf hg hσY hσX hσU hσW hεT
  have hside' := stepTo_deformationsToRelative (algebraPath γ) hp₁ (algebraCylinder γ φ hφ) hGe
    hG₁ h εY ha' hc' hf' hg' hτY hτX hτU hτW hεK
  have hx : mapπ₀ ((r.app overlapCorner).app (op apexShape)) (π₀.mk q) = π₀.mk x :=
    (SSet.mapπ₀_mk _ q).trans (π₀_mk_eq_of_deformationPath_evalTo hσW _
      ((squareOfPoint_side _ _ hGe hp₀ hG₀ (εY ≫ a ≫ f) hσW
        (pathPoint_comp_left_overlap _ hp₀ εY ha hf hεT) q _
        (hside overlapCorner (op apexShape) q) _).symm.trans
          ((congrArg (lift (𝟙 _) (SSet.const _) ≫ ·) hq).trans hP₀)))
  have hx' : mapπ₀ ((r'.app overlapCorner).app (op apexShape)) (π₀.mk q) = π₀.mk x' :=
    (SSet.mapπ₀_mk _ q).trans (π₀_mk_eq_of_deformationPath_evalTo hτW _
      ((squareOfPoint_side _ _ hGe hp₁ hG₁ (εY ≫ a ≫ f) hτW
        (pathPoint_comp_left_overlap _ hp₁ εY ha' hf' hεK) q _
        (hside' overlapCorner (op apexShape) q) _).symm.trans
          ((congrArg (lift (𝟙 _) (SSet.const _) ≫ ·) hq).trans hP₁)))
  obtain rfl : xc = π₀.mk q := (isWeakEquivalence_stepTo_start (algebraPath γ) hp₀
    (algebraCylinder γ φ hφ) hGe hG₀ h εY ha hc hf hg hσY hσX hσU hσW hεT overlapCorner
    (op apexShape)).bijective_mapπ₀.1 (hxc.trans hx.symm)
  obtain ⟨q', rfl⟩ := π₀.mk_surjective zc
  replace hglue := (congrArg (fun c => IsGluedFrom _ c _) hx').mp hglue
  obtain ⟨w', hw'⟩ := π₀.mk_surjective ((componentsFunctor hD').map
    ((deloopedConstIso K).hom.app (ModuleCat.of K V')) (mapπ₀ (mapOver.evalTo
      (deformationsOver K Y τY).hom (shapeVertex_moduleDiagram
        (j := WithInitial.of WalkingCospan.one) (ComposableArrows.ext₀ rfl)
        (constantSquare K V') vt)) (mapπ₀ ((r'.app gluedCorner).app (op endShape)) (π₀.mk q'))))
  obtain ⟨d', hd'⟩ := exists_corresponds_deformation hτY w'
  refine ⟨_, d', w', hglue, hd', hw'.symm, ?_⟩
  rw [← hzc] at hw
  replace hw := (congrArg ((componentsFunctor hD).map ((deloopedConstIso T).hom.app _))
    ((congrArg (mapπ₀ _) (SSet.mapπ₀_mk _ q')).trans (SSet.mapπ₀_mk _ _))).symm.trans hw
  replace hw' := hw'.trans (congrArg ((componentsFunctor hD').map ((deloopedConstIso K).hom.app _))
    ((congrArg (mapπ₀ _) (SSet.mapπ₀_mk _ q')).trans (SSet.mapπ₀_mk _ _)))
  let H := squareOfPoint (algebraPath γ) (algebraCylinder γ φ hφ) hGe (Under.mk εY) q'
  obtain ⟨η, hη, hm⟩ := exists_startEdge_of_transports (f := (deloopedConstIso T).hom.app _)
    (f' := (deloopedConstIso K).hom.app _) (exists_transports_of_map_eq hD _ hw)
    (exists_transports_of_map_eq hD' _ hw'.symm) H
    (squareOfPoint_side _ _ hGe hp₀ hG₀ εY hσY (pathPoint_comp_left _ hp₀ εY hεT) q' _
      (hside gluedCorner (op endShape) q') _)
    (squareOfPoint_side _ _ hGe hp₁ hG₁ εY hτY (pathPoint_comp_left _ hp₁ εY hεK) q' _
      (hside' gluedCorner (op endShape) q') _)
    ε (squareOfPoint_end _ _ hGe (Under.mk εY) q') (F := φ.app (WithInitial.of WalkingCospan.one))
    (by
      refine Eq.trans ?_ (vertex_algebraCylinder γ φ hφ (WithInitial.of WalkingCospan.one))
      refine congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·)
        (squareOfPoint_proj (algebraPath γ) (algebraCylinder γ φ hφ) hGe (Under.mk εY) q')).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
      ext n y <;> rfl)
    (G := semilinearExtensions β) hend
  exact hd.isPushforward_semilinear hψ β
    (fun v => congr($hβ v)) hd' η hη _ hm

end LanglandsSpectral

end

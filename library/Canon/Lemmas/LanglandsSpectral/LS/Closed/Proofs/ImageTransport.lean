import Canon.Lemmas.LanglandsSpectral.LS.Bridge.StackImage
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationTransport
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluedImage
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.GluedDeformations

/-!
# Glued deformations along paths from images

Let a map of squares of prestacks take the point `σ'` of the first glued prestack to a point that
is joined to `σ` by a path over the identity of `K`. A deformation glued at `σ'` from a component
whose image is joined along the path to `w` then has as its image at `σ` one glued from `w`.

## Main results

* `LanglandsSpectral.exists_isGluedFrom_isImage`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (hoObj edgeClass leftFibrations mapπ₀)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- The augmentations at a vertex of a diagram of modules. -/
theorem lift_const_augmentationFamily {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
    {T : SSet.{u + 1}} {e : T ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {M : SimplicialObject (ModuleCat.{u} K)} {t : T _⦋0⦌} (ht : e.app _ t = moduleVertex M) :
    lift (𝟙 _) (SSet.const t) ≫ augmentationFamily e = augmentationPath M := by
  rw [augmentationFamily, MonoidalClosed.uncurry_natural_left, augmentationPath,
    lift_whiskerLeft_assoc, SSet.const_comp, ht]

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {V : Type u} [AddCommGroup V]
  [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]
  {Y X U W Y' X' U' W' : Prestack k} {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌} {σY' : Y'.points _⦋0⦌} {σX' : X'.points _⦋0⦌}
  {σU' : U'.points _⦋0⦌} {σW' : W'.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  {a' : Y'.obj ⟶ X'.obj} {c' : Y'.obj ⟶ U'.obj} {f' : X'.obj ⟶ W'.obj} {g' : U'.obj ⟶ W'.obj}
  {F : Y' ⟶ Y} {φX : X'.obj ⟶ X.obj} {φU : U'.obj ⟶ U.obj} {φW : W'.obj ⟶ W.obj}

/-- **Gluing along a path from an image**: if the image of the class of a glued deformation is
joined along a path over the identity of `K` to `w`, the image of the deformation along the path is
glued from `w`. -/
theorem exists_isGluedFrom_isImage (h : a ≫ f = c ≫ g) (ha : a.left.app _ σY = σX)
    (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW) (hg : g.left.app _ σU = σW)
    (hσ : Y.proj.app _ σY = constantVertex K) (h' : a' ≫ f' = c' ≫ g')
    (ha' : a'.left.app _ σY' = σX') (hc' : c'.left.app _ σY' = σU') (hf' : f'.left.app _ σX' = σW')
    (hg' : g'.left.app _ σU' = σW') (hσ' : Y'.proj.app _ σY' = constantVertex K)
    (hl : a' ≫ φX = F.hom ≫ a) (hr : c' ≫ φU = F.hom ≫ c) (hl' : f' ≫ φW = φX ≫ f)
    (hr' : g' ≫ φW = φU ≫ g) (ε : Edge ((Hom.points F).app _ σY') σY)
    (hε : Y.proj.app _ ε.edge = (animatedAlgebras k).σ 0 (pointVertex K))
    {d' : ShiftDeformation K V σY'} {d : ShiftDeformation K V σY}
    (hd : d'.IsImage F (edgeClass ε) d)
    {x' : π₀ (((deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))).obj
        overlapCorner).obj (op apexShape))}
    {z' : π₀ (((deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))).obj
        gluedCorner).obj (op endShape))}
    (hz' : IsGluedFrom (deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))) x' z')
    {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
    (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj (ModuleCat.of K V)))).app _ va =
        objectVertex ((constModules K).obj (ModuleCat.of K V)))
    (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
      ((constModules K).obj (ModuleCat.of K V)))).app _ ve =
        objectVertex ((deloopingFunctor K).obj ((constModules K).obj (ModuleCat.of K V))))
    (hd' : (componentsFunctor (leftFibrations_deformationsOver hσ')).map
        ((deloopedConstIso K).hom.app (ModuleCat.of K V))
        (mapπ₀ (mapOver.evalTo (deformationsOver K Y' σY').hom hve) z') = bridgeComponent hσ' d')
    {w' : (moduleFibre (deformationsOver K W' σW') ((constModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    (hw' : mapπ₀ (mapOver.evalTo (deformationsOver K W' σW').hom hva) x' = π₀.mk w')
    {w : (moduleFibre (deformationsOver K W σW) ((constModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    (H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ W.points)
    (hH : H ≫ W.proj = fst _ _ ≫ augmentationPath ((constModules K).obj (ModuleCat.of K V)))
    (h₀ : ι₀ ≫ H = deformationPath w' ≫ φW.left) (h₁ : ι₁ ≫ H = deformationPath w)
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ε.edge ≫ (a ≫ f).left) :
    ∃ (x : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))).obj
        overlapCorner).obj (op apexShape)))
      (z : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
      ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))).obj
        gluedCorner).obj (op endShape))),
      IsGluedFrom (deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K V))))) x z ∧
      mapπ₀ (mapOver.evalTo (deformationsOver K W σW).hom hva) x = π₀.mk w ∧
      (componentsFunctor (leftFibrations_deformationsOver hσ)).map
          ((deloopedConstIso K).hom.app (ModuleCat.of K V))
          (mapπ₀ (mapOver.evalTo (deformationsOver K Y σY).hom hve) z) = bridgeComponent hσ d := by
  let M := (constModules K).obj (ModuleCat.of K V)
  let e := moduleDiagram ((moduleSquares K).flip.obj M)
  let σ₁ := F.hom.left.app _ σY'
  let p : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const (constantPoint K)
  let G : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗
      (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1})) ⟶ animatedAlgebras k :=
    snd _ _ ≫ augmentationFamily e
  have hp : ∀ i : Fin 2, SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) ≫ p =
      SSet.const (constantPoint K) := fun i => SSet.comp_const _ _
  have hG : ∀ i : Fin 2, intervalEnd i _ ≫ G = augmentationFamily e := fun i =>
    lift_snd_assoc _ _ _
  have hGend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ G = fst _ _ ≫ p := by
    rw [whiskerLeft_snd_assoc, intervalEnd_augmentationFamily, SSet.comp_const, SSet.comp_const]
  have hεe : SSet.yonedaEquiv.symm ε.edge ≫ Y.proj = p := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hε.trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (animatedAlgebras k).map φ.op (pointVertex K))
      (SimplexCategory.isTerminalZero.hom_ext _ _)))
  let εs : Over.mk p ⟶ Y.obj := Over.homMk (SSet.yonedaEquiv.symm ε.edge) hεe
  have hεv : ∀ i : Fin 2, εs.left.app _ (stdSimplex.obj₀Equiv.symm i) =
      Y.points.δ i.rev ε.edge := fun i => by
    show (SSet.yonedaEquiv.symm ε.edge).app _ (stdSimplex.obj₀Equiv.symm i) = _
    rw [← SSet.yonedaEquiv_const ((SSet.yonedaEquiv.symm ε.edge).app _ _), ← SSet.const_comp,
      show SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm i) = stdSimplex.δ i.rev from
        SSet.yonedaEquiv.injective (by fin_cases i <;> ext j <;> fin_cases j <;> rfl),
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hε₀ : εs.left.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = σ₁ :=
    (hεv 0).trans ε.src_eq
  have hε₁ : εs.left.app _ (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = σY :=
    (hεv 1).trans ε.tgt_eq
  have happ : ∀ {P Q : Prestack k} {u v : P.obj ⟶ Q.obj} (_ : u = v) (y : P.points _⦋0⦌),
      u.left.app _ y = v.left.app _ y := fun h y => by rw [h]
  have hσ₁ : Y.proj.app _ σ₁ = pointVertex K := proj_map_eq_constantVertex F hσ'
  have hX : φX.left.app _ σX' = a.left.app _ σ₁ := ha' ▸ happ hl σY'
  have hU : φU.left.app _ σU' = c.left.app _ σ₁ := hc' ▸ happ hr σY'
  have hW : φW.left.app _ σW' = f.left.app _ (a.left.app _ σ₁) :=
    hf' ▸ (happ hl' σX').trans (congrArg (f.left.app _) hX)
  have hg₁ : g.left.app _ (c.left.app _ σ₁) = f.left.app _ (a.left.app _ σ₁) :=
    (happ h σ₁).symm
  have hσX₁ : X.proj.app _ (a.left.app _ σ₁) = pointVertex K := proj_app_map rfl hσ₁
  have hσW₁ : W.proj.app _ (f.left.app _ (a.left.app _ σ₁)) = pointVertex K :=
    proj_app_map rfl hσX₁
  have hσX : X.proj.app _ σX = pointVertex K := proj_app_map ha hσ
  have hσW : W.proj.app _ σW = pointVertex K := proj_app_map hf hσX
  have hz := hz'.image h' ha' hc' hf' hg' h rfl rfl rfl hg₁ (φY := F.hom)
    (σY := σY') (σY' := σ₁) rfl hX hU hW hl hr hl' hr' e
  obtain ⟨xc, zc, hxc, hzc, hglued⟩ := exists_isGluedFrom_changeOfAlgebra (τY := σY) (τX := σX)
    (τU := σU) (τW := σW) p (hp 0) (hp 1) G hGend (hG 0) (hG 1) h εs rfl rfl rfl hg₁ hσ₁ hσX₁
    (proj_app_map rfl hσ₁) hσW₁ hε₀ ha hc hf hg hσ hσX (proj_app_map hc hσ) hσW hε₁ hz
  let r₀ := stepTo p (hp 0) G hGend (hG 0) h εs rfl rfl rfl hg₁ hσ₁ hσX₁
    (proj_app_map rfl hσ₁) hσW₁ hε₀
  let r₁ := stepTo p (hp 1) G hGend (hG 1) h εs ha hc hf hg hσ hσX (proj_app_map hc hσ) hσW hε₁
  refine ⟨_, _, hglued, ?_, ?_⟩
  · have hapex : e.app _ squareApex = moduleVertex M :=
      hva
    have hP : H ≫ W.proj = lift (snd _ _) (lift (fst _ _) (SSet.const squareApex)) ≫ G := by
      rw [hH, ← lift_const_augmentationFamily hapex, lift_snd_assoc, ← Category.assoc, comp_lift,
        Category.comp_id, SSet.comp_const]
    obtain ⟨wc, hwc⟩ := exists_squareOfPoint_eq p G hGend (Under.mk (εs ≫ a ≫ f)) H hP hend
    have hside₀ := stepTo_deformationsToRelative p (hp 0) G hGend (hG 0) h εs rfl rfl rfl hg₁ hσ₁
      hσX₁ (proj_app_map rfl hσ₁) hσW₁ hε₀ overlapCorner (op apexShape) wc
    have hside₁ := stepTo_deformationsToRelative p (hp 1) G hGend (hG 1) h εs ha hc hf hg hσ hσX
      (proj_app_map hc hσ) hσW hε₁ overlapCorner (op apexShape) wc
    have hend₀ := squareOfPoint_side p G hGend (hp 0) (hG 0) (εs ≫ a ≫ f) hσW₁
      (pathPoint_comp_left_overlap p (hp 0) εs rfl rfl hε₀) wc _ hside₀ hva
    have hend₁ := squareOfPoint_side p G hGend (hp 1) (hG 1) (εs ≫ a ≫ f) hσW
      (pathPoint_comp_left_overlap p (hp 1) εs ha hf hε₁) wc _ hside₁ hva
    rw [hwc] at hend₀ hend₁
    obtain rfl : xc = π₀.mk wc := by
      refine (isWeakEquivalence_stepTo_start p (hp 0) G hGend (hG 0) h εs rfl rfl rfl hg₁ hσ₁ hσX₁
        (proj_app_map rfl hσ₁) hσW₁ hε₀ overlapCorner (op apexShape)).bijective_mapπ₀.1 ?_
      refine (bijective_evalTo_vertex hva).1 ?_
      refine (congrArg (mapπ₀ _) hxc).trans (Eq.trans ?_ ((congrArg (mapπ₀ _)
        (SSet.mapπ₀_mk _ wc)).trans (SSet.mapπ₀_mk _ _)).symm)
      refine ((SSet.mapπ₀_comp_apply _ _ x').symm.trans ((congrArg (fun m => mapπ₀ m x')
        (mapOver.postcomp_evalTo (q' := (deformationsOver K W _).hom) _
          (deformationsMap (K := K) φW hW).left (Over.w _) hva)).trans
            (SSet.mapπ₀_comp_apply _ _ x'))).trans ?_
      refine ((congrArg (mapπ₀ _) hw').trans (SSet.mapπ₀_mk _ _)).trans ?_
      exact π₀_mk_eq_of_deformationPath hσW₁
        ((deformationPath_overFibreMap φW hW w').trans (h₀.symm.trans hend₀))
    refine ((congrArg (mapπ₀ _) (SSet.mapπ₀_mk _ wc)).trans (SSet.mapπ₀_mk _ _)).trans ?_
    exact π₀_mk_eq_of_deformationPath hσW (hend₁.symm.trans h₁)
  · have := animatedAlgebras.quasicategory k
    have := Y.property.innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    obtain ⟨q, rfl⟩ := π₀.mk_surjective zc
    let iso := (deloopedConstIso K).app (ModuleCat.of K V)
    let P := squareOfPoint p G hGend (Under.mk εs) q
    have hP : P ≫ Y.proj = fst _ _ ≫ augmentationPath ((deloopingFunctor K).obj M) := by
      refine (squareOfPoint_proj p G hGend (Under.mk εs) q).trans ?_
      rw [← lift_const_augmentationFamily (hve :), lift_snd_assoc, ← Category.assoc, comp_lift,
        Category.comp_id, SSet.comp_const]
      rfl
    have hP₀ := squareOfPoint_side p G hGend (hp 0) (hG 0) εs hσ₁
      (pathPoint_comp_left p (hp 0) εs hε₀) q _ (stepTo_deformationsToRelative p (hp 0) G hGend
        (hG 0) h εs rfl rfl rfl hg₁ hσ₁ hσX₁ (proj_app_map rfl hσ₁) hσW₁ hε₀ gluedCorner
        (op endShape) q) hve
    have hP₁ := squareOfPoint_side p G hGend (hp 1) (hG 1) εs hσ
      (pathPoint_comp_left p (hp 1) εs hε₁) q _ (stepTo_deformationsToRelative p (hp 1) G hGend
        (hG 1) h εs ha hc hf hg hσ hσX (proj_app_map hc hσ) hσW hε₁ gluedCorner (op endShape) q)
        hve
    let v' := (exists_corresponds hσ' d').choose
    let w₁ := (overFibreMap (deformationsMap (K := K) F.hom (rfl : _ = σ₁))
      (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))).app _ v'
    let z₁ := (mapOver.evalTo (deformationsOver K Y σ₁).hom hve).app _
      (((r₀.app gluedCorner).app (op endShape)).app _ q)
    let z₂ := (mapOver.evalTo (deformationsOver K Y σY).hom hve).app _
      (((r₁.app gluedCorner).app (op endShape)).app _ q)
    obtain ⟨w₂, hw₂⟩ := π₀.mk_surjective ((componentsFunctor
      (leftFibrations_deformationsOver hσ)).map iso.hom (π₀.mk z₂))
    have hw₁ : (componentsFunctor (leftFibrations_deformationsOver hσ₁)).map iso.hom (π₀.mk z₁) =
        π₀.mk w₁ := by
      refine Eq.trans (congrArg _ (Eq.trans ?_ ((congrArg (mapπ₀ _) hzc).trans
        (((SSet.mapπ₀_comp_apply _ _ z').symm.trans (congrArg (fun m => mapπ₀ m z')
          (mapOver.postcomp_evalTo (q' := (deformationsOver K Y σ₁).hom) _
            (deformationsMap (K := K) F.hom (rfl : _ = σ₁)).left (Over.w _) hve))).trans
              (SSet.mapπ₀_comp_apply _ _ z'))))) ?_
      · exact ((congrArg (mapπ₀ _) (SSet.mapπ₀_mk _ q)).trans (SSet.mapπ₀_mk _ _)).symm
      refine ((NatTrans.naturality_apply (componentsMap (leftFibrations_deformationsOver hσ')
        (leftFibrations_deformationsOver hσ₁) (deformationsMap (K := K) F.hom (rfl : _ = σ₁)))
          iso.hom _).symm.trans ?_)
      exact (congrArg _ hd').trans (componentsMap_app_mk _ _ _ _ v')
    obtain ⟨η, hη, hm⟩ := exists_startEdge_of_transports (f := iso.hom) (f' := iso.hom)
      (exists_transports_of_map_eq _ iso.hom hw₁) (exists_transports_of_map_eq _ iso.hom hw₂.symm) P
      hP₀ hP₁ ε (squareOfPoint_end p G hGend (Under.mk εs) q) (F := 𝟙 _) (G := 𝟙 _)
      (by
        rw [hP, lift_fst_assoc, show SSet.const (stdSimplex.obj₀Equiv.symm 0) =
            stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from
              SSet.yonedaEquiv.injective (by ext i; fin_cases i <;> rfl),
          Category.assoc, stdSimplex.yonedaEquiv_σ_comp, stdSimplex.yonedaEquiv_δ_comp,
          yonedaEquiv_augmentationPath]
        refine (congrArg ((animatedAlgebras k).σ 0) ((nerve.edgeMk (C := SimplicialObject
          (CommAlgCat.{u} k)) (show (deloopingFunctor K).obj M ⋙ squareZeroOfModule K ⟶
            constantSimplicialAlgebra K from (simplicialAugmentation K).app _)).map
              (animatedAlgebras.ofSimplicialAlgebraFunctor k)).src_eq).trans ?_
        refine Eq.trans ?_ ((congrArg Edge.edge ((congrArg
          (fun e : Edge _ _ => e.map (animatedAlgebras.ofSimplicialAlgebraFunctor k))
          (nerve.edgeMk_id ((deloopingFunctor K).obj M ⋙ squareZeroOfModule K))).trans
            (Edge.map_id _ _))).trans (Edge.id_edge _)).symm
        rfl)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
    obtain ⟨d₂, hd₂⟩ := exists_corresponds_deformation hσ w₂
    have hpath : SSet.yonedaEquiv (deformationPath w₁) =
        (Hom.points F).app _ (SSet.yonedaEquiv (deformationPath v')) :=
      (congrArg SSet.yonedaEquiv (deformationPath_overFibreMap F.hom rfl v')).trans
        (SSet.yonedaEquiv_comp _ _)
    have hstart : (Hom.points F).app _ (shiftStart v') = shiftStart w₁ :=
      (δ_naturality_apply (Hom.points F) 1 _).trans (congrArg (Y.points.δ 1) hpath.symm)
    obtain ⟨D, hD⟩ := TwoCells.exists_homMk_eq (edgeClass η ≫ edgeClass (deformationEdge w₂))
    have himage : d'.IsImage F (edgeClass ε) d₂ :=
      Corresponds.isImage (exists_corresponds hσ' d').choose_spec hd₂
        (η.ofEq hstart.symm rfl) hη
        ((edgeClass_triangle_of_edge_eq η (deformationEdge w₂) D (η.ofEq hstart.symm rfl)
          (deformationEdge w₂) (D.ofEq hstart.symm rfl) rfl rfl rfl hD.symm).trans
            (edgeClass_triangle_of_edge_eq (deformationEdge w₁) ε D
              ((deformationEdge v').map (Hom.points F)) ε (D.ofEq hstart.symm rfl) hpath rfl rfl
              (hm.symm.trans hD.symm)).symm)
    refine Eq.trans ?_ ((bridgeComponent_eq hσ hd₂).symm.trans
      ((bridgeComponent_eq_iff hσ).2 (rel_of_isPushforward himage hd)))
    refine Eq.trans (congrArg _ ?_) hw₂.symm
    exact (congrArg (mapπ₀ _) (SSet.mapπ₀_mk _ q)).trans (SSet.mapπ₀_mk _ _)

end LanglandsSpectral

end

import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComparison
import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DeformationImage

/-!
# The bridge along maps of stacks

A map of prestacks takes the path of a deformation to that of the image deformation, and the
deformations over the model that correspond to the two are images of one another.

## Main results

* `LanglandsSpectral.deformationPath_overFibreMap`;
* `LanglandsSpectral.Corresponds.isImage`, `LanglandsSpectral.Corresponds.isImage_deformationsMap`;
* `LanglandsSpectral.Corresponds.mk_eq_of_isImage`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open SSet.Truncated.HomotopyCategory (homMk_id)
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section Paths

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y Y' : Prestack k}
  {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌} {M : SimplicialObject (ModuleCat.{u} K)}
  (f : Y'.obj ⟶ Y.obj) (hf : f.left.app _ σ' = σ)

/-- A map takes the edges of deformations to those of the images. -/
theorem deformationEdges_deformationsMap :
    (Δ[1] : SSet.{u + 1}) ◁ overFibreMap (deformationsMap (K := K) f hf) (moduleVertex M) ≫
        deformationEdges M Y σ =
      deformationEdges M Y' σ' ≫ f.left := by
  rw [deformationEdges, deformationEdges, ← MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.uncurry_natural_right]
  refine congrArg MonoidalClosed.uncurry ?_
  erw [pullback.lift_fst_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% deformationsMap_ι]
  exact congrArg (_ ≫ _ ≫ ·) (pullback.lift_fst _ _ _)

/-- **A map takes the path of a deformation to that of its image.** -/
theorem deformationPath_overFibreMap (z : (moduleFibre (deformationsOver K Y' σ') M) _⦋0⦌) :
    deformationPath ((overFibreMap (deformationsMap (K := K) f hf) (moduleVertex M)).app _ z) =
      deformationPath z ≫ f.left := by
  rw [deformationPath, deformationPath, Category.assoc, ← deformationEdges_deformationsMap f hf,
    lift_whiskerLeft_assoc, SSet.const_comp]

end Paths

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y Y' : Prestack k} {F : Y' ⟶ Y} {σ : Y.points _⦋0⦌}
  {σ' : Y'.points _⦋0⦌} {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ}
  {d : ShiftDeformation K V σ} {d' : ShiftDeformation K V σ'}
  {z : (moduleFibre (deformationsOver K Y σ)
    ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
  {z' : (moduleFibre (deformationsOver K Y' σ')
    ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}

/-- **An edge from the image of a start to a start makes an image.** -/
theorem Corresponds.isImage (hd' : Corresponds d' z') (hd : Corresponds d z)
    (η : Edge ((Hom.points F).app _ (shiftStart z')) (shiftStart z))
    (hη : Y.proj.app _ η.edge = ((nerve.edgeMk (𝟙 (suspendedAlgebra K V))).map
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge)
    (hm : edgeClass η ≫ edgeClass (deformationEdge z) =
      imageClass (Hom.points F) (edgeClass (deformationEdge z')) ≫ m) :
    d'.IsImage F m d := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨g', hg', hgd'⟩ := hd'
  obtain ⟨g, hg, hgd⟩ := hd
  let φ := 𝟙 (resolvedAlgebra (squareZeroShift k K V 1)).1
  have hnat := shiftModelEdge_naturality K V (K' := K) (V' := V) (𝟙 _) φ
    ((Category.id_comp _).trans (Category.comp_id _).symm) (𝟙 (suspendedAlgebra K V))
    (by rw [cycleAlgebraMap_id, Category.id_comp, Category.comp_id])
  obtain ⟨G, hG, hGc⟩ := exists_edge_conj_left Y.property (g'.map (Hom.points F)) g
    (shiftModelEdge K V) (shiftModelEdge K V)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w F.hom) (op ⦋1⦌)) g'.edge).trans hg')
    hg (isIso_shiftModelEdge K V) η ((algebraEdge φ).map (toAnimated k)) _ hη hnat
  refine ⟨φ, G, Category.id_comp _, hG, ?_⟩
  rw [← hgd', ← hgd]
  refine Eq.trans ?_ (congrArg (· ≫ m) (imageClass_comp (Hom.points F) _ _)).symm
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hGc.symm).trans ?_))
  exact (Category.assoc _ _ _).trans
    ((congrArg (edgeClass (g'.map (Hom.points F)) ≫ ·) hm).trans (Category.assoc _ _ _).symm)

omit d z in
/-- **Deformations that correspond to a deformation and its image are images.** -/
theorem Corresponds.isImage_deformationsMap
    {d₁ : ShiftDeformation K V ((Hom.points F).app _ σ')} (hd' : Corresponds d' z')
    (hd : Corresponds d₁ ((overFibreMap (deformationsMap (K := K) F.hom rfl)
      (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))).app _ z')) :
    d'.IsImage F (𝟙 _) d₁ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  let z₁ := (overFibreMap (deformationsMap (K := K) F.hom rfl)
    (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))).app _ z'
  have hpath : SSet.yonedaEquiv (deformationPath z₁) =
      (Hom.points F).app _ (SSet.yonedaEquiv (deformationPath z')) :=
    (congrArg SSet.yonedaEquiv (deformationPath_overFibreMap F.hom rfl z')).trans
      (SSet.yonedaEquiv_comp _ _)
  have hstart : (Hom.points F).app _ (shiftStart z') = shiftStart z₁ :=
    (δ_naturality_apply (Hom.points F) 1 _).trans (congrArg (Y.points.δ 1) hpath.symm)
  have hproj : Y.proj.app _ (shiftStart z₁) = simplicialPoint (suspendedAlgebra K V) :=
    proj_shiftStart z₁
  refine Corresponds.isImage hd' hd ((Edge.id (shiftStart z₁)).ofEq hstart.symm rfl) ?_ ?_
  · exact (congrArg Edge.edge (Edge.map_id (shiftStart z₁) Y.proj)).trans
      ((congrArg (fun a => (Edge.id a).edge) hproj).trans
        (congrArg Edge.edge ((congrArg (fun e : Edge _ _ =>
          e.map (animatedAlgebras.ofSimplicialAlgebraFunctor k)) (nerve.edgeMk_id _)).trans
            (Edge.map_id _ _))).symm)
  · refine (edgeClass_triangle_of_edge_eq (Edge.id (shiftStart z₁)) (deformationEdge z₁)
      (deformationEdge z₁) ((Edge.id (shiftStart z₁)).ofEq hstart.symm rfl)
      (deformationEdge z₁) ((deformationEdge z').map (Hom.points F)) rfl rfl hpath
      ((congrArg (· ≫ _) (homMk_id _)).trans (Category.id_comp _))).trans ?_
    exact (Category.comp_id _).symm

omit d d' z z'

/-- **An image corresponds to the image deformation**, up to components. -/
theorem Corresponds.mk_eq_of_isImage {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k}
    {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
    [IsScalarTower k K V] {Y Y' : Prestack k} {F : Y' ⟶ Y} {σ' : Y'.points _⦋0⦌}
    (hσ' : Y'.proj.app _ σ' = constantVertex K) {d' : ShiftDeformation K V σ'}
    {d : ShiftDeformation K V ((Hom.points F).app _ σ')}
    {z' : (moduleFibre (deformationsOver K Y' σ')
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    {z : (moduleFibre (deformationsOver K Y ((Hom.points F).app _ σ'))
      ((suspendedModules K).obj (ModuleCat.of K V))) _⦋0⦌}
    (hd' : Corresponds d' z') (hd : Corresponds d z) (h : d'.IsImage F (𝟙 _) d) :
    π₀.mk z = π₀.mk ((overFibreMap (deformationsMap (K := K) F.hom rfl)
      (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))).app _ z') := by
  have hσ := proj_map_eq_constantVertex F hσ'
  obtain ⟨d₁, hd₁⟩ := exists_corresponds_deformation hσ
    ((overFibreMap (deformationsMap (K := K) F.hom rfl)
      (moduleVertex ((suspendedModules K).obj (ModuleCat.of K V)))).app _ z')
  exact (Corresponds.rel_iff hσ hd hd₁).1
    (rel_of_isPushforward h (Corresponds.isImage_deformationsMap hd' hd₁))

end LanglandsSpectral

end

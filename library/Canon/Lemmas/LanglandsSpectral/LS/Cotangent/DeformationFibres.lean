import Canon.Lemmas.DerivedGeometry.CotangentSpacePoint
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations

/-!
# The fibres of deformations as relative fibres

The deformations of a point `σ` over a simplicial module `M` are the maps over the augmentation
`K ⊕ M ⟶ K` into the prestack with value `σ` at the end.

## Main definitions

* `LanglandsSpectral.augmentationPath`, `LanglandsSpectral.deformationPoint`.
* `LanglandsSpectral.deformationFibreIso`.

## Main results

* `LanglandsSpectral.overFibreMap_deformationsMap_comp_iso`: naturality.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open SSet (overFibreMap)
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex augmentations_evalAt_one)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  (M : SimplicialObject (ModuleCat.{u} K))

/-- The augmentation `K ⊕ M ⟶ K`, as a path of animated algebras. -/
def augmentationPath : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  lift (𝟙 _) (SSet.const (moduleVertex M)) ≫ MonoidalClosed.uncurry (augmentations K)

/-- The augmentation ends at `K`. -/
theorem augmentationPath_one :
    (augmentationPath M).app _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) = pointVertex K := by
  have h : (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) ≫
      augmentationPath M) = SSet.const (pointVertex K) := by
    have e : SSet.const (X := Δ[0]) (moduleVertex M) ≫ augmentations K ≫
        SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) =
          SSet.const (pointVertex K) := by
      rw [augmentations_evalAt_one, SSet.comp_const]
      rfl
    refine Eq.trans ?_ e
    rw [augmentationPath, SSet.evalAt, MonoidalClosed.uncurry_eq,
      ← Category.assoc (SSet.const _) (lift _ _), comp_lift, Category.comp_id, SSet.comp_const,
      lift_whiskerLeft_assoc, ← Category.assoc (SSet.const (moduleVertex M)) (augmentations K),
      ← Category.assoc (SSet.const (moduleVertex M) ≫ augmentations K), comp_lift,
      SSet.comp_const, Category.comp_id]
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h'
  exact h'.trans (SSet.yonedaEquiv_const _)

variable {Y Y' : Prestack k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}

/-- The point, in the fibre over `K`. -/
def deformationPoint (hσ : Y.proj.app _ σ = pointVertex K) :
    Δ[0] ⟶ pullback Y.obj.hom (SSet.const (X := Δ[0]) (pointVertex K)) :=
  pullback.lift (SSet.const σ) (𝟙 _)
    ((SSet.const_comp _ _).trans ((congrArg SSet.const hσ).trans (Category.id_comp _).symm))

/-- The point, among the points of the prestack. -/
theorem deformationPoint_fst (hσ : Y.proj.app _ σ = pointVertex K) :
    deformationPoint hσ ≫ pullback.fst _ _ = SSet.const σ :=
  pullback.lift_fst _ _ _

/-- A map takes the point to the point of its image. -/
theorem deformationPoint_map (f : Y.obj ⟶ Y'.obj) (hf : f.left.app _ σ = σ')
    (hσ : Y.proj.app _ σ = pointVertex K) (hσ' : Y'.proj.app _ σ' = pointVertex K) :
    deformationPoint hσ ≫ overFibreMap f (pointVertex K) = deformationPoint hσ' := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, pullback.lift_fst, deformationPoint, pullback.lift_fst_assoc,
    deformationPoint, pullback.lift_fst, SSet.const_comp, hf]

variable (Y σ) in
/-- The edges of the deformations over `M`, as a family of paths of points. -/
def deformationEdges :
    (Δ[1] : SSet.{u + 1}) ⊗ moduleFibre (deformationsOver K Y σ) M ⟶ Y.points :=
  MonoidalClosed.uncurry (pullback.fst _ _ ≫ (deformations K Y σ).ι ≫ pullback.fst _ _)

/-- The edges lie over the augmentation. -/
theorem deformationEdges_proj :
    deformationEdges M Y σ ≫ Y.proj = fst _ _ ≫ augmentationPath M := by
  rw [deformationEdges, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
    pullback.condition]
  have h : pullback.fst _ _ ≫ (deformations K Y σ).ι ≫ pullback.snd _ _ =
      pullback.snd (deformationsOver K Y σ).hom (SSet.const (X := Δ[0]) (moduleVertex M)) ≫
        SSet.const (moduleVertex M) :=
    pullback.condition
  rw [reassoc_of% h, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    augmentationPath, ← Category.assoc (fst _ _)]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine congrArg (· ≫ _) (hom_ext _ _ (by simp) ?_)
  rw [whiskerLeft_snd, comp_lift, lift_snd, SSet.comp_const, SSet.comp_const, SSet.comp_const]

/-- The edges end at the point. -/
theorem lift_deformationEdges :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
        deformationEdges M Y σ = SSet.const σ := by
  have h : (deformations K Y σ).ι ≫ pullback.fst _ _ ≫
      SSet.evalAt Y.points (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) = SSet.const σ := by
    ext n x
    obtain ⟨φ, hφ⟩ := x.2
    obtain rfl : φ = (SimplexCategory.isTerminalZero.from n.unop).op :=
      Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact hφ.symm
  refine Eq.trans ?_ ((congrArg (pullback.fst _ _ ≫ ·) h).trans (SSet.comp_const _ _))
  rw [deformationEdges, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.evalAt]
  simp only [← Category.assoc]
  rw [comp_lift, SSet.comp_const, Category.comp_id]
  simp only [Category.assoc, Category.id_comp]

/-- A deformation over `M` as a point of the relative fibre. -/
def deformationFibreHom (hσ : Y.proj.app _ σ = pointVertex K) :
    moduleFibre (deformationsOver K Y σ) M ⟶
      relFibre (augmentationPath_one M) Y.obj (deformationPoint hσ) :=
  mapOver.relativeLift (F := Y.obj) (augmentationPath_one M) (deformationPoint hσ)
    (deformationEdges M Y σ) (deformationEdges_proj M) (by
      rw [lift_deformationEdges, deformationPoint, pullback.lift_fst, SSet.comp_const])

/-- The underlying family of maps. -/
theorem deformationFibreHom_fst (hσ : Y.proj.app _ σ = pointVertex K) :
    deformationFibreHom M hσ ≫ pullback.fst _ _ =
      mapOver.curry (augmentationPath M) Y.obj.hom (deformationEdges M Y σ)
        (deformationEdges_proj M) :=
  pullback.lift_fst _ _ _

/-- **The deformations over `M` are the relative fibre.** -/
instance isIso_deformationFibreHom (hσ : Y.proj.app _ σ = pointVertex K) :
    IsIso (deformationFibreHom M hσ) := by
  let R := relFibre (augmentationPath_one M) Y.obj (deformationPoint hσ)
  let Ψ : (Δ[1] : SSet.{u + 1}) ⊗ R ⟶ Y.points :=
    ((Δ[1] : SSet.{u + 1}) ◁ pullback.fst _ _) ≫ mapOver.ev (augmentationPath M) Y.obj.hom
  let l := MonoidalClosed.curry Ψ
  have hl : l ≫ (ihom _).map Y.proj = SSet.const (moduleVertex M) ≫ augmentations K := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_uncurry (_ ≫ augmentations K)]
    refine congrArg MonoidalClosed.curry ?_
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, augmentationPath,
      MonoidalClosed.uncurry_natural_left, ← Category.assoc]
    refine congrArg (· ≫ _) (hom_ext _ _ (by simp) ?_)
    rw [whiskerLeft_snd, comp_lift, lift_snd, SSet.comp_const, SSet.comp_const]
  let m : R ⟶ pullback ((ihom _).map Y.proj) (augmentations K) := pullback.lift l _ hl
  have hm : SSet.Subcomplex.range m ≤ deformations K Y σ := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
    change _ = (m ≫ pullback.fst _ _ ≫
      SSet.evalAt Y.points (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))).app n x
    have e : m ≫ pullback.fst _ _ ≫
        SSet.evalAt Y.points (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1)) = SSet.const σ := by
      rw [pullback.lift_fst_assoc, SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const,
        Category.comp_id]
      let c : R ⟶ (Δ[1] : SSet.{u + 1}) :=
        SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))
      have e₁ : lift c l ≫ (ihom.ev (Δ[1] : SSet.{u + 1})).app Y.points =
          lift c (𝟙 R) ≫ MonoidalClosed.uncurry l := by
        rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
      have e₂ : lift c (𝟙 R) ≫ Ψ = lift c (pullback.fst _ _) ≫
          mapOver.ev (augmentationPath M) Y.obj.hom := by
        rw [lift_whiskerLeft_assoc, Category.id_comp]
      refine (e₁.trans ((congrArg (lift c (𝟙 R) ≫ ·) (MonoidalClosed.uncurry_curry Ψ)).trans
        e₂)).trans ?_
      refine Eq.trans ?_ (SSet.comp_const
          (pullback.snd _ _ : R ⟶ Δ[0]) σ)
      have hc := congrArg (· ≫ pullback.fst _ _)
        (pullback.condition (f := mapOver.evalTo Y.obj.hom (augmentationPath_one M))
          (g := deformationPoint hσ))
      simp only [Category.assoc, mapOver.evalTo_fst, deformationPoint_fst] at hc
      rw [← hc, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    rw [e]
    rfl
  let inv' : R ⟶ moduleFibre (deformationsOver K Y σ) M :=
    pullback.lift (SSet.Subcomplex.lift m hm) (pullback.snd _ _) (by
      change SSet.Subcomplex.lift m hm ≫ (deformations K Y σ).ι ≫ pullback.snd _ _ = _
      rw [SSet.Subcomplex.lift_ι_assoc, pullback.lift_snd, SSet.comp_const])
  refine ⟨inv', ?_, ?_⟩
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine (cancel_mono (deformations K Y σ).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [Category.id_comp, Category.assoc, inv', pullback.lift_fst_assoc]
      simp only [SSet.Subcomplex.lift_ι_assoc, m, pullback.lift_fst]
      rw [← MonoidalClosed.curry_natural_left, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, deformationFibreHom_fst,
        mapOver.whiskerLeft_curry_ev, deformationEdges, MonoidalClosed.curry_uncurry]
    · simp only [Category.id_comp, Category.assoc, inv', pullback.lift_fst_assoc]
      simp only [SSet.Subcomplex.lift_ι_assoc, m, pullback.lift_snd]
      exact ((pullback.condition (f := (deformationsOver K Y σ).hom)).trans
        (SSet.comp_const _ _)).symm
  · refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.id_comp, Category.assoc, deformationFibreHom_fst]
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      deformationEdges, ← MonoidalClosed.uncurry_natural_left, pullback.lift_fst_assoc,
      SSet.Subcomplex.lift_ι_assoc, pullback.lift_fst, MonoidalClosed.uncurry_curry]

/-- The isomorphism of the deformations over `M` with the relative fibre. -/
def deformationFibreIso (hσ : Y.proj.app _ σ = pointVertex K) :
    moduleFibre (deformationsOver K Y σ) M ≅
      relFibre (augmentationPath_one M) Y.obj (deformationPoint hσ) :=
  asIso (deformationFibreHom M hσ)

/-- **The isomorphism is natural in the prestack.** -/
theorem overFibreMap_deformationsMap_comp_iso (f : Y.obj ⟶ Y'.obj) (hf : f.left.app _ σ = σ')
    (hσ : Y.proj.app _ σ = pointVertex K) (hσ' : Y'.proj.app _ σ' = pointVertex K) :
    overFibreMap (deformationsMap (K := K) f hf) (moduleVertex M) ≫
        (deformationFibreIso M hσ').hom =
      (deformationFibreIso M hσ).hom ≫ relFibre.mapTo (augmentationPath_one M) f
        (deformationPoint_map f hf hσ hσ') := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [deformationFibreIso, asIso_hom, Category.assoc, relFibre.mapTo_fst]
  rw [deformationFibreHom_fst, ← Category.assoc (deformationFibreHom M hσ),
    deformationFibreHom_fst]
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_postcomp_ev,
    reassoc_of% mapOver.whiskerLeft_curry_ev, deformationEdges, deformationEdges,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_right]
  refine congrArg MonoidalClosed.uncurry ?_
  rw [pullback.lift_fst_assoc, Category.assoc, reassoc_of% deformationsMap_ι]
  simp only [Category.assoc, augmentedEdgesMap, pullback.lift_fst]

end LanglandsSpectral

end

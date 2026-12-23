import Canon.Lemmas.InfinityCat.LocalCospanSquare
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationMaps

/-!
# Families of deformations

A map over simplicial modules from a diagram `T` to the deformations of a point is a family of
points over the augmentations, parametrised by `T`, that is the point at the end.  So deformations
are local along a map of diagrams when the prestack is local along it, at both ends.

## Main definitions

* `LanglandsSpectral.augmentationFamily`: the augmentations along a diagram.
* `LanglandsSpectral.deformationFamilies`: the families.

## Main results

* `LanglandsSpectral.isIso_toDeformationFamilies`.
* `LanglandsSpectral.isLocalAlong_deformationsOver_of_families`.
* `LanglandsSpectral.isLocalAlong_deformationsOver_of_extensions`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry
open DerivedGeometry.Prestack (deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex augmentations_evalAt_one)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {T T' : SSet.{u + 1}}

/-- The copy of a diagram at an end of the interval. -/
abbrev intervalEnd (i : Fin 2) (T : SSet.{u + 1}) : T ⟶ (Δ[1] : SSet.{u + 1}) ⊗ T :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T)

/-- A family of paths at a time is the value there. -/
theorem intervalEnd_uncurry {X : SSet.{u + 1}} (i : Fin 2)
    (f : T ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    intervalEnd i T ≫ MonoidalClosed.uncurry f =
      f ≫ evalAt X (stdSimplex.obj₀Equiv.symm i) := by
  rw [MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.evalAt, ← Category.assoc f,
    comp_lift, SSet.comp_const, Category.comp_id, Category.id_comp]

/-- The animated algebra `K`. -/
abbrev constantPoint (K : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  pointVertex K

/-- The augmentations along a diagram of simplicial modules. -/
def augmentationFamily (e : T ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) :
    (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ animatedAlgebras k :=
  MonoidalClosed.uncurry (e ≫ augmentations K)

variable (e : T ⟶ (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))

/-- The augmentations end at `K`. -/
theorem intervalEnd_augmentationFamily :
    intervalEnd 1 T ≫ augmentationFamily e = SSet.const (constantPoint K) := by
  rw [augmentationFamily, intervalEnd_uncurry, Category.assoc]
  exact (congrArg (e ≫ ·) augmentations_evalAt_one).trans (SSet.comp_const _ _)

/-- Augmentations along a composite. -/
theorem whiskerLeft_augmentationFamily (g : T' ⟶ T) :
    (Δ[1] : SSet.{u + 1}) ◁ g ≫ augmentationFamily e = augmentationFamily (g ≫ e) := by
  rw [augmentationFamily, ← MonoidalClosed.uncurry_natural_left, augmentationFamily,
    Category.assoc]

variable {Y : Prestack k} {σ : Y.points _⦋0⦌}

variable (T) in
/-- The constant family at the point. -/
def constantFamily (hσ : Y.proj.app _ σ = pointVertex K) :
    Δ[0] ⟶ mapOver (SSet.const (constantPoint K) : T ⟶ animatedAlgebras k) Y.proj :=
  mapOver.curry _ _ (SSet.const σ)
    (by rw [SSet.const_comp, hσ, SSet.comp_const])

/-- The value of the constant family. -/
@[reassoc]
theorem whiskerLeft_constantFamily_ev (hσ : Y.proj.app _ σ = pointVertex K) :
    T ◁ constantFamily T hσ ≫
      mapOver.ev (SSet.const (constantPoint K) : T ⟶ animatedAlgebras k) Y.proj = SSet.const σ :=
  mapOver.whiskerLeft_curry_ev _ _ _ _

/-- **The families of points over the augmentations that are the point at the end.** -/
abbrev deformationFamilies (hσ : Y.proj.app _ σ = pointVertex K) : SSet.{u + 1} :=
  pullback (mapOver.precomp (intervalEnd 1 T) (intervalEnd_augmentationFamily e) Y.proj)
    (constantFamily T hσ)

/-- The deformations end at the point. -/
theorem deformations_end :
    (deformations K Y σ).ι ≫ pullback.fst _ _ ≫
      evalAt Y.points (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = SSet.const σ := by
  ext n x
  obtain ⟨φ, hφ⟩ := x.2
  obtain rfl : φ = (SimplexCategory.isTerminalZero.from n.unop).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact hφ.symm

variable (Y σ) in
/-- The points of the edges of a family of deformations. -/
def deformationFamilyEdges :
    ((Δ[1] : SSet.{u + 1}) ⊗ T) ⊗ mapOver e (deformationsOver K Y σ).hom ⟶ Y.points :=
  (α_ _ _ _).hom ≫ MonoidalClosed.uncurry
    (mapOver.ev e (deformationsOver K Y σ).hom ≫ (deformations K Y σ).ι ≫ pullback.fst _ _)

/-- They lie over the augmentations. -/
theorem deformationFamilyEdges_proj :
    deformationFamilyEdges e Y σ ≫ Y.proj = fst _ _ ≫ augmentationFamily e := by
  have h : mapOver.ev e (deformationsOver K Y σ).hom ≫ (deformations K Y σ).ι ≫
      pullback.snd _ _ = fst _ _ ≫ e := mapOver.ev_comp _ _
  rw [deformationFamilyEdges, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
    Category.assoc, Category.assoc, pullback.condition, reassoc_of% h,
    MonoidalClosed.uncurry_natural_left, ← Category.assoc]
  exact congrArg (· ≫ _) (by ext : 1 <;> simp)

/-- They are the point at the end. -/
theorem intervalEnd_deformationFamilyEdges :
    intervalEnd 1 T ▷ _ ≫ deformationFamilyEdges e Y σ = SSet.const σ := by
  have h : intervalEnd 1 T ▷ mapOver e (deformationsOver K Y σ).hom ≫ (α_ _ _ _).hom =
      intervalEnd 1 _ := by ext n x <;> rfl
  rw [deformationFamilyEdges, reassoc_of% h, intervalEnd_uncurry, Category.assoc, Category.assoc]
  exact (congrArg (mapOver.ev e (deformationsOver K Y σ).hom ≫ ·) deformations_end).trans
    (SSet.comp_const _ _)

/-- Families of deformations, as families of points. -/
def toDeformationFamilies (hσ : Y.proj.app _ σ = pointVertex K) :
    mapOver e (deformationsOver K Y σ).hom ⟶ deformationFamilies e hσ :=
  pullback.lift
    (mapOver.curry _ _ (deformationFamilyEdges e Y σ) (deformationFamilyEdges_proj e))
    (stdSimplex.isTerminalObj₀.from _) (by
      refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
        mapOver.whiskerLeft_curry_ev, intervalEnd_deformationFamilyEdges,
        whiskerLeft_constantFamily_ev, SSet.comp_const])

/-- The underlying family. -/
@[reassoc]
theorem toDeformationFamilies_fst (hσ : Y.proj.app _ σ = pointVertex K) :
    toDeformationFamilies e hσ ≫ pullback.fst _ _ =
      mapOver.curry _ _ (deformationFamilyEdges e Y σ) (deformationFamilyEdges_proj e) :=
  pullback.lift_fst _ _ _

/-- **Families of deformations are these families of points.** -/
instance isIso_toDeformationFamilies (hσ : Y.proj.app _ σ = pointVertex K) :
    IsIso (toDeformationFamilies e hσ) := by
  let R := deformationFamilies e hσ
  let Ψ : T ⊗ R ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y.points :=
    MonoidalClosed.curry ((α_ _ _ _).inv ≫ _ ◁ pullback.fst _ _ ≫
      mapOver.ev (augmentationFamily e) Y.proj)
  have hΨ : Ψ ≫ (ihom _).map Y.proj = (fst T R ≫ e) ≫ augmentations K := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, Category.assoc,
      MonoidalClosed.uncurry_natural_left, augmentationFamily, ← Category.assoc]
    exact congrArg (· ≫ _) (by ext : 1 <;> simp)
  let m : T ⊗ R ⟶ pullback ((ihom _).map Y.proj) (augmentations K) := pullback.lift Ψ _ hΨ
  have hend : Ψ ≫ evalAt Y.points (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = SSet.const σ := by
    have h₁ : intervalEnd 1 (T ⊗ R) ≫ (α_ _ _ _).inv = intervalEnd 1 T ▷ R := by
      ext n x <;> rfl
    refine (intervalEnd_uncurry 1 Ψ).symm.trans ?_
    simp only [Ψ, MonoidalClosed.uncurry_curry]
    rw [reassoc_of% h₁, ← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev
      (intervalEnd 1 T) (intervalEnd_augmentationFamily e) Y.proj, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, pullback.condition, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, whiskerLeft_constantFamily_ev, SSet.comp_const]
  have hm : Subcomplex.range m ≤ deformations K Y σ := by
    rintro n _ ⟨x, rfl⟩
    refine ⟨(SimplexCategory.isTerminalZero.from _).op, ?_⟩
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (((pullback.lift_fst_assoc Ψ _ hΨ _).trans hend)) n) x)).symm
  let inv' : R ⟶ mapOver e (deformationsOver K Y σ).hom :=
    mapOver.curry _ _ (Subcomplex.lift m hm) (by
      change Subcomplex.lift m hm ≫ (deformations K Y σ).ι ≫ pullback.snd _ _ = _
      rw [Subcomplex.lift_ι_assoc, pullback.lift_snd])
  refine ⟨inv', mapOver.hom_ext _ _ ?_, pullback.hom_ext (mapOver.hom_ext _ _ ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    refine (cancel_mono (deformations K Y σ).ι).1 (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
        pullback.lift_fst]
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        associator_inv_naturality_right_assoc, ← Category.assoc (_ ◁ toDeformationFamilies _ _),
        ← MonoidalCategory.whiskerLeft_comp, toDeformationFamilies_fst,
        mapOver.whiskerLeft_curry_ev, deformationFamilyEdges, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc,
        pullback.lift_snd, whiskerLeft_fst_assoc]
      exact (mapOver.ev_comp _ _).symm
  · rw [Category.id_comp, Category.assoc, toDeformationFamilies_fst,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      deformationFamilyEdges, associator_naturality_right_assoc,
      ← MonoidalClosed.uncurry_natural_left, (reassoc_of% @mapOver.whiskerLeft_curry_ev),
      Subcomplex.lift_ι_assoc, pullback.lift_fst, MonoidalClosed.uncurry_curry,
      Iso.hom_inv_id_assoc]

/-- Constant families restrict to constant families. -/
theorem constantFamily_precomp (hσ : Y.proj.app _ σ = pointVertex K) (g : T' ⟶ T) :
    constantFamily T hσ ≫ mapOver.precomp g (SSet.comp_const g (constantPoint K)) Y.proj =
      constantFamily T' hσ := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, whiskerLeft_constantFamily_ev, whiskerLeft_constantFamily_ev,
    SSet.comp_const]

/-- **Deformations are local along a map of diagrams when the families of points are.** -/
theorem isLocalAlong_deformationsOver_of_families (hσ : Y.proj.app _ σ = pointVertex K)
    (g : T' ⟶ T)
    (hY : HigherCat.IsWeakEquivalence (mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ g)
      (whiskerLeft_augmentationFamily e g) Y.proj))
    (hK : HigherCat.IsWeakEquivalence
      (mapOver.precomp g (SSet.comp_const g (constantPoint K)) Y.proj)) :
    IsLocalAlong (Over.homMk g rfl : Over.mk (g ≫ e) ⟶ Over.mk e) (deformationsOver K Y σ) := by
  have hD := leftFibrations_deformationsOver hσ
  have := hD.kanComplex_mapOver e
  have := hD.kanComplex_mapOver (g ≫ e)
  have : KanComplex (mapOver (Over.mk e).hom (deformationsOver K Y σ).hom) :=
    hD.kanComplex_mapOver e
  have : KanComplex (mapOver (Over.mk (g ≫ e)).hom (deformationsOver K Y σ).hom) :=
    hD.kanComplex_mapOver (g ≫ e)
  have hY' : SSet.leftFibrations Y.proj := Y.property
  have := fun {A : SSet.{u + 1}} (p : A ⟶ animatedAlgebras k) => hY'.kanComplex_mapOver p
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have : ∀ (S : SSet.{u + 1}), Mono (intervalEnd 1 S) := fun S =>
    mono_of_mono_fac (lift_snd (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 S))
  have := hY'.fibration_precomp (intervalEnd 1 T) (intervalEnd_augmentationFamily e)
  have := hY'.fibration_precomp (intervalEnd 1 T') (intervalEnd_augmentationFamily (g ≫ e))
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence]
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (toDeformationFamilies (g ≫ e) hσ)) ?_
  have hsq : mapOver.precomp (intervalEnd 1 T) (intervalEnd_augmentationFamily e) Y.proj ≫
      mapOver.precomp g (SSet.comp_const g (constantPoint K)) Y.proj =
      mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ g) (whiskerLeft_augmentationFamily e g) Y.proj ≫
        mapOver.precomp (intervalEnd 1 T') (intervalEnd_augmentationFamily (g ≫ e)) Y.proj := by
    rw [mapOver.precomp_precomp, mapOver.precomp_precomp]
    congr 1
  have key : mapOver.precomp g rfl (deformationsOver K Y σ).hom ≫
      toDeformationFamilies (g ≫ e) hσ = toDeformationFamilies e hσ ≫
        pullback.map _ _ _ _
          (mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ g) (whiskerLeft_augmentationFamily e g) Y.proj)
          (𝟙 _) (mapOver.precomp g (SSet.comp_const g (constantPoint K)) Y.proj) hsq
          ((constantFamily_precomp hσ g).trans (Category.id_comp _).symm) := by
    refine pullback.hom_ext (mapOver.hom_ext _ _ ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, pullback.lift_fst, toDeformationFamilies_fst,
      toDeformationFamilies_fst_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      mapOver.whiskerLeft_curry_ev, deformationFamilyEdges]
    rw [associator_naturality_right_assoc, ← MonoidalClosed.uncurry_natural_left,
      ← Category.assoc (T' ◁ _), mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
      mapOver.whiskerLeft_curry_ev, associator_naturality_middle_assoc,
      ← MonoidalClosed.uncurry_natural_left, Category.assoc]
  exact key ▸ (HigherCat.isWeakEquivalence_of_isIso _).comp
    (Export.isWeakEquivalence_pullback_map hY (HigherCat.isWeakEquivalence_id _) hK hsq
      ((constantFamily_precomp hσ g).trans (Category.id_comp _).symm))

variable (K) in
/-- The square-zero extensions, among animated algebras. -/
abbrev extensionsDiagram :
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ⟶ animatedAlgebras k :=
  nerveMap ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k

/-- The augmentations start at the extensions. -/
theorem intervalEnd_zero_augmentationFamily :
    intervalEnd 0 T ≫ augmentationFamily e = e ≫ extensionsDiagram K := by
  rw [augmentationFamily, intervalEnd_uncurry, Category.assoc]
  refine congrArg (e ≫ ·) ((intervalEnd_uncurry 0 _).symm.trans ?_)
  rw [augmentations, MonoidalClosed.uncurry_curry]
  have h : intervalEnd 0 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) ≫
      (β_ _ _).hom = ι₀ := by ext n x <;> rfl
  rw [reassoc_of% h, InfinityCat.ι₀_nerveHomotopy_assoc]

/-- The start of the interval is left anodyne. -/
theorem leftAnodyne_intervalEnd_zero (S : SSet.{u + 1}) : leftAnodyne (intervalEnd 0 S) := by
  have h : intervalEnd 0 S = ι₀ ≫ (β_ S (Δ[1] : SSet.{u + 1})).hom := by ext n x <;> rfl
  rw [h]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 (leftAnodyne_ι₀ S)

/-- Locality, as an equivalence of spaces of maps over the base. -/
theorem isWeakEquivalence_precomp_of_isLocalAlong {B A C : SSet.{u + 1}} {W : Over B}
    (hW : leftFibrations W.hom) (g : A ⟶ C) (w : C ⟶ B)
    (h : IsLocalAlong (Over.homMk g rfl : Over.mk (g ≫ w) ⟶ Over.mk w) W) :
    HigherCat.IsWeakEquivalence (mapOver.precomp g (rfl : g ≫ w = g ≫ w) W.hom) := by
  have : KanComplex (mapOver (Over.mk (g ≫ w)).hom W.hom) := hW.kanComplex_mapOver _
  have : KanComplex (mapOver (Over.mk w).hom W.hom) := hW.kanComplex_mapOver _
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at h
  exact h

/-- Restriction along a map of cylinders is an equivalence when it is one at their starts. -/
theorem isWeakEquivalence_precomp_cylinders {B X : SSet.{u + 1}} {q : X ⟶ B}
    (hq : leftFibrations q) (g : T' ⟶ T) {F : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ B}
    {F' : (Δ[1] : SSet.{u + 1}) ⊗ T' ⟶ B} (hF : (Δ[1] : SSet.{u + 1}) ◁ g ≫ F = F')
    {w : T ⟶ B} (hw : intervalEnd 0 T ≫ F = w)
    (h : HigherCat.IsWeakEquivalence (mapOver.precomp g (rfl : g ≫ w = g ≫ w) q)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp ((Δ[1] : SSet.{u + 1}) ◁ g) hF q) := by
  subst hF hw
  have : ∀ (S : SSet.{u + 1}), Mono (intervalEnd 0 S) := fun S =>
    mono_of_mono_fac (lift_snd (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 S))
  have e : intervalEnd 0 T' ≫ (Δ[1] : SSet.{u + 1}) ◁ g ≫ F = g ≫ intervalEnd 0 T ≫ F := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ F) (by ext n x <;> rfl)
  refine (hq.isWeakEquivalence_precomp (intervalEnd 0 T') (leftAnodyne_intervalEnd_zero T')
    e).of_comp_right ?_
  rw [mapOver.precomp_precomp]
  have h' := (hq.isWeakEquivalence_precomp (intervalEnd 0 T) (leftAnodyne_intervalEnd_zero T)
    rfl).comp h
  rw [mapOver.precomp_precomp] at h'
  convert h' using 2
  ext n x <;> rfl

/-- **Deformations are local along a map of diagrams along which the prestack is local on the
extensions and which does not change the maps to the fibre over `K`.** -/
theorem isLocalAlong_deformationsOver_of_extensions (hσ : Y.proj.app _ σ = pointVertex K)
    (g : T' ⟶ T)
    (hY : IsLocalAlong (Over.homMk g rfl :
      Over.mk (g ≫ e ≫ extensionsDiagram K) ⟶ Over.mk (e ≫ extensionsDiagram K)) Y.obj)
    (hK : HigherCat.IsWeakEquivalence
      (mapOver.precomp g (SSet.comp_const g (constantPoint K)) Y.proj)) :
    IsLocalAlong (Over.homMk g rfl : Over.mk (g ≫ e) ⟶ Over.mk e) (deformationsOver K Y σ) :=
  isLocalAlong_deformationsOver_of_families e hσ g
    (isWeakEquivalence_precomp_cylinders Y.property g _ (intervalEnd_zero_augmentationFamily e)
      (isWeakEquivalence_precomp_of_isLocalAlong Y.property g _ hY)) hK

/-- The image of the edge of a map of modules is the edge of the map of extensions. -/
theorem extensionsDiagram_app_edge {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M') :
    (extensionsDiagram K).app (op ⦋1⦌) (nerve.edgeMk f).edge = ((nerve.edgeMk
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).map f)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge := by
  have h : (nerveMap ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
      (squareZeroOfModule K))).app (op ⦋1⦌) (nerve.edgeMk f).edge = (nerve.edgeMk
        (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).map
            f)).edge :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  exact congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋1⦌)) h

/-- A map out of the interval at its edge. -/
theorem yonedaEquiv_symm_comp_app_id {B C : SSet.{u + 1}} (d : B ⟶ C) (x : B _⦋1⦌) :
    (SSet.yonedaEquiv.symm x ≫ d).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = d.app (op ⦋1⦌) x := by
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- At an invertible edge the restriction to the end is an equivalence. -/
theorem isWeakEquivalence_precomp_intervalOne {B X : SSet.{u + 1}} [Quasicategory B] {q : X ⟶ B}
    (hq : leftFibrations q) (p : (Δ[1] : SSet.{u + 1}) ⟶ B) {x y : B _⦋0⦌} {c : Edge x y}
    (hc : InfinityCat.IsInvertibleEdge c) (hp : p.app _ (SSet.yonedaEquiv (𝟙 _)) = c.edge)
    {r : Δ[0] ⟶ B} (hr : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ p = r) :
    HigherCat.IsWeakEquivalence (mapOver.precomp _ hr q) := by
  let a : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 _)) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  let b := p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  obtain rfl : r = SSet.const b := hr.symm.trans (SSet.const_comp _ _)
  exact (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso q b).hom).of_comp_right
    (mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hq
      (rfl : p.app _ (stdSimplex.obj₀Equiv.symm 1) = b) a (leftAnodyne_vertexZero 1)
      (InfinityCat.isInvertibleEdge_of_edge_eq hp.symm hc))

/-- At an invertible edge a left fibration is local along the end. -/
theorem isLocalAlong_intervalOne {B : SSet.{u + 1}} [Quasicategory B] {W : Over B}
    (hW : leftFibrations W.hom) (p : (Δ[1] : SSet.{u + 1}) ⟶ B) {x y : B _⦋0⦌} {c : Edge x y}
    (hc : InfinityCat.IsInvertibleEdge c) (hp : p.app _ (SSet.yonedaEquiv (𝟙 _)) = c.edge) :
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫ p) ⟶ Over.mk p) W := by
  have : KanComplex (mapOver (Over.mk p).hom W.hom) := hW.kanComplex_mapOver _
  have : KanComplex (mapOver (Over.mk (SSet.const (X := Δ[0])
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ p)).hom W.hom) := hW.kanComplex_mapOver _
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence]
  exact isWeakEquivalence_precomp_intervalOne hW p hc hp rfl

/-- **Deformations invert the maps of modules that the extensions invert.** -/
theorem isLocalAlong_deformationsOver_edge (hσ : Y.proj.app _ σ = pointVertex K)
    {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M')
    (hf : InfinityCat.IsInvertibleEdge ((nerve.edgeMk
      (((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)).map f)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k))) :
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) (deformationsOver K Y σ) := by
  have := animatedAlgebras.quasicategory k
  refine isLocalAlong_deformationsOver_of_extensions
    (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) hσ
    (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ?_ ?_
  · exact isLocalAlong_intervalOne Y.property _ hf
      ((yonedaEquiv_symm_comp_app_id (extensionsDiagram K) _).trans
        (extensionsDiagram_app_edge f))
  · exact isWeakEquivalence_precomp_intervalOne Y.property (SSet.const (constantPoint K))
      (InfinityCat.isInvertibleEdge_id (constantPoint K)) (SSet.const_app_edge _ _) _

end LanglandsSpectral

end

import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.LanglandsSatake.Pinning.AugmentationGenerated
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The inverse image of the extension `0 → N → D → O → 0`

For a morphism `f : X ⟶ Y` of smooth schemes the sequence `0 → N_Y → D_Y → O_Y → 0` of the
operators that kill `1` stays exact under inverse image, and `P ↦ P (1 ⊗ 1)` maps the sequence of
`X` to it. On vector fields the map `N_X → D_{X→Y} ⊗ f⁻¹N_Y` is the chain rule.

## Main definitions

* `LanglandsSatake.augmentationPullback`: the map on the operators that kill `1`.
* `LanglandsSatake.augmentationPullbackHom`: the map of the sequences.

## Main results

* `LanglandsSatake.shortExact_map_augmentationSequence`: exactness.
* `LanglandsSatake.augmentationPullback_vectorField`: the chain rule.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The sections `1 ⊗ 1` of `D_{X→Y} ⊗ f⁻¹D_Y`. -/
def transferOneSections : (transferPullback f (unit (differentialOperatorSheaf Y))).sections :=
  ⟨fun U => transferUnitOn f (unit (differentialOperatorSheaf Y))
      (W := U.unop) (V := ⊤) le_top (1 : differentialOperatorsOn Y ⊤),
    fun {U _} i => restrict_transferUnitOn f (unit (differentialOperatorSheaf Y))
      (W := U.unop) (V := ⊤) le_top i.unop.le (1 : differentialOperatorsOn Y ⊤)⟩

/-- The map `D_X → D_{X→Y} ⊗ f⁻¹D_Y`, `P ↦ P (1 ⊗ 1)`. -/
def oneTensorOne :
    unit (differentialOperatorSheaf X) ⟶ transferPullback f (unit (differentialOperatorSheaf Y)) :=
  (transferPullback f (unit (differentialOperatorSheaf Y))).unitHomEquiv.symm
    (transferOneSections f)

theorem oneTensorOne_app {U : X.left.Opens} (P : differentialOperatorsOn X U) :
    (oneTensorOne f).val.app (op U) P =
      operatorSMul (transferPullback f (unit (differentialOperatorSheaf Y))) P
        (transferUnitOn f (unit (differentialOperatorSheaf Y)) (V := ⊤) le_top
          (1 : differentialOperatorsOn Y ⊤)) :=
  rfl

/-- The map `P ↦ P (1 ⊗ 1)` followed by the evaluation at `1` is the evaluation at `1`. -/
theorem oneTensorOne_evaluationAtOne :
    oneTensorOne f ≫ (transferBimodule f).sheafTensorOnSheaves.map (evaluationAtOne Y) ≫
        transferPullbackEval f = evaluationAtOne X := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun P => ?_))
  obtain ⟨U⟩ := U
  let M := unit (differentialOperatorSheaf Y)
  let s := transferUnitOn f M (W := U) (V := ⊤) le_top (1 : differentialOperatorsOn Y ⊤)
  let g :=
    (transferBimodule f).sheafTensorOnSheaves.map (evaluationAtOne Y) ≫ transferPullbackEval f
  refine ((g.val.app (op U)).hom.map_smul P s).trans ?_
  have h1 : g.val.app (op U) s = (1 : Γ(X.left, U)) := by
    refine (congrArg ((transferPullbackEval f).val.app (op U))
      (transferPullback_map_transferUnitOn f (evaluationAtOne Y) (V := ⊤) le_top _)).trans ?_
    refine (transferPullbackEval_transferUnitOn f (V := ⊤) le_top (1 : Γ(Y.left, ⊤))).trans ?_
    exact map_one (pullbackSections f (le_top : U ≤ f.left ⁻¹ᵁ ⊤))
  exact congrArg _ h1

variable [CharZero k] [Smooth Y.hom]

/-- **The inverse image keeps `0 → N → D → O → 0` short exact.** -/
theorem shortExact_map_augmentationSequence :
    ((augmentationSequence Y).map (transferBimodule f).sheafTensorOnSheaves).ShortExact := by
  refine shortExact_map_transferPullback f (augmentationSequence_shortExact Y) fun y => ?_
  let one : StalkModule Y (unit (differentialOperatorSheaf Y)) y :=
    moduleGerm Y (unit (differentialOperatorSheaf Y)) y (V := ⊤) trivial
      (1 : differentialOperatorsOn Y ⊤)
  have h1 : stalkFunctionMap (evaluationAtOne Y) y one = stalkOne Y y :=
    stalkAb_map_stalkGerm (evaluationAtOne Y) ⊤ y trivial (1 : differentialOperatorsOn Y ⊤)
  refine ⟨LinearMap.toSpanSingleton _ _ one ∘ₗ (stalkStructureEquiv Y y).symm.toLinearMap,
    LinearMap.ext fun t => ?_⟩
  obtain ⟨a, rfl⟩ := (stalkStructureEquiv Y y).surjective t
  show stalkFunctionMap (evaluationAtOne Y) y (LinearMap.toSpanSingleton _ _ one
    ((stalkStructureEquiv Y y).symm ((stalkStructureEquiv Y y) a))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact (map_smul (stalkFunctionMap (evaluationAtOne Y) y) a one).trans (congrArg (a • ·) h1)

theorem augmentationInclusion_oneTensorOne_zero :
    (augmentationInclusion X ≫ oneTensorOne f) ≫
      (transferBimodule f).sheafTensorOnSheaves.map (evaluationAtOne Y) = 0 := by
  have := isIso_transferPullbackEval f
  rw [← cancel_mono (transferPullbackEval f), zero_comp, Category.assoc, Category.assoc,
    oneTensorOne_evaluationAtOne]
  exact (augmentationSequence X).zero

/-- The map `N_X → D_{X→Y} ⊗ f⁻¹N_Y` induced by `P ↦ P (1 ⊗ 1)`. -/
def augmentationPullback : augmentationIdeal X ⟶ transferPullback f (augmentationIdeal Y) :=
  haveI : Mono ((augmentationSequence Y).map (transferBimodule f).sheafTensorOnSheaves).f :=
    (shortExact_map_augmentationSequence f).mono_f
  (shortExact_map_augmentationSequence f).exact.lift (augmentationInclusion X ≫ oneTensorOne f)
    (augmentationInclusion_oneTensorOne_zero f)

theorem augmentationPullback_comp :
    augmentationPullback f ≫
        (transferBimodule f).sheafTensorOnSheaves.map (augmentationInclusion Y) =
      augmentationInclusion X ≫ oneTensorOne f :=
  haveI : Mono ((augmentationSequence Y).map (transferBimodule f).sheafTensorOnSheaves).f :=
    (shortExact_map_augmentationSequence f).mono_f
  (shortExact_map_augmentationSequence f).exact.lift_f (augmentationInclusion X ≫ oneTensorOne f)
    (augmentationInclusion_oneTensorOne_zero f)

/-- The map from the sequence of `X` to the inverse image of that of `Y`. -/
def augmentationPullbackHom :
    augmentationSequence X ⟶
      (augmentationSequence Y).map (transferBimodule f).sheafTensorOnSheaves :=
  ShortComplex.homMk (augmentationPullback f) (oneTensorOne f) (transferPullbackEvalIso f).inv
    (augmentationPullback_comp f)
    ((Iso.eq_comp_inv (transferPullbackEvalIso f)).2
      ((Category.assoc _ _ _).trans (oneTensorOne_evaluationAtOne f)))

/-- **The chain rule.** On a vector field the map is the combination of the coordinate vector
fields of a chart below by the derivatives of the pulled back coordinates. -/
theorem augmentationPullback_vectorField {T : Y.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
    (c : CoordinateSystem k Γ(Y.left, T) (Fin n)) {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ T)
    {v : differentialOperatorsOn X W} (hv : IsVectorField v) :
    (augmentationPullback f).val.app (op W)
        (⟨v, mem_augmentationSections_of_isVectorField hv⟩ : augmentationSections X W) =
      ∑ l, functionSMul (transferPullback f (augmentationIdeal Y))
        (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
        (transferUnitOn f (augmentationIdeal Y) h
          (⟨(differentialFrameOn Y hT c).op l, mem_augmentationSections_of_isVectorField
              fun V => isVectorField_restrictOperators_op hT c (le_refl T) l V⟩ :
            augmentationSections Y T)) := by
  let M := unit (differentialOperatorSheaf Y)
  let j := (transferBimodule f).sheafTensorOnSheaves.map (augmentationInclusion Y)
  have : Mono j := (shortExact_map_augmentationSequence f).mono_f
  refine app_injective_of_mono j W ?_
  refine (congrArg (fun φ => φ.val.app (op W)
    (⟨v, mem_augmentationSections_of_isVectorField hv⟩ : augmentationSections X W))
    (augmentationPullback_comp f)).trans ?_
  refine (oneTensorOne_app f v).trans ?_
  rw [show transferUnitOn f M (W := W) (V := ⊤) le_top (1 : differentialOperatorsOn Y ⊤) =
    transferUnitOn f M h (1 : differentialOperatorsOn Y T) from
      (transferUnitOn_restrict f M h le_top (1 : differentialOperatorsOn Y ⊤)).symm.trans
        (congrArg (transferUnitOn f M h) (map_one (restrictOperators Y (le_top : T ≤ ⊤))))]
  refine (operatorSMul_transferUnitOn f hT c h hv M (1 : differentialOperatorsOn Y T)).trans ?_
  refine Eq.trans ?_ (map_sum (j.val.app (op W)).hom _ _).symm
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Eq.trans ?_ ((j.val.app (op W)).hom.map_smul _ _).symm
  refine congrArg _ (Eq.trans ?_
    (transferPullback_map_transferUnitOn f (augmentationInclusion Y) h _).symm)
  exact congrArg (transferUnitOn f M h) (mul_one ((differentialFrameOn Y hT c).op l))

end LanglandsSatake

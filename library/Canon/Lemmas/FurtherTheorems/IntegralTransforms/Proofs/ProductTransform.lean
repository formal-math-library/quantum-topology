import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.LinearFunctorsReduction
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectSquares
import Canon.Bridge.Proofs.DerivedGeometry.SimplicialModules.PointPerfect
import Canon.Lemmas.DerivedGeometry.IndProper.ProductRestrictedPoints

/-!
# Integral transforms on strict squares of perfect stacks

Let `f : X ⟶ Y` and `g : U ⟶ Y` be maps of perfect stacks, and let `W` with maps `p₁ : W ⟶ X` and
`p₂ : W ⟶ U` complete them to a strictly commutative square that is equivalent to the fibre
product.  Then the integral transform `K ↦ (M ↦ p₂_* (p₁^* M ⊗ K))` exists, and it is an
equivalence from sheaves on `W` to the linear functors that preserve colimits (Ben-Zvi, Francis and
Nadler, Theorem 4.14).  Over the point the fibre product itself is such a square.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_isIntegralTransform_of_lift`,
  `FurtherTheorems.IntegralTransforms.isEquivalence_of_isIntegralTransform_of_lift`
* `FurtherTheorems.IntegralTransforms.exists_isIntegralTransform_product`,
  `FurtherTheorems.IntegralTransforms.isEquivalence_of_isIntegralTransform_product`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry.Prestack

namespace FurtherTheorems.IntegralTransforms

variable {k : Type u} [CommRing k]

section Square

variable {W X U Y : Prestack k} {f : X ⟶ Y} {g : U ⟶ Y} (p₁ : W ⟶ X) (p₂ : W ⟶ U)
  (w : p₁ ≫ f = p₂ ≫ g)
  (he : IsEquivalenceOver W.obj.hom (fibreProduct f g).obj.hom
    (fibreProduct.lift p₁ p₂ w).hom.left)

include he

/-- **Exterior products detect zero sheaves** on a square equivalent to a fibre product of perfect
stacks. -/
theorem isZero_of_exterior_products (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    (hX : IsPerfectQC X) (hY : IsPerfectQC Y) (hU : IsPerfectQC U)
    (Z : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq W)))
    (hZ : ∀ (m : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X)))
      (n : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq U))),
      (∃ d, Nonempty (ExactPairing m d)) →
        Subsingleton ((colourMap (C := qcMonoidal hq X) (D := qcMonoidal hq W)
            (isSymmetricMonoidalFunctor_qcPullback hq p₁)).obj m ⊗
          (colourMap (C := qcMonoidal hq U) (D := qcMonoidal hq W)
            (isSymmetricMonoidalFunctor_qcPullback hq p₂)).obj n ⟶ Z)) :
    Limits.IsZero Z := by
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  obtain ⟨-, -, -, hdet⟩ := exists_qcPushforward_detection hq hX hY f g
  let e := fibreProduct.lift p₁ p₂ w
  let E := colourMap (C := qcMonoidal hq (fibreProduct f g)) (D := qcMonoidal hq W)
    (isSymmetricMonoidalFunctor_qcPullback hq e)
  have : E.IsEquivalence := isEquivalence_colourMap (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isEquivalence_underlyingMap_qcPullback e fun x =>
      he.isWeakEquivalence_onFibre (SSet.const x))
  let I := colourMap (C := qcMonoidal hq (pathReplacement g)) (D := qcMonoidal hq U)
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl g))
  let c₁ := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))
    (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isSymmetricMonoidalFunctor_qcPullback hq p₁)
    ((qcPullback_comp _ _).symm.trans (congrArg qcPullback (fibreProduct.lift_fst p₁ p₂ w)))
  let c₂ := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isSymmetricMonoidalFunctor_qcPullback hq (p₂ ≫ pathReplacement.incl g))
    ((qcPullback_comp _ _).symm.trans
      (congrArg qcPullback (fibreProduct.lift_comp_toPathReplacement p₁ p₂ w)))
  let c₃ := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl g))
    (isSymmetricMonoidalFunctor_qcPullback hq p₂)
    (isSymmetricMonoidalFunctor_qcPullback hq (p₂ ≫ pathReplacement.incl g))
    (qcPullback_comp _ _).symm
  refine Limits.IsZero.of_full_of_faithful_of_isZero E.inv Z ?_
  refine qc_isZero_of_exterior_products hq (preservesColimitsInEachVariable_qc hq hmod) f g hdet hX
    (isPerfectQC_pathReplacement_of_perfect hU hY g) (E.inv.obj Z) fun m n hm => ?_
  exact @Equiv.subsingleton _ _ ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
    (((Functor.Monoidal.μIso E _ _).symm ≪≫ (c₁.app m ⊗ᵢ (c₂ ≪≫ c₃.symm).app n)).homCongr
      (E.asEquivalence.counitIso.app Z))) (hZ m (I.obj n) hm)

/-- **Integral transforms exist** on a square equivalent to a fibre product of perfect stacks. -/
theorem exists_isIntegralTransform_of_lift (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hU : IsPerfectQC U) :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
      (qcMonoidalPullback f) (qcMonoidalPullback g) (qcMonoidalPullback p₁)
      (qcMonoidalPullback p₂) (qcMonoidalPullback_proj _) Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hW : IsPerfectQC W :=
    (IsPerfectQC.iff_of_isEquivalenceOver hmod _ he).2 (isPerfectQC_fibreProduct hX hY hU f g)
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq U
  have := isSymmetricMonoidal_qcProj hq W
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcProj U)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal (qcProj W)).isCoCartesianFibration.1
  have hU₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hW₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hUp := isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1
  have hWp := isPresentablySymmetricMonoidal_qc hq hmod hW.compact.1
  obtain ⟨Gc, adjc, hGc, -⟩ := exists_qcPushforward hq hmod p₂ hW hU
  obtain ⟨⟨G, ⟨adj⟩, hG⟩, -⟩ := exists_rightAdjoint_fibreMap_corolla
    (C := qcMonoidal hq U) (D := qcMonoidal hq W) (isSymmetricMonoidalFunctor_qcPullback hq p₂)
    (qcMonoidalPullback_proj _) (Limits.pullback.lift_fst _ _ _) hUp.1.2 adjc hGc
  exact exists_isIntegralTransform_of_dualisables (A := qcMonoidal hq Y) (C := qcMonoidal hq U)
    (E := qcMonoidal hq W) hY.compact.1 (fun x hx => (hY.compact.2 x).1 hx) hUp hWp
    (isDeltaMonoidal_associativeMonoidal (qcProj X)) (isMonoidalFunctor_qcMonoidalPullback hq f)
    (isMonoidalFunctor_qcMonoidalPullback hq g) (isMonoidalFunctor_qcMonoidalPullback hq p₁)
    (isMonoidalFunctor_qcMonoidalPullback hq p₂)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, w])
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _)
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) adj hG

/-- **Every integral transform is an equivalence** on a square equivalent to a fibre product of
perfect stacks. -/
theorem isEquivalence_of_isIntegralTransform_of_lift (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hU : IsPerfectQC U) {Φ} (hΦ : IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) (qcMonoidalPullback g)
      (qcMonoidalPullback p₁) (qcMonoidalPullback p₂) (qcMonoidalPullback_proj _) Φ) :
    InfinityCat.IsEquivalence Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hW : IsPerfectQC W :=
    (IsPerfectQC.iff_of_isEquivalenceOver hmod _ he).2 (isPerfectQC_fibreProduct hX hY hU f g)
  obtain ⟨Gf, adjf, hGf, -⟩ := exists_qcPushforward hq hmod f hX hY
  obtain ⟨Gc, adjc, hGc, hpf⟩ := exists_qcPushforward hq hmod p₂ hW hU
  exact IsIntegralTransform.isEquivalence_of_perfect
    (A := qcMonoidal hq Y) (B := qcMonoidal hq X) (C := qcMonoidal hq U) (E := qcMonoidal hq W)
    (isSymmetricMonoidalFunctor_qcPullback hq f) (isSymmetricMonoidalFunctor_qcPullback hq g)
    (isSymmetricMonoidalFunctor_qcPullback hq p₁) (isSymmetricMonoidalFunctor_qcPullback hq p₂)
    (isMonoidalFunctor_qcMonoidalPullback hq f) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (isMonoidalFunctor_qcMonoidalPullback hq _) (isMonoidalFunctor_qcMonoidalPullback hq _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, w])
    (isPresentablySymmetricMonoidal_qc hq hmod hY.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hX.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1)
    (isPresentablySymmetricMonoidal_qc hq hmod hW.compact.1) (qc_stable_cocomplete hq _).1
    hY.compact.1 (fun x hx => (hY.compact.2 x).1 hx) hX.compact.1 hX.compact.2
    (preservesSmallColimits_qcPullback_of_commRing _)
    (preservesSmallColimits_qcPullback_of_commRing _) adjf hGf adjc hGc hpf
    (fun {_} adjg {_} adjp h x => isIso_exchangeMap_entryColours_of_isExchangeEquivalence
      (A := qcMonoidal hq Y) (B := qcMonoidal hq X) (C := qcMonoidal hq U) (E := qcMonoidal hq W)
      _ _ (isSymmetricMonoidalFunctor_qcPullback hq p₁) _ (qcMonoidalPullback_proj f)
      (qcMonoidalPullback_proj g) (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
      (by rw [← qcPullback_comp, ← qcPullback_comp, w]) adjf adjc
      (isExchangeEquivalence_qc_of_lift hq p₁ p₂ w he hX hY hU adjf adjc) adjg adjp h x)
    (isZero_of_exterior_products p₁ p₂ w he hq hX hY hU) hΦ

end Square

section Product

/-- Over the point a fibre product is the product: its comparison with the strict cone of its two
projections is the identity. -/
theorem lift_fst_snd_toPoint (X X' : Prestack k) :
    fibreProduct.lift (fibreProduct.fst (toPoint X) (toPoint X'))
      (fibreProduct.snd (toPoint X) (toPoint X')) (hom_ext_point _ _) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((isPullback_fibreProduct_point _ _).hom_ext
    (congrArg (fun m : fibreProduct (toPoint X) (toPoint X') ⟶ X => Hom.points m)
      ((fibreProduct.lift_fst _ _ _).trans (Category.id_comp _).symm))
    (congrArg (fun m : fibreProduct (toPoint X) (toPoint X') ⟶ X' => Hom.points m)
      ((fibreProduct.lift_snd _ _ _).trans (Category.id_comp _).symm))))

/-- The comparison is an equivalence over animated algebras. -/
theorem isEquivalenceOver_lift_toPoint (X X' : Prestack k) :
    IsEquivalenceOver (fibreProduct (toPoint X) (toPoint X')).obj.hom
      (fibreProduct (toPoint X) (toPoint X')).obj.hom
      (fibreProduct.lift (fibreProduct.fst (toPoint X) (toPoint X'))
        (fibreProduct.snd (toPoint X) (toPoint X')) (hom_ext_point _ _)).hom.left := by
  rw [lift_fst_snd_toPoint]
  have := (SSet.leftFibrations.isCoCartesianFibration
    (fibreProduct (toPoint X) (toPoint X')).property).1
  exact CatTransfer.isEquivalenceOver_refl _

variable {X X' : Prestack k} (hX : IsPerfectQC X) (hX' : IsPerfectQC X')

include hX hX'

/-- **Integral transforms over the ground ring exist** for perfect stacks. -/
theorem exists_isIntegralTransform_product :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (qcProj (point k)))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X))
      (qcMonoidalPullback (toPoint X'))
      (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
      (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
      (qcMonoidalPullback_proj _) Φ :=
  exists_isIntegralTransform_of_lift _ _ _ (isEquivalenceOver_lift_toPoint X X') hX
    (point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) hX'

/-- **Integral transforms over the ground ring are equivalences** for perfect stacks. -/
theorem isEquivalence_of_isIntegralTransform_product {Φ}
    (hΦ : IsIntegralTransform.{u} (associativeMonoidal (qcProj (point k)))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X))
      (qcMonoidalPullback (toPoint X'))
      (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
      (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X')))
      (qcMonoidalPullback_proj _) Φ) : InfinityCat.IsEquivalence Φ :=
  isEquivalence_of_isIntegralTransform_of_lift _ _ _ (isEquivalenceOver_lift_toPoint X X') hX
    (point.isPerfectQC k
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) hX' hΦ

end Product

end FurtherTheorems.IntegralTransforms

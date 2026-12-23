import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformPushforward

/-!
# Integral transforms along perfect morphisms are natural in the source and the base

Let `f : X ⟶ Y` and `f₂ : X₂ ⟶ Y₂` be maps of prestacks over a commutative ring whose fibre
products with affine schemes are perfect stacks, and let `u : X ⟶ X₂` and `w : Y ⟶ Y₂` commute with
them.  The transform of a kernel for `f` and any `g : X' ⟶ Y`, restricted along pullback by `u` and
`w`, is the transform of the pushed forward kernel for `f₂` and `g ≫ w`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_restricted_pushforward`: the naturality.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X X' Y X₂ Y₂ : Prestack k} {f : X ⟶ Y} {f₂ : X₂ ⟶ Y₂}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hf₂ : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y₂), IsPerfectQC (fibreProduct a f₂))
  (g : X' ⟶ Y) (u : X ⟶ X₂) (w : Y ⟶ Y₂) (h : u ≫ f₂ = f ≫ w)

include hf hf₂ in
/-- **Integral transforms along perfect morphisms are natural in the source and the base.** -/
theorem exists_restricted_pushforward {Φ} (hΦ : IsKernelTransform f g Φ) {Φ₂}
    (hΦ₂ : IsKernelTransform f₂ (g ≫ w) Φ₂) :
    ∃ G S R, ∃ Ψ : _ ⟶ (linearQC f₂ (pathReplacement.proj g ≫ w) : SSet.{u + 1}),
      IsPushforward (fibreProductMap u (𝟙 X') w h (Category.id_comp _)) G ∧
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback u) S ∧
      IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (replacementMap g w)) R ∧
      IsRestrictedFamily (S ≫ qcRestriction f w) (qcRestriction (pathReplacement.proj g) w) Φ Ψ ∧
      CommutesWithPostcomposition R (𝟙 _) (G ≫ Φ₂) Ψ := by
  let d := fibreProductMap (f' := f₂) u (𝟙 X') w h (Category.id_comp (g ≫ w))
  let p := replacementMap g w
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hc := fun {U V : Prestack k} (e : U ⟶ V) =>
    preservesSmallColimits_qcMonoidalPullback_of_commRing e
  have := quasicategory_nDelta_one.{u + 1}
  have := (hδ (fibreProduct f g)).isCoCartesianFibration.1
  have := (hδ (fibreProduct f₂ (g ≫ w))).isCoCartesianFibration.1
  have := (hδ (pathReplacement g)).isCoCartesianFibration.1
  have := (hδ (pathReplacement (g ≫ w))).isCoCartesianFibration.1
  have : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    have := (hδ U).isCoCartesianFibration.1
    quasicategory_fibre _ _
  -- the transform of the pushed forward kernel
  obtain ⟨G, Ψ₂, hG, hΨ₂, hG₂⟩ := exists_transform_qcPushforward hf₂ d
    (isPerfectQC_fibreProduct_fibreProductMap hf hf₂ g u w h) hΦ₂
    ((hm (fibreProduct.toPathReplacement f₂ (g ≫ w))).comp_proj (hm d))
  -- restriction of the transform along `u` and `w`
  obtain ⟨S, hS⟩ : ∃ S, IsInducedModuleMap (associativeMonoidal (qcProj X₂))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f₂) (qcMonoidalPullback (f ≫ w))
      (qcMonoidalPullback u) S := by
    obtain ⟨S, hS, hSa⟩ := (hm u).exists_moduleMap (qcMonoidalPullback f₂)
    rw [← h, qcMonoidalPullback_comp]
    exact ⟨S, hS, hSa⟩
  have hgv : qcMonoidalPullback (pathReplacement.proj (g ≫ w)) ≫ qcMonoidalPullback p =
      qcMonoidalPullback (pathReplacement.proj g ≫ w) := by
    rw [← qcMonoidalPullback_comp, replacementMap_proj]
  obtain ⟨R, hR⟩ : ∃ R, IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
      (associativeMonoidal (qcProj (pathReplacement g)))
      (qcMonoidalPullback (pathReplacement.proj (g ≫ w)))
      (qcMonoidalPullback (pathReplacement.proj g ≫ w)) (qcMonoidalPullback p) R := by
    obtain ⟨R, hR, hRa⟩ := (hm p).exists_moduleMap
      (qcMonoidalPullback (pathReplacement.proj (g ≫ w)))
    rw [← hgv]
    exact ⟨R, hR, hRa⟩
  have hS₁ : (S ≫ qcRestriction f w) ≫
        toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      toAlgebra (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂) ≫
        qcMonoidalPullback w := by
    rw [Category.assoc, qcRestriction_toAlgebra, reassoc_of% hS.1]
  have hS₂ : (S ≫ qcRestriction f w) ≫
        arrow (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) =
      arrow (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (qcMonoidalPullback u) := by
    rw [Category.assoc, qcRestriction_arrow, hS.2]
  have hgw := (qcMonoidalPullback_comp (pathReplacement.proj g) w).symm
  obtain ⟨Res, hRes⟩ := exists_restriction (hδ Y) (hδ Y₂) (hδ X) (hδ X₂) (hδ (pathReplacement g))
    (hm f) (hm f₂) (hm (pathReplacement.proj g)) (hm w) (hm u)
    (hm (pathReplacement.proj g ≫ w)) hS₁ hS₂ (qcRestriction_toAlgebra w _)
    (qcRestriction_arrow w _) hgw (hc u)
  have hΨ : (Φ ≫ Res) ≫ Subcomplex.ι _ ≫
      (ihom _).map (qcRestriction (pathReplacement.proj g) w) =
      Φ ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre (S ≫ qcRestriction f w)).app _ :=
    (Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hRes)
  have hΨt : IsIntegralTransform (associativeMonoidal (qcProj Y₂))
      (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂)
      (qcMonoidalPullback (pathReplacement.proj g ≫ w))
      (qcMonoidalPullback (fibreProduct.fst f₂ (g ≫ w)) ≫ qcMonoidalPullback d)
      (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (qcMonoidalPullback_proj _)
      (Φ ≫ Res) :=
    isIntegralTransform_of_restricted hS₂ (qcRestriction_arrow w _) (hm f₂) (hm _)
      ⟨(hm _).comp_proj (hm d), fun e he => (hm d).2 _ ((hm _).2 e he)⟩
      (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, h]) hgw
      (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProductMap_fst])
      hΦ hΨ
  -- values across the equivalence of path replacements
  have hsq : qcMonoidalPullback (fibreProduct.toPathReplacement f₂ (g ≫ w)) ≫
        qcMonoidalPullback d =
      qcMonoidalPullback p ≫ qcMonoidalPullback (fibreProduct.toPathReplacement f g) := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProductMap_toPathReplacement]
  have hve := ((isEquivalence_qcMonoidalPullback_pathReplacementMap g w).isEquivalenceOver
    (hδ _).isCoCartesianFibration (hδ _).isCoCartesianFibration
    (hm p).1).isEquivalence_fibreMap (NDelta.corolla 1)
  obtain ⟨G₁, adj₁, -, -⟩ := exists_qcPushforward_toPathReplacement hq f hf g
  obtain ⟨G', ⟨adj'⟩⟩ := exists_isPushforward hq (fibreProduct.toPathReplacement f g) adj₁
  have key : ∀ {x} {hx : x ≫ associativeMonoidal (qcProj (fibreProduct f g)) =
      associativeMonoidal (qcProj (pathReplacement (g ≫ w)))} {c e},
      x = qcMonoidalPullback p ≫ qcMonoidalPullback (fibreProduct.toPathReplacement f g) →
      IsRightAdjointValue x hx c e →
      IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
        (qcMonoidalPullback_proj _) ((qcMonoidalPullback p).app _ c) e := by
    rintro x hx c e rfl hv
    exact isRightAdjointValue_of_comp hve ⟨inferInstance, inferInstance, G'.hom, ⟨adj'⟩⟩ hv
  have hcomm : CommutesWithPostcomposition R (𝟙 _) Ψ₂ (Φ ≫ Res) :=
    IsIntegralTransform.commutesWithPostcomposition (hδ Y₂) (hδ X₂) (hδ _) (hδ _) (hδ _) (hδ _)
      (hm p) (IsMonoidalFunctor.id _) hgv (Category.comp_id _)
      ((Category.comp_id _).trans hsq) (hc p) (fun _ _ hv => key hsq hv) hR
      ((Category.id_comp _).trans (Category.comp_id _).symm) hΨ₂ hΨt
  refine ⟨G, S, R, Φ ≫ Res, hG, hS, hR, hΨ, ?_⟩
  have hRl : IsLinearFunctor (associativeMonoidal (qcProj Y₂))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
        (qcMonoidalPullback (pathReplacement.proj (g ≫ w))))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g ≫ w))) R := by
    have key : ∀ {g'}, qcMonoidalPullback (pathReplacement.proj (g ≫ w)) ≫ qcMonoidalPullback p =
        g' → ∀ R', IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
          (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj (g ≫ w))) g' (qcMonoidalPullback p) R' →
        IsLinearFunctor (associativeMonoidal (qcProj Y₂))
          (toAlgebra (associativeMonoidal (qcProj (pathReplacement (g ≫ w))))
            (qcMonoidalPullback (pathReplacement.proj (g ≫ w))))
          (toAlgebra (associativeMonoidal (qcProj (pathReplacement g))) g') R' := by
      rintro _ rfl R' hR'
      exact ⟨hR'.1, fun _ he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hR'.1 hR'.2 (hm p)
        (hm _) (hδ Y₂).isCoCartesianFibration (hδ _).isCoCartesianFibration
        (hδ _).isCoCartesianFibration he⟩
    exact key hgv R hR
  have := (isIsofibration_toAlgebra
    (f := qcMonoidalPullback (pathReplacement.proj g ≫ w)) (hδ Y₂).isCoCartesianFibration
    (hδ (pathReplacement g)).isCoCartesianFibration).2.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{u} (associativeMonoidal (qcProj Y₂))
      (toAlgebra (associativeMonoidal (qcProj X₂)) (qcMonoidalPullback f₂))
      (toAlgebra (associativeMonoidal (qcProj (pathReplacement g)))
        (qcMonoidalPullback (pathReplacement.proj g ≫ w))) : SSet.{u + 1}) :=
    quasicategory_linearFunctorsOn fun F =>
      ∃ hF : IsLinearFunctor (associativeMonoidal (qcProj Y₂)) _ _ F,
        SSet.PreservesSmallColimits.{u} hF.underlying
  exact commutesWithPostcomposition_of_equivalent hRl
    (hR.preservesSmallColimits_underlying (hδ Y₂) (hδ _) (hδ _) (hm _) (hm p) hgv hRl (hc p))
    hG₂ hcomm

end FurtherTheorems.PerfectTransforms

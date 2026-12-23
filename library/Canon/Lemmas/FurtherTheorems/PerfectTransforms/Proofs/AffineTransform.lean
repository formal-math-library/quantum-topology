import Canon.Lemmas.FurtherTheory.QCModule.ModulePullback
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.ConservativeDescent
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.AffineCover
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryConservative
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.PullbackTransform
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformTarget

/-!
# Integral transforms along a perfect morphism to an affine

Let `f : X ⟶ Y` be a map of prestacks whose fibre products with affine schemes over `Y` are perfect
stacks, and let `v : U ⟶ Y` be a map from an affine, where `Y` has affine diagonal.  The fibre
product `W` of `f` and `v` is a perfect stack, so that transforms for `W ⟶ Y` and `v` are
equivalences.  They descend to `X`: restriction of linear functors along pushforward from `W` to `X`
is conservative, it takes the transform of a kernel to that of its pullback, and pullback of kernels
has a section.  Nothing is assumed of `X`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_of_isStronglyInitial`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X Y U : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hY : HasAffineDiagonal Y.proj) {o : U.points _⦋0⦌} (ho : IsStronglyInitial o) (v : U ⟶ Y)

include hf hY ho in
/-- **Integral transforms to an affine are equivalences.** -/
theorem isEquivalence_of_isStronglyInitial {Φ} (hΦ : IsKernelTransform f v Φ) :
    InfinityCat.IsEquivalence Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hc := fun {U V : Prestack k} (e : U ⟶ V) =>
    preservesSmallColimits_qcMonoidalPullback_of_commRing e
  let hs := fun {U V : Prestack k} (e : U ⟶ V) => isSymmetricMonoidalFunctor_qcPullback hq e
  have := quasicategory_nDelta_one.{u + 1}
  have hQ : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    have := (hδ U).isCoCartesianFibration.1
    quasicategory_fibre _ _
  have hcoc := fun U : Prestack k => exists_monoidalProduct (C := qcMonoidal hq U)
    (qc_stable_cocomplete hq U).2.1 (preservesColimitsInEachVariable_qc hq hmod U)
  let p := fibreProduct.fst f v
  let e : fibreProduct (p ≫ f) v ⟶ fibreProduct f v := fibreProduct.mapLeft (g := v) p rfl
  let c := fibreProduct.toPathReplacement f v
  have hv := isPerfectQC_fibreProduct_of_hasAffineDiagonal hY ho v
  have he := isPerfectQC_fibreProduct_mapLeft hf hY ho v
  -- pushforward along the three maps
  obtain ⟨Gp, adjp, hGp, hpfp⟩ := exists_qcPushforward_fst hq v hv f
  obtain ⟨Ge, adje, hGe, hpfe⟩ := exists_qcPushforward_of_perfect_fibres hq e he
  obtain ⟨Gc, adjc, hGc, hpfc⟩ := exists_qcPushforward_toPathReplacement hq f hf v
  obtain ⟨Gc', ⟨adjc'⟩⟩ := exists_isPushforward hq c adjc
  obtain ⟨φ, hφ, hM, hN, R, a, ha, hR⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq Y) (C := qcMonoidal hq (pathReplacement v))
    (E := qcMonoidal hq (fibreProduct f v)) (hs c) (Limits.pullback.lift_fst _ _ _)
    (hm (pathReplacement.proj v)) (hm c) adjc hGc hpfc
  obtain ⟨β, hβ, hMb, hNb, Rb, ab, hab, hRb⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq X) (C := qcMonoidal hq X) (E := qcMonoidal hq (fibreProduct f v)) (hs p)
    (Limits.pullback.lift_fst _ _ _) (IsMonoidalFunctor.id _) (hm p) adjp hGp hpfp
  obtain ⟨ψ, hψ, hM', hN', R', r, hr, hR'⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq X) (C := qcMonoidal hq (fibreProduct f v))
    (E := qcMonoidal hq (fibreProduct (p ≫ f) v)) (hs e) (Limits.pullback.lift_fst _ _ _) (hm p)
    (hm e) adje hGe hpfe
  obtain ⟨hDK, Q, hQ', hQc⟩ := hcoc (fibreProduct f v)
  obtain ⟨hEK, P, hP, hPc⟩ := hcoc (fibreProduct (p ≫ f) v)
  have hsq : qcMonoidalPullback p ≫ qcMonoidalPullback (fibreProduct.fst (p ≫ f) v) =
      qcMonoidalPullback p ≫ qcMonoidalPullback e := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProduct.mapLeft_fst]
  have hfc : qcMonoidalPullback f ≫ qcMonoidalPullback p =
      qcMonoidalPullback (pathReplacement.proj v) ≫ qcMonoidalPullback c := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_proj]
  -- the transform of a pushed forward kernel
  obtain ⟨G, Ψ₁, hG, hΨ₁, hGΨ⟩ := exists_transform_qcPushforward hf e he hΦ
    ((hm c).comp_proj (hm e))
  obtain ⟨hE₁, hE₂, ⟨adj⟩⟩ := id hG
  obtain ⟨hM₁, hN₁, F, G₁, a₁, ha₁, hFa, hG₁, hcomp⟩ := exists_restriction_pullback (hδ Y) (hδ X)
    (hδ (fibreProduct f v)) (hδ (pathReplacement v)) (hδ (fibreProduct f v))
    (hδ (fibreProduct (p ≫ f) v)) (hm f) (hm p) (hm (pathReplacement.proj v)) (hm p) (hm _) (hm c)
    (hm e) hfc hsq (hc p) (hc _) (hc e) hφ ha hR hβ hab hRb hψ hr hR' hDK hQ' hQc.1 hEK hP hPc.1
    adjc' adj fun Θ hΘ => isEquivalence_transform_mapLeft hf hY ho v hΘ
  have hfp : IsMonoidalFunctor (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj (fibreProduct f v)))
      (qcMonoidalPullback f ≫ qcMonoidalPullback p) :=
    ⟨(hm f).comp_proj (hm p), fun x hx => (hm p).2 _ ((hm f).2 x hx)⟩
  have := (isIsofibration_toAlgebra (f := qcMonoidalPullback (pathReplacement.proj v))
    (hδ Y).isCoCartesianFibration (hδ (pathReplacement v)).isCoCartesianFibration).2.2.1
  have := ((hm f).isLeftTensored_module (hδ Y) (hδ X)).isCoCartesianFibration.1
  have := (hfp.isLeftTensored_module (hδ Y) (hδ (fibreProduct f v))).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal (qcProj Y))
      (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying (associativeMonoidal (qcProj Y))
      (toAlgebra (associativeMonoidal (qcProj (fibreProduct f v)))
        (qcMonoidalPullback f ≫ qcMonoidalPullback p)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  obtain ⟨hL₀, hL₁, Rr, Rl, hRr, hRl, ⟨ar⟩⟩ := exists_adjoint_restrictions.{u}
    (s := toAlgebra (associativeMonoidal (qcProj (pathReplacement v)))
      (qcMonoidalPullback (pathReplacement.proj v))) ha₁ hG₁
  -- the transform of the base change
  obtain ⟨Φ', hΦ', hΦe⟩ : ∃ Φ', IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj (fibreProduct f v)))
      (qcMonoidalPullback f ≫ qcMonoidalPullback p)
      (qcMonoidalPullback (pathReplacement.proj v))
      (qcMonoidalPullback (fibreProduct.fst (p ≫ f) v))
      (qcMonoidalPullback c ≫ qcMonoidalPullback e) ((hm c).comp_proj (hm e)) Φ' ∧
        InfinityCat.IsEquivalence Φ' := by
    have hpf := isPerfectQC_fibreProduct_fst_comp hY ho f v hf
    obtain ⟨Φ', hΦ'⟩ := exists_isKernelTransform hpf v
    have h := isEquivalence_of_isPerfectQC hY ho (p ≫ f) v
      (isPerfectQC_fibreProduct_right ho f v hf) hpf hΦ'
    have key : ∀ {x y} (_ : qcMonoidalPullback (p ≫ f) = x)
        (_ : qcMonoidalPullback (fibreProduct.toPathReplacement (p ≫ f) v) = y)
        (hy : y ≫ associativeMonoidal (qcProj (fibreProduct (p ≫ f) v)) =
          associativeMonoidal (qcProj (pathReplacement v))),
        ∃ Φ', IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
          (associativeMonoidal (qcProj (fibreProduct f v))) x
          (qcMonoidalPullback (pathReplacement.proj v))
          (qcMonoidalPullback (fibreProduct.fst (p ≫ f) v)) y hy Φ' ∧
            InfinityCat.IsEquivalence Φ' := by
      rintro _ _ rfl rfl hy
      exact ⟨Φ', hΦ', h⟩
    exact key (qcMonoidalPullback_comp _ _)
      (by rw [← qcMonoidalPullback_comp, fibreProduct.mapLeft_toPathReplacement]) _
  have hΦl : IsIntegralTransform.{u} (associativeMonoidal (qcProj Y))
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)
      (qcMonoidalPullback (pathReplacement.proj v))
      (qcMonoidalPullback p ≫ qcMonoidalPullback e) (qcMonoidalPullback c ≫ qcMonoidalPullback e)
      ((hm c).comp_proj (hm e)) (Φ' ≫ Rl) :=
    isIntegralTransform_of_restricted (a := 𝟙 _) (R := 𝟙 _) hFa (Category.id_comp _) (hm f)
      (hm _) ⟨(hm p).comp_proj (hm e), fun x hx => (hm e).2 _ ((hm p).2 x hx)⟩
      (Category.id_comp _).symm (Category.id_comp _) hsq hΦ' (by
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, hRl])
  have : Quasicategory (linearQC f (pathReplacement.proj v) : SSet.{u + 1}) := hL₀
  have h₁ := hGΨ.trans (hΨ₁.areNaturallyEquivalent (hδ Y) (hδ X) (hδ _) (hδ _) hΦl)
  have h₂ := hcomp hΦ hΦ' (Ψ := Φ ≫ Rr)
    ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) hRr))
  -- the diagonal
  obtain ⟨d, hd⟩ : ∃ d : fibreProduct f v ⟶ fibreProduct (p ≫ f) v, d ≫ e = 𝟙 _ := by
    have hpb := fibreProduct.isPullback_fst_mapLeft p f v
    refine ⟨ObjectProperty.homMk (Over.homMk (hpb.lift (𝟙 _) (𝟙 _) rfl) ?_),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hpb.lift_snd _ _ _))⟩
    exact (congrArg (_ ≫ ·) (Over.w e.hom)).symm.trans ((hpb.lift_snd_assoc _ _ _ _).trans
      (Category.id_comp _))
  have hkd : AreNaturallyEquivalent (kernelPullback e ≫ kernelPullback d) (𝟙 _) := by
    have h : kernelPullback e ≫ kernelPullback d = 𝟙 _ := by
      refine (cancel_mono (Subcomplex.ι _)).1 ((congrArg (Subcomplex.ι _ ≫ ·)
        ((qcMonoidalPullback_comp d e).symm.trans ?_)).trans ((Category.comp_id _).trans
          (Category.id_comp _).symm))
      rw [hd]
      exact FurtherTheory.associativeFunctor_qcPullback_id _
    rw [h]
    exact areNaturallyEquivalent_refl _
  have hW := isPerfectQC_fibreProduct_right ho f v hf
  obtain ⟨_, -, hWp, -, -⟩ :=
    (isPresentablySymmetricMonoidal_qc hq hmod hW.compact.1).exists_product
  obtain ⟨_, -, hEp, -, -⟩ := (isPresentablySymmetricMonoidal_qc hq hmod
    (isPerfectQC_fibreProduct_of_affine hY ho (p ≫ f) v hW).compact.1).exists_product
  obtain ⟨s, -, ⟨ad⟩⟩ := exists_section_terminalPart
    (hasTerminalArrows_of_preservesSmallColimits hEp hWp (hc d))
  have hcons : IsConservative Rr := by
    have key := isConservative_restriction_fst hY ho f v hFa ha₁
      (P := fun H => ∃ h : IsLinearFunctor (associativeMonoidal (qcProj Y))
        (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
        (toAlgebra (associativeMonoidal (qcProj (pathReplacement v)))
          (qcMonoidalPullback (pathReplacement.proj v))) H,
            SSet.PreservesSmallColimits.{u} h.underlying)
      (Q := fun H => ∃ h : IsLinearFunctor (associativeMonoidal (qcProj Y))
        (toAlgebra (associativeMonoidal (qcProj (fibreProduct f v)))
          (qcMonoidalPullback f ≫ qcMonoidalPullback p))
        (toAlgebra (associativeMonoidal (qcProj (pathReplacement v)))
          (qcMonoidalPullback (pathReplacement.proj v))) H,
            SSet.PreservesSmallColimits.{u} h.underlying)
      fun _ _ hH => exists_preservesSmallColimits_comp ha₁.2.1 hG₁ hH
    exact (congrArg IsConservative ((cancel_mono (Subcomplex.ι _)).1 hRr)).mpr key
  exact isEquivalence_of_retraction
    (Φ := (ObjectProperty.homMk Φ : (⟨_, hQ (fibreProduct f v)⟩ : QCat.{u + 1}) ⟶ ⟨_, hL₀⟩))
    (Φ' := (ObjectProperty.homMk Φ' :
      (⟨_, hQ (fibreProduct (p ≫ f) v)⟩ : QCat.{u + 1}) ⟶ ⟨_, hL₁⟩))
    hΦe adj ad ar hkd h₁ h₂ hcons

end FurtherTheorems.PerfectTransforms

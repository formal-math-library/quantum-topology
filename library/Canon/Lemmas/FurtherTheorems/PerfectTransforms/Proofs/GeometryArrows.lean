import Canon.Bridge.Proofs.InfinityCat.LinearTransform.InducedPostcomposition
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.AffineTransform
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LocalValues
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.RestrictedArrows
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.RestrictedPushforward
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.SquareArrows
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformFactorisation
import Canon.Lemmas.FurtherNotions.KernelTransform

/-!
# Universal arrows to restriction of linearity, for affine targets

Let `f : X ⟶ Y` be a map of prestacks whose fibre products with affine schemes over `Y` are perfect
stacks, where `Y` has affine diagonal.  Functors from sheaves on `X` to sheaves on an affine `U`
over `X` that are linear over sheaves on `X` are linear over sheaves on `Y`.  This restriction is
pushforward along the graph of `U ⟶ X` in terms of kernels, so that it has universal arrows.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_isUniversalArrow_restriction`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X Y U : Prestack k}

/-- The path replacement maps to itself by the identity. -/
theorem toPathReplacement_id (v : U ⟶ X) :
    fibreProduct.toPathReplacement (𝟙 X) v = 𝟙 (pathReplacement v) :=
  fibreProduct.hom_ext ((fibreProduct.toPathReplacement_fst _ _).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
    ((fibreProduct.toPathReplacement_snd _ _).trans (Category.id_comp _).symm)
    ((fibreProduct.toPathReplacement_path _ _).trans (Category.id_comp _).symm)

/-- The fibre products of the identity with affine schemes are perfect. -/
theorem isPerfectQC_fibreProduct_id (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ X) :
    IsPerfectQC (fibreProduct a (𝟙 X)) := by
  rw [isPerfectQC_fibreProduct_comm]
  exact (PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence
    (pathReplacement.isWeakEquivalence_fibre_incl a)).1
      (isPerfectQC_of_isStronglyInitial (AffineOpenPoints.isStronglyInitial_identityPoint A))

/-- **Functors linear over the source** are the transforms of unique kernels. -/
theorem exists_isKernelTransform_id (v : U ⟶ X) :
    ∃ T, IsKernelTransform (𝟙 X) v T ∧ InfinityCat.IsEquivalence T := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  have := quasicategory_nDelta_one.{u + 1}
  have := (hδ (pathReplacement v)).isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj (pathReplacement v))) :
      SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨hK, Q, hQ, hQc⟩ := exists_monoidalProduct (C := qcMonoidal hq (pathReplacement v))
    (qc_stable_cocomplete hq _).2.1 (preservesColimitsInEachVariable_qc hq hmod _)
  obtain ⟨T, hT, hTe⟩ := exists_transform_id (hδ X) (hδ (pathReplacement v))
    (isMonoidalFunctor_qcMonoidalPullback hq (pathReplacement.proj v))
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) hK hQ hQc.1
  have key : ∀ {x y} (_ : x = 𝟙 _) (_ : y = 𝟙 _)
      (hy : y ≫ associativeMonoidal (qcProj (pathReplacement v)) =
        associativeMonoidal (qcProj (pathReplacement v))),
      ∃ T, IsIntegralTransform.{u} (associativeMonoidal (qcProj X)) (associativeMonoidal (qcProj X))
        x (qcMonoidalPullback (pathReplacement.proj v))
        (qcMonoidalPullback (pathReplacement.proj v)) y hy T ∧ InfinityCat.IsEquivalence T := by
    rintro _ _ rfl rfl hy
    exact ⟨T, hT, hTe⟩
  exact key (FurtherTheory.associativeFunctor_qcPullback_id _) (by
    rw [toPathReplacement_id]
    exact FurtherTheory.associativeFunctor_qcPullback_id _) _

/-- Restriction of actions commutes with pullback. -/
theorem comp_qcRestriction {U' : Prestack k} {v : U ⟶ X} {v' : U' ⟶ X} {w : U' ⟶ U} (f : X ⟶ Y)
    {φ : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback (v ≫ f)) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj U')) (qcMonoidalPullback (v' ≫ f))}
    (hφ : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback w) φ)
    {ψ : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback v) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj U')) (qcMonoidalPullback v')}
    (hψ : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback w) ψ) :
    φ ≫ qcRestriction v' f = qcRestriction v f ≫ ψ := by
  refine hom_ext_module ?_ ?_
  · rw [Category.assoc, Category.assoc, hψ.1, qcRestriction_toAlgebra, qcRestriction_toAlgebra,
      reassoc_of% hφ.1]
  · rw [Category.assoc, Category.assoc, hψ.2, qcRestriction_arrow,
      reassoc_of% qcRestriction_arrow f v, hφ.2]

variable {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hY : HasAffineDiagonal Y.proj) {o : U.points _⦋0⦌} (ho : IsStronglyInitial o) (v : U ⟶ X)
  {s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
  (hs₁ : s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f)
  (hs₂ : s ≫ arrow _ _ = arrow _ _)
  {J : (linearQC (𝟙 X) v : SSet.{u + 1}) ⟶ linearQC f (v ≫ f)}
  (hJ : J ≫ Subcomplex.ι _ ≫ (ihom _).map (qcRestriction v f) =
    Subcomplex.ι _ ≫ (MonoidalClosed.pre s).app _)

include hf hY ho hs₁ hs₂ hJ in
/-- **Universal arrows to restriction of linearity** exist for affine targets. -/
theorem exists_isUniversalArrow_restriction (F : (linearQC f (v ≫ f) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (N : _) (θ : Edge F (J.app _ N)), InfinityCat.IsUniversalArrow J θ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  obtain ⟨T, hT, hTe⟩ := exists_isKernelTransform_id v
  obtain ⟨Φ, hΦ⟩ := exists_isKernelTransform hf (v ≫ f)
  have hΦe := isEquivalence_of_isStronglyInitial hf hY ho (v ≫ f) hΦ
  obtain ⟨G, S, R, Ψ, ⟨h₀, h₁, ⟨adj⟩⟩, hS, hR, hΨ, Ψ', hΨ', hn⟩ :=
    exists_restricted_pushforward isPerfectQC_fibreProduct_id hf v (𝟙 X) f rfl hT hΦ
  obtain ⟨SB, cB, hSB, -, hcB, hcB'⟩ := FurtherNotions.KernelTransform.exists_isEquivalence_linearQC
    (𝟙 X) v
  obtain ⟨SA, cA, hSA, -, hcA, hcA'⟩ := FurtherNotions.KernelTransform.exists_isEquivalence_linearQC
    f (v ≫ f)
  obtain ⟨SP, P, hSP, hP⟩ : ∃ SP, ∃ P : (linearQC f (pathReplacement.proj v ≫ f) : SSet.{u + 1}) ⟶
      linearQC f (v ≫ f), IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl v))
        SP ∧ P ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map SP := by
    obtain ⟨SP, P, hSP, -, hP⟩ := IsMonoidalFunctor.exists_isInducedModuleMap_isEquivalence.{u}
      (r := toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f)) (hδ Y)
      (hδ (pathReplacement v)) (hδ U) (hm (pathReplacement.proj v ≫ f))
      (hm (pathReplacement.incl v)) (FurtherTheory.isEquivalence_associativeFunctor_incl v)
      (g' := qcMonoidalPullback (v ≫ f))
      (by rw [← qcMonoidalPullback_comp, ← Category.assoc, pathReplacement.incl_proj])
      ((hm f).isCoCartesianFibration_module (hδ Y).isCoCartesianFibration
        (hδ X).isCoCartesianFibration)
    exact ⟨SP, P, hSP, hP⟩
  have hRP : R ≫ SP = SA := by
    refine hom_ext_module ?_ ?_
    · rw [Category.assoc, hSP.1, hR.1, hSA.1]
    · rw [Category.assoc, hSP.2, reassoc_of% hR.2, hSA.2, ← Functor.map_comp,
        ← qcMonoidalPullback_comp, incl_replacementMap]
  have hrestr := comp_qcRestriction f hSP hSB
  have hSs : S ≫ qcRestriction (𝟙 X) f = s := by
    refine hom_ext_module ?_ ?_
    · rw [Category.assoc, qcRestriction_toAlgebra, reassoc_of% hS.1, hs₁]
    · rw [Category.assoc, qcRestriction_arrow, hS.2, hs₂]
      exact (congrArg (fun w => _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map w)
        (FurtherTheory.associativeFunctor_qcPullback_id X)).trans
          ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  have e₁ : Ψ' ≫ P = G ≫ Φ ≫ cA := by
    refine (cancel_mono (Subcomplex.ι _)).1 ?_
    simp only [Category.assoc, hP, hcA', ← hRP, reassoc_of% hΨ', Functor.map_comp]
  have e₂ : Ψ ≫ P = (T ≫ cB) ≫ J := by
    refine cocontinuousLinearFunctors_hom_ext (qcMonoidalPullback_comp v f).symm
      (qcRestriction_toAlgebra f v) (qcRestriction_arrow f v) ?_
    have h₁ : (Ψ ≫ P) ≫ Subcomplex.ι _ ≫ (ihom _).map (qcRestriction v f) =
        T ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre s).app _ ≫ (ihom _).map SB := by
      have h := hΨ.trans (congrArg (fun t => T ≫ Subcomplex.ι _ ≫ (MonoidalClosed.pre t).app _) hSs)
      rw [Category.assoc, reassoc_of% hP, ← Functor.map_comp, hrestr, Functor.map_comp]
      simpa only [Category.assoc] using congrArg (· ≫ (ihom _).map SB) h
    have h₂ : ((T ≫ cB) ≫ J) ≫ Subcomplex.ι _ ≫ (ihom _).map (qcRestriction v f) =
        T ≫ Subcomplex.ι _ ≫ (ihom _).map SB ≫ (MonoidalClosed.pre s).app _ := by
      rw [Category.assoc, hJ, Category.assoc, reassoc_of% hcB']
    exact h₁.trans ((congrArg (fun t => T ≫ Subcomplex.ι _ ≫ t)
      ((MonoidalClosed.pre s).naturality SB).symm).trans h₂.symm)
  have hL := (hTe.comp hcB).2.1
  have hM := hcA.2.1
  have h := hn.comp_right P
  rw [e₁, Category.id_comp, e₂] at h
  exact exists_isUniversalArrow_of_equivalences (K := ⟨_, h₀⟩) (L := ⟨_, hL⟩) (M := ⟨_, hM⟩)
    (N := ⟨_, h₁⟩) (T := ObjectProperty.homMk (T ≫ cB)) (J := ObjectProperty.homMk J)
    (E := ObjectProperty.homMk (Φ ≫ cA)) adj (hTe.comp hcB) (hΦe.comp hcA) h.symm F

end FurtherTheorems.PerfectTransforms

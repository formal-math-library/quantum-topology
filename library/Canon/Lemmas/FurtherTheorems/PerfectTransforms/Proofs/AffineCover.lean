import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryInduced
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryTransform

/-!
# Transforms of an affine base change along itself

Let `f : X ⟶ Y` be a map of prestacks whose fibre products with affine schemes over `Y` are perfect
stacks, and let `v : U ⟶ Y` be a map from an affine, where `Y` has affine diagonal.  The fibre
product `W` of `f` and `v` is affine over `X`, and its own fibre product over `X` is that of
`W ⟶ X ⟶ Y` and `v`.  Sheaves on the latter are the functors from sheaves on `W` to sheaves on `W`
that preserve colimits and are linear over sheaves on `X`; nothing is assumed of `X`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isPerfectQC_fibreProduct_mapLeft`: the projections.
* `FurtherTheorems.PerfectTransforms.isExchangeEquivalence_mapLeft`: base change.
* `FurtherTheorems.PerfectTransforms.isEquivalence_transform_mapLeft`: the transforms.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.leftModuleOfFunctor IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X Y U : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hY : HasAffineDiagonal Y.proj) {o : U.points _⦋0⦌} (ho : IsStronglyInitial o) (v : U ⟶ Y)

include hf hY ho in
/-- The projections of the fibre product of an affine base change with itself have perfect
fibres. -/
theorem isPerfectQC_fibreProduct_mapLeft (A : (animatedAlgebras k) _⦋0⦌)
    (t : Spec A ⟶ fibreProduct f v) :
    IsPerfectQC (fibreProduct t (fibreProduct.mapLeft (g := v) (fibreProduct.fst f v) rfl)) :=
  isPerfectQC_fibreProduct_of_comp _ (fibreProduct.snd f v)
    (by rw [fibreProduct.mapLeft_snd]
        exact isPerfectQC_fibreProduct_snd (isPerfectQC_fibreProduct_fst_comp hY ho f v hf) v)
    (isPerfectQC_fibreProduct_snd hf v) A t

open CartesianMonoidalCategory (fst) in
include hY ho in
/-- **Base change for an affine map along itself.** -/
theorem isExchangeEquivalence_mapLeft (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {G : underlyingQCat (qcMonoidal hq (fibreProduct f v)) ⟶ underlyingQCat (qcMonoidal hq X)}
    (adj : InfinityCat.Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f v))) G)
    {G' : underlyingQCat (qcMonoidal hq (fibreProduct (fibreProduct.fst f v ≫ f) v)) ⟶
      underlyingQCat (qcMonoidal hq (fibreProduct f v))}
    (adj' : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
      (fibreProduct.mapLeft (g := v) (fibreProduct.fst f v) rfl))) G') :
    IsExchangeEquivalence adj adj'
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f v)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (fibreProduct.fst f v ≫ f) v)))
      (fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f v)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.mapLeft (g := v) (fibreProduct.fst f v) rfl))).hom) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  exact isExchangeEquivalence_qc_of_isPullback hq D hD hnat hp (fibreProduct.leftFibrations_fst f v)
    (fibreProduct.isPullback_fst_mapLeft (fibreProduct.fst f v) f v)
    (exists_descendedPushforward_fst hq D hD hDs hp v
      (isPerfectQC_fibreProduct_of_hasAffineDiagonal hY ho v) f).1 adj adj'

include hf hY ho in
/-- **Transforms of an affine map along itself are equivalences.** -/
theorem isEquivalence_transform_mapLeft {Θ}
    (hΘ : IsIntegralTransform.{u} (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (fibreProduct f v)))
      (𝟙 _ ≫ qcMonoidalPullback (fibreProduct.fst f v))
      (qcMonoidalPullback (fibreProduct.fst f v))
      (qcMonoidalPullback (fibreProduct.fst (fibreProduct.fst f v ≫ f) v))
      (qcMonoidalPullback (fibreProduct.mapLeft (g := v) (fibreProduct.fst f v) rfl))
      (qcMonoidalPullback_proj _) Θ) : InfinityCat.IsEquivalence Θ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let p := fibreProduct.fst f v
  let e : fibreProduct (p ≫ f) v ⟶ fibreProduct f v := fibreProduct.mapLeft (g := v) p rfl
  let hs := fun {U V : Prestack k} (e : U ⟶ V) => isSymmetricMonoidalFunctor_qcPullback hq e
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hW := isPerfectQC_fibreProduct_right ho f v hf
  let hp := fun {U : Prestack k} (hU : IsPerfectQC U) =>
    isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1
  have hpm : IsMonoidalFunctor (associativeMonoidal (qcProj X))
      (associativeMonoidal (qcProj (fibreProduct f v))) (𝟙 _ ≫ qcMonoidalPullback p) := by
    rw [Category.id_comp]
    exact hm p
  have hpc : (𝟙 _ ≫ qcMonoidalPullback p) ≫ Limits.pullback.fst _ (NDelta.cut 1) =
      Limits.pullback.fst _ (NDelta.cut 1) ≫ qcPullback p := by
    rw [Category.id_comp]
    exact Limits.pullback.lift_fst _ _ _
  obtain ⟨Gp, adjp, hGp, hpfp⟩ := exists_qcPushforward_fst hq v
    (isPerfectQC_fibreProduct_of_hasAffineDiagonal hY ho v) f
  obtain ⟨Ge, adje, hGe, hpfe⟩ := exists_qcPushforward_of_perfect_fibres hq e
    (isPerfectQC_fibreProduct_mapLeft hf hY ho v)
  exact isEquivalence_of_projectionFormulas (A := qcMonoidal hq X)
    (B := qcMonoidal hq (fibreProduct f v)) (C := qcMonoidal hq (fibreProduct f v))
    (E := qcMonoidal hq (fibreProduct (p ≫ f) v)) (hs p) (hs p)
    (hs (fibreProduct.fst (p ≫ f) v)) (hs e) hpm (hm p) (hm _) (hm e) hpc
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _)
    (by rw [Category.id_comp, ← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.mapLeft_fst]) (hp hW) (hp hW)
    (hp (isPerfectQC_fibreProduct_of_affine hY ho (p ≫ f) v hW)) (qc_stable_cocomplete hq _).1
    hW.compact.1 hW.compact.2 (preservesSmallColimits_qcPullback_of_commRing _)
    (preservesSmallColimits_qcPullback_of_commRing _) adjp hGp hpfp adje hGe hpfe
    (fun {_} adjg {_} adjq h x => isIso_exchangeMap_entryColours_of_isExchangeEquivalence
      (A := qcMonoidal hq X) (B := qcMonoidal hq (fibreProduct f v))
      (C := qcMonoidal hq (fibreProduct f v)) (E := qcMonoidal hq (fibreProduct (p ≫ f) v))
      (hs p) (hs p) (hs (fibreProduct.fst (p ≫ f) v)) (hs e) hpm.1 (hm p).1 hpc
      (Limits.pullback.lift_fst _ _ _)
      (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.mapLeft_fst]) adjp adje
      (isExchangeEquivalence_mapLeft hY ho v hq adjp adje) adjg adjq h x)
    (isZero_of_subsingleton_exterior hY ho (p ≫ f) v hq hW (colourMap _)) hΘ

end FurtherTheorems.PerfectTransforms

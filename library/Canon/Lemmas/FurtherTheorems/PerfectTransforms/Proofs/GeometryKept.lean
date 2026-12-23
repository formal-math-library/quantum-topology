import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryArrows

/-!
# Pullback keeps universal arrows to restriction of linearity

Let `f : X ⟶ Y` be a map of prestacks whose fibre products with affine schemes over `Y` are perfect
stacks, where `Y` has affine diagonal, and let `w : U' ⟶ U` be a map of affines over `X`.  Pullback
along `w` carries universal arrows from functors linear over sheaves on `Y` to functors linear over
sheaves on `X` for the target `U` to such arrows for the target `U'`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.keepsUniversalArrows_restriction`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X Y U U' : Prestack k}

/-- Pullback between affines over `X` has a linear right adjoint that preserves colimits. -/
theorem exists_isLinearAdjunction_pullback {o : U.points _⦋0⦌} (ho : IsStronglyInitial o)
    {o' : U'.points _⦋0⦌} (ho' : IsStronglyInitial o') {v : U ⟶ X} {v' : U' ⟶ X} {w : U' ⟶ U}
    (hw : w ≫ v = v')
    {φ : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback v) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj U')) (qcMonoidalPullback v')}
    (hφ : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback w) φ) :
    ∃ (hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcProj U))
        (qcMonoidalPullback v)))
      (hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcProj U'))
        (qcMonoidalPullback v')))
      (R : _) (a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
        (ObjectProperty.homMk R))
      (ha : IsLinearAdjunction (associativeMonoidal (qcProj X)) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
        (toAlgebra _ _) (toAlgebra _ _) a),
      SSet.PreservesSmallColimits.{u} ha.1.underlying ∧
        SSet.PreservesSmallColimits.{u} ha.2.1.underlying := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  obtain ⟨G, adj, hG, hpf⟩ := exists_qcPushforward_of_perfect_fibres hq w
    (isPerfectQC_fibreProduct_of_hasAffineDiagonal (isPerfectQC_of_isStronglyInitial ho).1 ho' w)
  obtain ⟨φ', hφ', hM, hN, R, a, ha, hR⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq X) (C := qcMonoidal hq U) (E := qcMonoidal hq U')
    (isSymmetricMonoidalFunctor_qcPullback hq w) (Limits.pullback.lift_fst _ _ _) (hm v) (hm w) adj
    hG hpf
  have hvw : qcMonoidalPullback v ≫ qcMonoidalPullback w = qcMonoidalPullback v' := by
    rw [← qcMonoidalPullback_comp, hw]
  generalize qcMonoidalPullback v' = x at *
  subst hvw
  obtain rfl : φ = φ' := hom_ext_module (hφ.1.trans ha.1.1.symm) (hφ.2.trans hφ'.symm)
  exact ⟨hM, hN, R, a, ha, hφ.preservesSmallColimits_underlying (hδ X) (hδ U) (hδ U') (hm v) (hm w)
    rfl ha.1 (preservesSmallColimits_qcMonoidalPullback_of_commRing w), hR⟩

variable {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hY : HasAffineDiagonal Y.proj) {o : U.points _⦋0⦌} (ho : IsStronglyInitial o)
  {o' : U'.points _⦋0⦌} (ho' : IsStronglyInitial o') {v : U ⟶ X} {v' : U' ⟶ X} {w : U' ⟶ U}
  (hw : w ≫ v = v')
  {s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
  (hs₁ : s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f)
  (hs₂ : s ≫ arrow _ _ = arrow _ _)
  {J : (linearQC (𝟙 X) v : SSet.{u + 1}) ⟶ linearQC f (v ≫ f)}
  (hJ : J ≫ Subcomplex.ι _ ≫ (ihom _).map (qcRestriction v f) =
    Subcomplex.ι _ ≫ (MonoidalClosed.pre s).app _)
  {J' : (linearQC (𝟙 X) v' : SSet.{u + 1}) ⟶ linearQC f (v' ≫ f)}
  (hJ' : J' ≫ Subcomplex.ι _ ≫ (ihom _).map (qcRestriction v' f) =
    Subcomplex.ι _ ≫ (MonoidalClosed.pre s).app _)

include hf hY ho ho' hw hs₁ hs₂ hJ hJ' in
/-- **Pullback keeps universal arrows** to restriction of linearity. -/
theorem keepsUniversalArrows_restriction
    {φ : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback (v ≫ f)) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj U')) (qcMonoidalPullback (v' ≫ f))}
    (hφ : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback w) φ)
    {ψ : leftModuleOfFunctor (associativeMonoidal (qcProj U)) (qcMonoidalPullback v) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj U')) (qcMonoidalPullback v')}
    (hψ : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback w) ψ)
    {P : (linearQC f (v ≫ f) : SSet.{u + 1}) ⟶ linearQC f (v' ≫ f)}
    (hP : P ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map φ)
    {Q : (linearQC (𝟙 X) v : SSet.{u + 1}) ⟶ linearQC (𝟙 X) v'}
    (hQ : Q ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map ψ)
    (F : (linearQC f (v ≫ f) : SSet.{u + 1}) _⦋0⦌) : KeepsUniversalArrows J J' P Q F := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  obtain ⟨hM, hN, R, a, ha, hac, haR⟩ := exists_isLinearAdjunction_pullback ho ho' hw hψ
  have hvw : qcMonoidalPullback (v ≫ f) ≫ qcMonoidalPullback w = qcMonoidalPullback (v' ≫ f) := by
    rw [← qcMonoidalPullback_comp, ← hw, Category.assoc]
  obtain ⟨φ', hφ', hφl⟩ := IsInducedModuleMap.exists_of_monoidalFunctor
    (hδ Y).isCoCartesianFibration (hδ U).isCoCartesianFibration (hδ U').isCoCartesianFibration
    (hm (v ≫ f)) (hm w) hvw
  obtain rfl : φ' = φ := hom_ext_module (hφ'.1.trans hφ.1.symm) (hφ'.2.trans hφ.2.symm)
  have hφc := hφ'.preservesSmallColimits_underlying (hδ Y) (hδ U) (hδ U') (hm (v ≫ f)) (hm w) hvw
    hφl (preservesSmallColimits_qcMonoidalPullback_of_commRing w)
  obtain rfl : P = cocontinuousPostcomposition.{u} hφl hφc := (cancel_mono (Subcomplex.ι _)).1 hP
  obtain rfl : Q = cocontinuousPostcomposition.{u} ha.1 hac := (cancel_mono (Subcomplex.ι _)).1 hQ
  exact keepsUniversalArrows_postcomposition (hδ Y) (hδ X) (hδ U) (hδ U') (hm f) (hm v)
    (hm (v ≫ f)) (hm v') (hm (v' ≫ f)) (qcMonoidalPullback_comp v f).symm
    (qcMonoidalPullback_comp v' f).symm (qcRestriction_toAlgebra f v) (qcRestriction_arrow f v)
    (qcRestriction_toAlgebra f v') (qcRestriction_arrow f v') ha hac haR hφl
    (comp_qcRestriction f hφ hψ) hφc hJ hJ'
    (exists_isUniversalArrow_restriction hf hY ho' v' hs₁ hs₂ hJ' _)

end FurtherTheorems.PerfectTransforms

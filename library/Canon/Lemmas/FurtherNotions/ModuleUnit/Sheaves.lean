import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.InfinityCat.CompactlyGeneratedDualisable
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitEquivalence
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitTensor
import Canon.Lemmas.FurtherNotions.PerfectStacks.AffinePerfect
import Canon.Lemmas.FurtherNotions.SelfModule.Sheaves

/-!
# The complexes are the unit of the tensor product of sheaves over complexes

The sheaves on the point are the complexes.  If the sheaves on a prestack are presentable, for
example on a perfect stack, then the action of the complexes exhibits them as the tensor product
over complexes of the complexes and themselves.

## Main results

* `DerivedGeometry.Prestack.IsTensorProductOverVect.isUniversalBilinear`
* `FurtherNotions.isPerfectStack_point`
* `FurtherNotions.exists_isTensorProductOverVect_point`
* `FurtherNotions.exists_isTensorProductOverVect_of_isPerfectStack`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

/-- A functor of pairs is bilinear if the linear functors out of its target restrict along it to
bilinear functors: the identity is one of them. -/
theorem isBilinearFunctor_of_restriction {V N M T : SSet.{u}} {q : V ⟶ NFin.{u}}
    {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}
    {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} {P : modulePairs sN rN sM rM ⟶ T}
    (hT : IsCommutativeModule q sT rT)
    {R : (cocontinuousModuleFunctors.{w} sT rT sT rT : SSet.{u}) ⟶
      modulePairs.bilinearFunctors.{w} sN rN sM rM sT rT}
    (hR : R ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sT rT).ι =
      (cocontinuousModuleFunctors.{w} sT rT sT rT).ι ≫ (MonoidalClosed.pre P).app T) :
    modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT P := by
  obtain ⟨g, hg, -⟩ := existsUnique_point_sectionsWith (π := lift sT rT) (m := lift sT rT)
    (P := IsCocontinuousModuleFunctor.{w} sT rT sT rT) (𝟙 T) ⟨Category.id_comp _,
      isCocontinuousModuleFunctor_of_iso hT.isCoCartesianFibration hT.isCoCartesianFibration
        (Iso.refl T) (Category.id_comp _) (Category.id_comp _)⟩
  obtain ⟨F, ⟨-, hF⟩, hFg⟩ := exists_section_of_point (π := lift sT rT)
    (m := lift (bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel NMarked.keepBoth)
      (bilinearDomain.toAlgebra sN rN sM rM ≫ 𝟙 V))
    (P := modulePairs.IsBilinearFunctor.{w} sN rN sM rM sT rT) (g ≫ R)
  have h : fst _ Δ[0] ≫ F = fst _ Δ[0] ≫ P := by
    refine hFg.symm.trans ((congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) hR).trans (Category.assoc _ _ _).symm))).trans ?_)
    rw [MonoidalClosed.uncurry_pre_app]
    refine (congrArg (P ▷ _ ≫ ·) hg).trans ?_
    rw [Category.comp_id, whiskerRight_fst]
  have h' := congrArg (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  simp only [lift_fst_assoc, Category.id_comp] at h'
  exact h' ▸ hF

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The sheaves on a prestack form a quasicategory. -/
theorem quasicategory_qcoh (Y : Prestack k) : Quasicategory (QCoh Y : SSet.{u + 1}) :=
  have := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    Y).isCoCartesianFibration.1
  quasicategory_fibre (qcohProj Y) (NFin.pt 1)

variable (k) in
/-- **The point is a perfect stack.** -/
theorem isPerfectStack_point : IsPerfectStack (point k) :=
  isPerfectStack_of_isStronglyInitial
    ((SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k).isStronglyInitial_app
      (isStronglyInitial_groundSemifree k))

variable (k) in
/-- Pullback along the map of the point to itself is the identity. -/
theorem pullback_toPoint_point : pullback (toPoint (point k)) = 𝟙 _ := by
  rw [show toPoint (point k) = 𝟙 _ from by ext1; ext1; rfl]
  exact pullback_id _

/-- A tensor product over complexes is a universal bilinear functor. -/
theorem _root_.DerivedGeometry.Prestack.IsTensorProductOverVect.isUniversalBilinear
    {X Y Z : Prestack k} {P : sheafPairs X Y ⟶ sheafModule Z} (h : IsTensorProductOverVect P) :
    IsUniversalBilinear.{u} (qcohProj (point k)) (sheafBase X) (sheafScalars X) (sheafBase Y)
      (sheafScalars Y) (sheafBase Z) (sheafScalars Z) P := by
  obtain ⟨⟨-, hX, hY, hZ, -⟩, h⟩ := h
  obtain ⟨R, hR, -⟩ := h _ _ _ hZ
  exact ⟨hX, hY, hZ, isBilinearFunctor_of_restriction hZ.1 hR, h⟩

/-- **Presentable sheaves are the tensor product over complexes of complexes and themselves.** -/
theorem exists_isTensorProductOverVect_point {Y : Prestack k}
    [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1})) :
    ∃ P : sheafPairs (point k) Y ⟶ sheafModule Y, IsTensorProductOverVect P := by
  have := quasicategory_qcoh (point k)
  have hk := (isPerfectStack_point k).2.1.isPresentable
  have hM := isPresentableCommutativeModule_sheafModule hY
  have hV := (isPresentableCommutativeModule_selfModule_iff (sheafTensor (point k))).2
    (isPresentablySymmetricMonoidal_sheaves hk)
  have hN := isPresentableCommutativeModule_sheafModule hk
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hM.1
  have e := pullback_toPoint_point k
  have : IsIso (Limits.pullback.fst (selfModule.toAlgebra (qcohProj (point k)))
      (pullback (toPoint (point k)))) := by
    rw [e]
    infer_instance
  have hr := Limits.pullback.condition.trans ((congrArg (Limits.pullback.snd
    (selfModule.toAlgebra (qcohProj (point k))) (pullback (toPoint (point k))) ≫ ·) e).trans
      (Category.comp_id _))
  exact ⟨_, isModuleTensorProduct_mapFst (ha.isModuleTensorProduct hV hM) hN
    (asIso (Limits.pullback.fst _ _)) rfl hr, (isUniversalBilinear_mapFst
      (ha.isUniversalBilinear hV hM) hN (asIso (Limits.pullback.fst _ _)) rfl hr).2.2.2.2⟩

/-- The sheaves on a perfect stack are the tensor product over complexes of the complexes and
themselves. -/
theorem exists_isTensorProductOverVect_of_isPerfectStack {Y : Prestack k} (hY : IsPerfectStack Y) :
    ∃ P : sheafPairs (point k) Y ⟶ sheafModule Y, IsTensorProductOverVect P :=
  have := quasicategory_qcoh Y
  exists_isTensorProductOverVect_point hY.2.1.isPresentable

end FurtherNotions

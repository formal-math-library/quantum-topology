import Canon.Lemmas.DerivedGeometry.Proofs.LineBundleTensor
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentModule
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentSheaf
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Values of idempotent sheaves at discrete points

At a dg point with discrete algebra where an idempotent sheaf has homology in degree zero alone,
an invertible module there, its value is that of the structure sheaf.

## Main results

* `LanglandsTheory.nonempty_value_iso_of_idempotent_pair`,
  `LanglandsTheory.nonempty_value_iso_of_idempotent`.
* `LanglandsTheory.sheafClass_eq_one_of_idempotent_lines`: an idempotent sheaf that is a line at the
  points of a family to which restriction is an equivalence is the structure sheaf.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **The value of an idempotent sheaf at a point is that of the structure sheaf** as soon as the
module there is the algebra, given that it is its own square. -/
theorem nonempty_value_iso_of_idempotent_pair {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x * sheafClass x = sheafClass x) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hunit : (moduleColour (sheafPair x y).alg (sheafPair x y).module ⊗
          moduleColour (sheafPair x y).alg (sheafPair x y).module ≅
        moduleColour (sheafPair x y).alg (sheafPair x y).module) →
      Nonempty (moduleColour (sheafPair x y).alg (sheafPair x y).module ≅
        𝟙_ (HomotopyMod (sheafPair x y).alg))) :
    Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ (structureSheaf Y))) := by
  have := quasicategory_dgAlgebra k
  have hY := isSymmetricMonoidal_qcoh Y
  suffices key : ∀ (w : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod w)
      (hF : IsSymMonFunctor (qcohProj Y) (modProj w) F),
      (∀ S : SemifreePair k, S.tuple = tupleOf ((F ≫ (Mod w).ι).app _ x.1) →
        (moduleColour S.alg S.module ⊗ moduleColour S.alg S.module ≅
            moduleColour S.alg S.module) →
          Nonempty (moduleColour S.alg S.module ≅ 𝟙_ (HomotopyMod S.alg))) →
      Nonempty (hoObj ((InfinityCat.underlyingMap F hF.1).app _ x) ≅
        hoObj ((InfinityCat.underlyingMap F hF.1).app _ (structureSheaf Y))) by
    refine key _ (evaluation Y y)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y y) fun S hS => ?_
    obtain rfl : S = sheafPair x y :=
      SemifreePair.tuple_injective (hS.trans (tuple_sheafPair x y).symm)
    exact hunit
  intro w F hF hS
  obtain ⟨R, rfl⟩ : ∃ R, w = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let C := qcohTensorCategory Y hY
  let D := modTensorCategory R
  let E := colourMap (C := C) (D := D) hF
  let LD := underlyingToColours D
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  let z := (InfinityCat.underlyingMap F hF.1).app _ x
  have hz : moduleObject R (moduleOf R z) = z := by
    rw [← toModuleCategory_vertexOf]
    exact (congrArg ((moduleNerveIso R).hom.app _)
      (eq_vertexOf_semifreeModules R _).symm).trans (Iso.inv_hom_id_app_apply _ _ _)
  let eX : E.obj (homotopyClass hY x) ≅ moduleColour R (moduleOf R z) :=
    ((underlyingColoursIso (C := C) (D := D) hF).app (Truncated.HomotopyCategory.mk x)).symm ≪≫
      eqToIso ((congrArg (fun z => LD.obj (Truncated.HomotopyCategory.mk z)) hz.symm).trans
        (colour_moduleObject _))
  obtain ⟨j⟩ := (CategoryTheory.toSkeleton_eq_toSkeleton_iff).1
    ((Skeleton.toSkeleton_tensorObj _ _).trans h :
      toSkeleton (homotopyClass hY x ⊗ homotopyClass hY x) = toSkeleton (homotopyClass hY x))
  obtain ⟨i⟩ := hS ⟨R, moduleOf R z⟩ (tupleOf_moduleCategoryIncl R z).symm
    ((tensorIso eX.symm eX.symm) ≪≫ Functor.Monoidal.μIso E _ _ ≪≫ E.mapIso j ≪≫ eX)
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((isUnitVertex_structureSheaf Y).isUnitObject C.isSymmetricMonoidal)
  exact ⟨LD.preimageIso ((underlyingColoursIso (C := C) (D := D) hF).app
      (Truncated.HomotopyCategory.mk x) ≪≫ eX ≪≫ i ≪≫ Functor.Monoidal.εIso E ≪≫
        E.mapIso i₀.symm ≪≫ ((underlyingColoursIso (C := C) (D := D) hF).app
          (Truncated.HomotopyCategory.mk (structureSheaf Y))).symm)⟩

/-- **The value of an idempotent sheaf at a discrete point where it is a line is that of the
structure sheaf.** -/
theorem nonempty_value_iso_of_idempotent {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x * sheafClass x = sheafClass x) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hR : ∀ m, 0 < m →
      (SemifreeModule.unit (sheafPair x y).alg.1.obj).toDGModule.HomologyVanishes m)
    (hM : ∀ m, m ≠ 0 → (sheafPair x y).module.toDGModule.HomologyVanishes m)
    (hinv : Module.Invertible (CommDGAlgCat.zeroHomology (sheafPair x y).alg.1)
      ((sheafPair x y).module.toDGModule.homology 0)) :
    Nonempty (hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (evaluation Y y)
        (evaluation_proj Y y)).app _ (structureSheaf Y))) :=
  nonempty_value_iso_of_idempotent_pair h y
    (nonempty_iso_unit_of_idempotent hR (fun m hm => hM m hm.ne) fun m hm => hM m hm.ne')

/-- **An idempotent sheaf that is a line at the points of a family**, all over discrete algebras,
to which restriction is an equivalence, is the structure sheaf. -/
theorem sheafClass_eq_one_of_idempotent_lines {P : SSet.{u + 1}} [Quasicategory P]
    {j : P ⟶ (dgPoints Y : SSet.{u + 1})}
    (hj : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (MonoidalCategoryStruct.whiskerRight (dgPoints.algebra Y) NFin.{u + 1}) j))
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : sheafClass x * sheafClass x = sheafClass x)
    (hR : ∀ p, ∀ m, 0 < m →
      (SemifreeModule.unit (sheafPair x (j.app _ p)).alg.1.obj).toDGModule.HomologyVanishes m)
    (hM : ∀ p, ∀ m, m ≠ 0 →
      (sheafPair x (j.app _ p)).module.toDGModule.HomologyVanishes m)
    (hinv : ∀ p, Module.Invertible (CommDGAlgCat.zeroHomology (sheafPair x (j.app _ p)).alg.1)
      ((sheafPair x (j.app _ p)).module.toDGModule.homology 0)) :
    sheafClass x = 1 :=
  sheafClass_eq_one_of_idempotent hj
    (fun p => nonempty_value_iso_of_idempotent h _ (hR p) (hM p) (hinv p)) h

end LanglandsTheory

end

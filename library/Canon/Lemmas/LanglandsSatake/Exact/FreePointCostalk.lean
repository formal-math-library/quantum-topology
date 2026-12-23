import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SingleHomology
import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeClosedInputs.Vanishing
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrameModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalkInduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferTorStalk
import Canon.Lemmas.LanglandsSatake.Exact.Amplitude
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.StalkExact

/-!
# Inverse images at a rational point of modules with free stalks

At a rational point `p` the derived inverse image of a D-module with free stalk of finite rank is
the fibre, in degree zero, and it is zero only if the stalk is; the extraordinary inverse image
differs from it by the shift by the dimension.

## Main results

* `LanglandsSatake.isZero_homology_derivedInverseImage_point_of_free`
* `LanglandsSatake.not_isZero_homology_zero_derivedInverseImage_point_of_free`
* `LanglandsSatake.shriekPullbackShiftIso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- At a rational point where the stalk is free over the local ring the derived inverse image has
cohomology in degree zero only. -/
theorem isZero_homology_derivedInverseImage_point_of_free
    (hfree : ∀ z, letI := (Module.compHom (StalkModule X M (p.left z)) (stalkCoeff X (p.left z)) :
        Module (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))
      Module.Free (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedInverseImage p).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  refine SheafOfModules.isZero_of_stalkAb _ fun z => ?_
  obtain ⟨V, hzV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (p.left z)
  let := Module.compHom ((Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.presheaf.stalk z)
    (p.left.stalkMap z).hom
  refine RelativeBimodule.isZero_stalk_homology_derivedTensor_single (constantsHom X)
    (transferBimodule p) M z ?_ hi
  refine (transferBimodule p).isTorAcyclicAt_of_isInducedRight
    (isInducedRight_transferStalk p hV c hzV) _ ?_
  let := Module.compHom (StalkModule X M (p.left z)) (stalkCoeff X (p.left z))
  have := hfree z
  exact (Module.Flat.of_free :
    Module.Flat (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))

/-- At a rational point where the stalk is free of finite rank and not zero the inverse image is
not zero. -/
theorem not_isZero_homology_zero_derivedInverseImage_point_of_free
    (z : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left) [Nontrivial (StalkModule X M (p.left z))]
    (hfree : letI := (Module.compHom (StalkModule X M (p.left z)) (stalkCoeff X (p.left z)) :
        Module (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))
      Module.Free (X.left.presheaf.stalk (p.left z)) (StalkModule X M (p.left z)))
    : ¬ IsZero ((DerivedCategory.homologyFunctor _ 0).obj
      ((derivedInverseImage p).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := fun h => by
  obtain ⟨V, hzV, hV, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (p.left z)
  let Z := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  obtain ⟨e⟩ := (transferBimodule p).nonempty_extendScalars_iso_stalkTensor (p.left.stalkMap z)
    (letI := Module.compHom (Z.left.presheaf.stalk z) (p.left.stalkMap z).hom;
      isInducedRight_transferStalk p hV c hzV)
  let N := (DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj (p.left z)).obj
    ((SheafOfModules.forget _).obj M)
  let E := (ModuleCat.extendScalars.{u} (p.left.stalkMap z).hom).obj
    ((ModuleCat.restrictScalars (stalkCoeff X (p.left z))).obj N)
  have h0 : IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Z) z).obj
      ((transferBimodule p).sheafTensorOnSheaves.obj M)) :=
    Functor.map_isZero _ (h.of_iso
      (((transferBimodule p).derivedTensorSingleHomologyIso (constantsHom X)).app M).symm)
  have h1 : IsZero ((forget₂ (ModuleCat.{u} (Z.left.presheaf.stalk z)) AddCommGrpCat.{u}).obj E) :=
    (h0.of_iso (((transferBimodule p).sheafTensorStalkIso z).app
      ((SheafOfModules.forget _).obj M)).symm).of_iso (e.app N)
  have hsub : Subsingleton E := AddCommGrpCat.subsingleton_of_isZero h1
  let := Module.compHom (StalkModule X M (p.left z)) (stalkCoeff X (p.left z))
  let := (p.left.stalkMap z).hom.toAlgebra
  have : Nontrivial (X.left.presheaf.stalk (p.left z)) := inferInstance
  obtain ⟨b⟩ : Nonempty (Module.Basis (Module.Free.ChooseBasisIndex (X.left.presheaf.stalk (p.left z))
      (StalkModule X M (p.left z))) (X.left.presheaf.stalk (p.left z))
      (StalkModule X M (p.left z))) := ⟨Module.Free.chooseBasis _ _⟩
  have hne : Nontrivial (TensorProduct (X.left.presheaf.stalk (p.left z)) (Z.left.presheaf.stalk z)
      (StalkModule X M (p.left z))) := by
    obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex (X.left.presheaf.stalk (p.left z))
      (StalkModule X M (p.left z))) := b.index_nonempty
    exact ⟨⟨b.baseChange (Z.left.presheaf.stalk z) i, 0,
      (b.baseChange (Z.left.presheaf.stalk z)).ne_zero i⟩⟩
  exact @not_subsingleton _ hne hsub

end LanglandsSatake

namespace LanglandsSatake

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] [QuasiCompact X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Where both dimensions are constant the extraordinary inverse image is the derived inverse
image shifted by their difference. -/
def shriekPullbackShiftIso (f : X ⟶ Y) {a b : ℕ} (h : ⊤ ≤ dimensionPairLocus f (a, b)) :
    shriekPullback f ≅ derivedInverseImage f ⋙
      shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
        ((a : ℤ) - b) :=
  haveI : CompactSpace X.left := compactSpace_of_quasiCompact X
  letI := fun i => HasDerivedCategory.standard (SheafOfModules.{u}
    (restrictSheafRing (dimensionPairLocus f i) (differentialOperatorSheaf X)))
  Functor.isoWhiskerLeft (derivedInverseImage f)
    (componentShiftCongr (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f)
        (fun q hq => by
          by_contra hne
          have hne' : q ≠ (a, b) := fun e => hne (by rw [e])
          exact hq (eq_bot_iff.2 ((le_inf le_rfl (le_top.trans h)).trans
            (pairwise_disjoint_dimensionPairLocus f hne').le))) ≪≫
      componentShiftConstIso (pairwise_disjoint_dimensionPairLocus f) (iSup_dimensionPairLocus f) _)

end LanglandsSatake

end

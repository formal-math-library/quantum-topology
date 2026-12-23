import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.FurtherNotions.KFlatTuples.FlatTerms

/-!
# Closure properties of K-flat complexes of quasi-coherent sheaves

K-flat complexes of quasi-coherent sheaves are closed under shifts and cones of morphisms, and
complexes of flat quasi-coherent sheaves that vanish in large degrees are K-flat.  One
quasi-coherent sheaf, in any degree, is K-flat exactly if it is flat.  For tensor products see
`AlgebraicGeometry.Scheme.isKFlatQuasicoherent_tensorComplex`.

## Main results

* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_shift`
* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_mappingCone`
* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_of_flat`
* `FurtherNotions.KFlatTuples.isKFlatQuasicoherent_single_iff`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory HomologicalComplex

noncomputable section

namespace FurtherNotions.KFlatTuples

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}

/-- Shifts of K-flat complexes of quasi-coherent sheaves are K-flat. -/
theorem isKFlatQuasicoherent_shift (hK : isKFlatQuasicoherent X K) (a : ℤ) :
    isKFlatQuasicoherent X (K⟦a⟧) :=
  ⟨fun n => hK.1 (n + a), fun U hU => ((hK.2 U hU).shift a).of_iso
    (((Modules.toPresheafOfModules X ⋙
      PresheafOfModules.evaluation _ (op U)).mapCochainComplexShiftIso a).app K).symm⟩

/-- The cone of a morphism of K-flat complexes of quasi-coherent sheaves is K-flat. -/
theorem isKFlatQuasicoherent_mappingCone (hK : isKFlatQuasicoherent X K)
    (hL : isKFlatQuasicoherent X L) (φ : K ⟶ L) :
    isKFlatQuasicoherent X (CochainComplex.mappingCone φ) := by
  refine ⟨fun n => ?_, fun U hU => ?_⟩
  · exact (Modules.qcProp X).prop_of_iso
      (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
      ((Modules.qcProp X).prop_of_iso (biprod.isoProd _ _).symm
        (ObjectProperty.prop_prod (Modules.qcProp X) _ _ (hK.1 (n + 1)) (hL.1 n)))
  · exact ((hK.2 U hU).mappingCone (hL.2 U hU) _).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ
        (Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U))).symm

/-- A complex of quasi-coherent sheaves that vanishes in large degrees and has flat sections over
every affine open is K-flat. -/
theorem isKFlatQuasicoherent_of_flat (b : ℤ) (hb : ∀ n, b < n → IsZero (K.X n))
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hflat : ∀ U : X.Opens, IsAffineOpen U → ∀ n, Module.Flat Γ(X, U) ((sectionsComplex K U).X n)) :
    isKFlatQuasicoherent X K :=
  ⟨hK, fun U hU => isKFlat_of_flat _ b
    (fun n hn => Functor.map_isZero (Modules.toPresheafOfModules X ⋙
      PresheafOfModules.evaluation _ (op U)) (hb n hn)) (hflat U hU)⟩

/-- A sheaf in one degree is a K-flat complex of quasi-coherent sheaves exactly if it is
quasi-coherent and its sections over every affine open are flat. -/
theorem isKFlatQuasicoherent_single_iff (F : X.Modules) (m : ℤ) :
    isKFlatQuasicoherent X ((single X.Modules (ComplexShape.up ℤ) m).obj F) ↔
      F.IsQuasicoherent ∧ ∀ U : X.Opens, IsAffineOpen U → Module.Flat Γ(X, U) Γ(F, U) := by
  refine and_congr ⟨fun h => ?_, fun h n => ?_⟩ (forall₂_congr fun U _ => ?_)
  · exact (Modules.qcProp X).prop_of_iso (singleObjXSelf (ComplexShape.up ℤ) m F) (h m)
  · by_cases hn : n = m
    · subst hn
      exact (Modules.qcProp X).prop_of_iso (singleObjXSelf (ComplexShape.up ℤ) n F).symm h
    · exact (Modules.qcProp X).prop_of_isZero (isZero_single_obj_X _ _ _ _ hn)
  · let G : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
      Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op U)
    have : G.Additive := ⟨rfl⟩
    let e := (singleMapHomologicalComplex G (ComplexShape.up ℤ) m).app F
    exact ⟨fun h => (isKFlat_single_iff (G.obj F) m).1 (h.of_iso e),
      fun h => ((isKFlat_single_iff (G.obj F) m).2 h).of_iso e.symm⟩

end FurtherNotions.KFlatTuples

end

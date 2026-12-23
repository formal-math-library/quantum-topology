/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedFamily
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction

/-!
# Determinants of restricted representations

## Main results

* `FDComod.traceForm_restrict`: the trace form of a restricted representation.
* `ClassicalLanglands.Bun.nonempty_pullbackAlong_normalisedDet`: the inverse image of a determinant
  line bundle along an extension of the structure group.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsTheory.BunPicard StatementNotions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (φ : H →ₐc[k] H') (V : FDComod.{u, u} k H)

/-- The trace form of a restricted representation. -/
theorem FDComod.traceForm_restrict (ξ η : PointDerivation k H') :
    (V.restrict φ.toCoalgHom).traceForm ξ η =
      V.traceForm (PointDerivation.map φ ξ) (PointDerivation.map φ η) := by
  have h (ξ : PointDerivation k H') : PointDerivation.differential (V.restrict φ.toCoalgHom) ξ =
      PointDerivation.differential V (PointDerivation.map φ ξ) :=
    LinearMap.ext fun v ↦ congrArg (TensorProduct.rid k V)
      (LinearMap.lTensor_comp_apply V (PointDerivation.toForm k H' ξ) φ.toCoalgHom.toLinearMap
        (V.coact v)).symm
  exact congrArg (LinearMap.trace k V) (congrArg₂ (· ∘ₗ ·) (h ξ) (h η))

namespace ClassicalLanglands.Bun

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

variable [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))} [Algebra.FiniteType k H]
  [IsSmoothProjectiveCurve C.hom] {L : C.left.Modules} [IsMonHom (algHomEquivSpec (φ : H →ₐ[k] H'))]

omit [IsAlgClosed k] in
/-- The class of the determinants of an induced family is that of the restricted representation. -/
theorem class_pullback_repClass (hL : L.IsVectorBundle) :
    Units.map (StackModule.IsoClass.pullback (π := Bun.toBase)
        (inducedBundle C (algHomEquivSpec (φ : H →ₐ[k] H')))) (repClass C hL V) =
      repClass C hL (V.restrict φ.toCoalgHom) := by
  let f : _ ⟶ _ := algHomEquivSpec (φ : H →ₐ[k] H')
  refine ((repFamily V hL).detClass_pullback (DetCohomology.detBaseChangeData C.hom)
    (inducedBundle C f)).symm.trans ?_
  let w (a : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))) :
      LanglandsSpectral.TorsorMapAlong φ a.torsor (inducedAlong f a.torsor) :=
    ⟨toInducedAlong _ _, toInducedAlong_proj _ _, act_toInducedAlong _ _⟩
  have he (v : V) : (AlgHom.id k H').toLinearMap.lTensor _ ((V.restrict φ.toCoalgHom).coact v) =
      (LinearEquiv.refl k V).toLinearMap.rTensor _
        ((φ : H →ₐ[k] H').toLinearMap.lTensor V (V.coact v)) := by
    rw [AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearEquiv.refl_toLinearMap,
      LinearMap.rTensor_id]
    rfl
  refine DetCohomology.StackFamily.detClass_eq_of_square _ _ _ (fun a ↦
    inducedTwistedIso (AlgHom.id k H') (φ : H →ₐ[k] H') (w a).hom
      ((w a).hom_proj.trans (Category.comp_id _).symm) (w a).changeFactor_comp
      (V' := V.restrict φ.toCoalgHom) (LinearEquiv.refl k V) he Function.injective_id L)
    fun {a b} g ↦ ?_
  exact inducedTwistedIso_natural (AlgHom.id k H') (φ : H →ₐ[k] H') (w a).hom _
    (w a).changeFactor_comp (w b).hom _ (w b).changeFactor_comp
    (V' := V.restrict φ.toCoalgHom) (LinearEquiv.refl k V) he Function.injective_id L g
    (inducedMapOver f g.map) (toInducedAlong_inducedMapOver g.map).symm

/-- The inverse image of a determinant line bundle along an extension of the structure group. -/
theorem nonempty_pullbackAlong_normalisedDet (hL : L.IsVectorBundle) :
    Nonempty ((normalisedDet V L).pullbackAlong
      (inducedBundle C (algHomEquivSpec (φ : H →ₐ[k] H'))) rfl ≅
        normalisedDet (V.restrict φ.toCoalgHom) L) := by
  have h := isLineBundle_normalisedDet V hL
  have h' := isLineBundle_normalisedDet (V.restrict φ.toCoalgHom) hL
  have hb : inducedBundle C (algHomEquivSpec (φ : H →ₐ[k] H')) ⋙ toBase = toBase := rfl
  refine (StackModule.IsLineBundle.class_eq_iff (h.pullbackAlong _ hb) h').1
    ((h.class_pullbackAlong _ hb).trans ?_)
  rw [class_normalisedDet V hL, map_mul, map_inv, class_normalisedDet _ hL]
  exact congrArg₂ (· * ·⁻¹) (class_pullback_repClass φ V hL)
    (StackModule.constClass_pullbackAlong _ _ hb)

end ClassicalLanglands.Bun

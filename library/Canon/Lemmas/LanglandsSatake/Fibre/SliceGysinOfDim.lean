/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionCut
import Canon.Lemmas.LanglandsSatake.Fibre.LinePointFibre
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionConstant
import Canon.Lemmas.LanglandsStatement.DeRhamDualityParts

/-!
# The Gysin map of a slice at a rational point of the line

On the product of a smooth variety with the line of `k[t]` the inverse image of a holonomic module
has no torsion for a coordinate `r` and constant direct image to the line, so following by the cut
at `r` is bijective on its classes and so is the Gysin map of the slice at the zero of `r`. In
particular it is at the functions of each dimension, which is what reading weights through a slice
asks.

## Main results

* `LanglandsSatake.bijective_gysinClass_sliceClass_line`
* `LanglandsSatake.bijective_gysinClass_sliceClass_structureModuleOfDim`
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement Polynomial

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian

/-- The Gysin maps at a point of the line, with the product spelt as an equal space. -/
theorem bijective_gysinClass_point_of_eq {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Z W : SmoothVariety k} {p : Z ⟶ W} {q : Z ⟶ affineLineVariety}
    (H : IsPullback (toSchemeHom q) (toSchemeHom p) (toSchemeHom (toPoint affineLineVariety))
      (toSchemeHom (toPoint W)))
    {T : Over (Spec (CommRingCat.of k))} (hT : Z.obj = T) [Smooth T.hom] {p' : T ⟶ W.obj}
    (hp : p.hom ≍ p') {s : Γ(Z.obj.left, ⊤)} {s' : Γ(T.left, ⊤)} (hs : s ≍ s')
    [(sliceImage p' s').Additive] [PreservesFiniteLimits (sliceImage p' s')]
    [PreservesFiniteColimits (sliceImage p' s')]
    {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hM : IsHolonomicDModule M)
    (hcut : ∀ m, Function.Bijective fun x : Ext.{u} (structureModule Z.obj)
      ((modulePullback p.hom).obj M) m => x.comp (cut s _) rfl) (m : ℕ) :
    Function.Bijective
      (gysinClass (sliceImage p' s') (sliceClass p' s') (N := M) (m := m) rfl) := by
  subst hT
  cases hp
  cases hs
  exact bijective_gysinClass_point H _ hM hcut m

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.Smooth k k[X]]
  (e : MvPolynomial (Fin 1) k ≃ₐ[k] k[X]) (φ : k[X] →ₐ[k] k) (h0 : φ (e (MvPolynomial.X 0)) = 0)
  (V : SmoothVariety k) [Smooth V.obj.hom] [Smooth (V.obj ⨯ baseOver k k[X]).hom]
  [PreservesFiniteLimits (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0))))]
  [PreservesFiniteColimits (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0))))]
  [(sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0)))).Additive]

section Cut

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

omit [Smooth (V.obj ⨯ baseOver k k[X]).hom]
  [PreservesFiniteLimits (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0))))]
  [PreservesFiniteColimits (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0))))]
  [(sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction V.obj (e (MvPolynomial.X 0)))).Additive] in
include I φ h0 in
/-- Following by the cut is bijective on the classes of inverse images to the product. -/
theorem bijective_comp_cut_pullback
    {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hM : IsHolonomicDModule M) (m : ℕ) :
    haveI := (prodVariety V (parameterVariety k k[X])).property.1
    Function.Bijective fun x : Ext.{u}
      (structureModule (prodVariety V (parameterVariety k k[X])).obj)
      ((modulePullback (prodVarietyFst V (parameterVariety k k[X])).hom).obj M) m =>
        x.comp (cut (X := (prodVariety V (parameterVariety k k[X])).obj)
          (parameterFunction V.obj (e (MvPolynomial.X 0))) _) rfl := by
  have : Smooth (prodVariety V (parameterVariety k k[X])).obj.hom :=
    (prodVariety V (parameterVariety k k[X])).property.1
  let i : V ⟶ prodVariety V (parameterVariety k k[X]) :=
    ObjectProperty.homMk (rationalSlice φ V.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  exact bijective_comp_cut_modulePullback_of_isPullback I e φ h0
    (Z := prodVariety V (parameterVariety k k[X]))
    (T := (prodVariety V (parameterVariety k k[X])).obj) rfl
    (p := prodVarietyFst V (parameterVariety k k[X])) HEq.rfl
    (isPullback_prodVariety V (parameterVariety k k[X]))
    (smoothOfRelativeDimension_of_algEquiv e) i
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    (s := parameterFunction V.obj (e (MvPolynomial.X 0))) HEq.rfl rfl
    (preimage_rationalSlice_basicOpen φ h0 V.obj)
    (exists_comp_rationalSlice_eq φ
      (fun φ' h' => algHom_eq_of_coordinate e (h'.trans h0.symm)) V) hM m

end Cut

include φ h0 in
/-- **The Gysin map of a slice at a rational point of the line is bijective** at every holonomic
module. -/
theorem bijective_gysinClass_sliceClass_line
    {M : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hM : IsHolonomicDModule M) (m : ℕ) :
    Function.Bijective (gysinClass
      (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
        (parameterFunction V.obj (e (MvPolynomial.X 0))))
      (sliceClass (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
        (parameterFunction V.obj (e (MvPolynomial.X 0)))) (N := M) (m := m) rfl) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) (P := holonomicPreservation)
  obtain ⟨q, H⟩ := exists_isPullback_polynomialLine V
  exact bijective_gysinClass_point_of_eq H (T := V.obj ⨯ baseOver k k[X]) rfl
    (p' := prod.fst) HEq.rfl (s := parameterFunction V.obj (e (MvPolynomial.X 0))) HEq.rfl hM
    (bijective_comp_cut_pullback e φ h0 V I hM) m

include φ h0 in
/-- **The Gysin map of a slice is bijective at the functions of each dimension.** -/
theorem bijective_gysinClass_sliceClass_structureModuleOfDim (n m : ℕ) :
    Function.Bijective (gysinClass
      (sliceImage (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
        (parameterFunction V.obj (e (MvPolynomial.X 0))))
      (sliceClass (prod.fst : V.obj ⨯ baseOver k k[X] ⟶ _)
        (parameterFunction V.obj (e (MvPolynomial.X 0))))
      (N := structureModuleOfDim V.obj n) (m := m) rfl) :=
  have : QuasiCompact V.obj.hom := V.property.2.2
  have : IsSeparated V.obj.hom := V.property.2.1
  bijective_gysinClass_sliceClass_line e φ h0 V (isHolonomicDModule_structureModuleOfDim n) m

end LanglandsSatake

end

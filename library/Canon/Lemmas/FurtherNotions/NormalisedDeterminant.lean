import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistClass
import Canon.Lemmas.FurtherNotions.DetCohomology.BunMultiplicative
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.TwistClass

/-!
# Twists of normalised determinant bundles

On a smooth projective curve the normalised determinant bundle
`ν_L(V) : P ↦ D(V_P ⊗ L) ⊗ D(V ⊗ L)⁻¹` is isomorphic to `P ↦ D(V_P ⊗ L)`. For a representation `V`
of determinant one it does not depend on the line bundle `L`. In characteristic zero, for a square
root `θ` of the canonical bundle, `V` and its dual have the same bundle `ν_θ(V)`, a square root of
the product of their bundles without a twist.

## Main statements

* `FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule`.
* `FurtherNotions.NormalisedDet.nonempty_twist_iso`.
* `FurtherNotions.NormalisedDet.nonempty_dual_iso`, `FurtherNotions.NormalisedDet.nonempty_tensor_dual_iso`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.DetCohomology AlgebraicGeometry.StackModule
  ClassicalLanglands

namespace FurtherNotions.NormalisedDet

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- The constant factor does not change the class of the normalised determinant bundle. -/
theorem class_eq_repClass {L : C.left.Modules} (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    (Bun.isLineBundle_normalisedDet V hL).class = Bun.repClass C hL V := by
  rw [Bun.class_normalisedDet, Bun.constClass_eq_one, inv_one, mul_one]

/-- Up to isomorphism the normalised determinant bundle is `P ↦ D(V_P ⊗ L)`. -/
theorem nonempty_iso_detCohomologyModule {L : C.left.Modules} (hL : L.IsVectorBundle)
    (V : FDComod.{u, u} k H) : Nonempty (Bun.normalisedDet V L ≅ Bun.detCohomologyModule V L) := by
  rw [Bun.detCohomologyModule_eq V hL]
  exact (IsLineBundle.class_eq_iff (Bun.isLineBundle_normalisedDet V hL)
    ((Bun.repFamily V hL).isLineBundle_detModule _)).1 (class_eq_repClass hL V)

variable {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) (V : FDComod.{u, u} k H)

include hθ in
/-- The normalised determinant bundle of a representation of determinant one does not change under a
twist by a line bundle. -/
theorem nonempty_twist_iso {n : ℕ} (b : Module.Basis (Fin n) k V)
    (hV : (Matrix.of (FDComod.coeff V b)).det = 1) :
    Nonempty (Bun.normalisedDet V θ ≅
      Bun.normalisedDet V (Scheme.Modules.structureModule C.left)) := by
  obtain ⟨t, ht⟩ := exists_isTwistScalar C.hom
  obtain ⟨τ, hτ⟩ := exists_isNaturalTwist_of_scalar ht
  have hO := isVectorBundle_structureModule C.left
  have h := Bun.repClass_twist_of_det_eq_one b hV hO hθ hτ
  rw [Bun.repClass_trivialRep, Bun.repClass_trivialRep, one_pow, mul_one, mul_one] at h
  exact (IsLineBundle.class_eq_iff _ _).1 ((class_eq_repClass hθ.isVectorBundle V).trans
    (h.trans (class_eq_repClass hO V).symm))

variable [CharZero k]

include hθ in
/-- For a square root `θ` of the canonical bundle a representation and its dual have the same
normalised determinant bundle. -/
theorem nonempty_dual_iso
    (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) :
    Nonempty (Bun.normalisedDet (FDComod.dual V) θ ≅ Bun.normalisedDet V θ) := by
  obtain ⟨a⟩ := nonempty_iso_detCohomologyModule hθ.isVectorBundle (FDComod.dual V)
  obtain ⟨b⟩ := nonempty_detCohomologyModule_dual_iso hθ hω V
  obtain ⟨c⟩ := nonempty_iso_detCohomologyModule hθ.isVectorBundle V
  exact ⟨a ≪≫ b ≪≫ c.symm⟩

include hθ in
/-- The product of the normalised determinant bundles of a representation and its dual does not
change under a twist by a line bundle. -/
theorem nonempty_tensor_dual_iso :
    Nonempty ((Bun.normalisedDet V (Scheme.Modules.structureModule C.left)).tensor
        (Bun.normalisedDet (FDComod.dual V) (Scheme.Modules.structureModule C.left)) ≅
      (Bun.normalisedDet V θ).tensor (Bun.normalisedDet (FDComod.dual V) θ)) := by
  obtain ⟨t, ht⟩ := exists_isTwistScalar C.hom
  obtain ⟨τ, hτ⟩ := exists_isNaturalTwist_of_scalar ht
  have hO := isVectorBundle_structureModule C.left
  have h := Bun.repClass_twist rfl hO hθ hτ V
  rw [Bun.repClass_trivialRep, Bun.repClass_trivialRep, one_pow, mul_one, mul_one] at h
  obtain ⟨e⟩ := (IsLineBundle.class_eq_iff _ _).1 ((class_eq_repClass hO _).trans
    (h.symm.trans (class_eq_repClass hθ.isVectorBundle _).symm))
  have hS := FDComod.shortExact_prod V (FDComod.dual V)
  obtain ⟨a⟩ := nonempty_normalisedDet_iso_tensor (C := C) hO _ hS
  obtain ⟨b⟩ := nonempty_normalisedDet_iso_tensor (C := C) hθ.isVectorBundle _ hS
  exact ⟨a.symm ≪≫ e ≪≫ b⟩

end FurtherNotions.NormalisedDet

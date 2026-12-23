/-
Twists of determinants of cohomology by line bundles from the curve.
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.TwistClass

/-!
# Twists by line bundles from the curve

A line bundle on the stack of bundles that is inverse to the normalised determinant of cohomology
of a representation of determinant one is inverse to the determinants of cohomology of all its
twists by line bundles from the curve.

## Main results

* `BundleQuotient.nonempty_iso_detCohomologyModule`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Bun DetCohomology
open Scheme.Modules (structureModule)

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The twist by a line bundle from the curve does not matter**, if `V` has determinant one. -/
theorem nonempty_iso_detCohomologyModule [CharZero k] {N : X.left.Modules}
    (hN : Scheme.Modules.IsLocallyFreeOfRank 1 N) (V : FDComod.{u, u} k H) {n : ℕ}
    (b : Module.Basis (Fin n) k V) (hV : (Matrix.of (FDComod.coeff V b)).det = 1)
    {G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hG : G.IsLineBundle)
    (h : Nonempty (G.tensor (Bun.normalisedDet V (Scheme.Modules.structureModule X.left)) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))) :
    Nonempty (G.tensor (Bun.detCohomologyModule V N) ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, IsNaturalTwist X.hom τ :=
    exists_isNaturalTwist_of_scalar (exists_isTwistScalar X.hom).choose_spec
  have hO : (structureModule X.left).IsVectorBundle := isVectorBundle_structureModule _
  have hP := repClass_twist_of_det_eq_one b hV hO hN hτ
  rw [repClass_trivialRep, repClass_trivialRep, one_pow, mul_one, mul_one] at hP
  rw [detCohomologyModule_eq V hN.isVectorBundle]
  have hD := (repFamily V hN.isVectorBundle).isLineBundle_detModule (detBaseChangeData X.hom)
  have hN' := isLineBundle_normalisedDet V hO
  have hone := StackModule.isLineBundle_const (Bun.toBase (C := X)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (StackModule.isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of k)))
  refine (StackModule.IsLineBundle.class_eq_iff (hG.tensor hD) hone).1 ?_
  rw [StackModule.IsLineBundle.class_eq_mul hone hG hN' h.some.symm,
    StackModule.IsLineBundle.class_eq_mul (hG.tensor hD) hG hD (Iso.refl _),
    class_normalisedDet V hO, constClass_eq_one, inv_one, mul_one, ← hP]
  rfl

end BundleQuotient

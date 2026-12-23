import Canon.Lemmas.LanglandsSatake.Fibre.AffineSpaceConstant
import Canon.Lemmas.LanglandsSatake.Fibre.FamilySetting

/-!
# The line of parameters

The spectrum of a polynomial algebra in one variable is the affine space with one coordinate, so it
is smooth of dimension one and inverse image from the point to it is fully faithful on holonomic
complexes. In particular this holds for the line of parameters `Spec k[X]`.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_of_algEquiv`
* `LanglandsSatake.nonempty_fullyFaithful_holPull_toPoint_parameterVariety`
* `LanglandsSatake.smoothOfRelativeDimension_line`
* `LanglandsSatake.nonempty_fullyFaithful_holPull_toPoint_line`
-/

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
open scoped Polynomial

noncomputable section

namespace LanglandsSatake

section AlgEquiv

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  (e : MvPolynomial (Fin 1) k ≃ₐ[k] R)

include e in
/-- The spectrum of a polynomial algebra in one variable is smooth of dimension one. -/
theorem smoothOfRelativeDimension_of_algEquiv :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 k (MvPolynomial (Fin 1) k) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).1
      (projectiveLine.isStandardSmooth_algebraMap k)
  have := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1) e
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 this)

variable [Algebra.Smooth k R]

/-- The spectrum of a polynomial algebra in one variable is the affine space with one
coordinate. -/
def parameterVarietyIso : parameterVariety k R ≅ affineSpaceVariety k 1 :=
  (smoothSeparated k).isoMk (Over.isoMk (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op)
    ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
      e.commutes c)))))

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (DerivedGeometry.differentialOperatorSheaf X))]

include e in
/-- Inverse image from the point to the spectrum of a polynomial algebra in one variable is fully
faithful on holonomic complexes. -/
theorem nonempty_fullyFaithful_holPull_toPoint_parameterVariety (P : HolonomicPreservation.{w} k) :
    Nonempty (P.holPull (toPoint (parameterVariety k R))).FullyFaithful := by
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  rw [hom_ext_point (toPoint (parameterVariety k R))
    ((parameterVarietyIso e).hom ≫ toPoint (affineSpaceVariety k 1))]
  exact nonempty_fullyFaithful_pull_comp I.operations _ _
    (nonempty_fullyFaithful_pull_of_iso I.operations (parameterVarietyIso e))
    (nonempty_fullyFaithful_holPull_toPoint_affineSpace P 1)

end AlgEquiv

variable (k : Type u) [Field k]

/-- The line is smooth of dimension one. -/
theorem smoothOfRelativeDimension_line :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) :=
  smoothOfRelativeDimension_of_algEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))

variable [Algebra.Smooth k k[X]]

/-- The line of parameters is the affine space with one coordinate. -/
theorem nonempty_lineVariety_iso :
    Nonempty (parameterVariety k k[X] ≅ affineSpaceVariety k 1) :=
  ⟨parameterVarietyIso (MvPolynomial.uniqueAlgEquiv k (Fin 1))⟩

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (DerivedGeometry.differentialOperatorSheaf X))]

/-- **Inverse image from the point to the line of parameters is fully faithful** on holonomic
complexes. -/
theorem nonempty_fullyFaithful_holPull_toPoint_line (P : HolonomicPreservation.{w} k) :
    Nonempty (P.holPull (toPoint (parameterVariety k k[X]))).FullyFaithful :=
  nonempty_fullyFaithful_holPull_toPoint_parameterVariety
    (MvPolynomial.uniqueAlgEquiv k (Fin 1)) P

end LanglandsSatake

end

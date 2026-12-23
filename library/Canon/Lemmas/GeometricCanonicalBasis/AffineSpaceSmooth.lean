import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Affine space is smooth
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A polynomial ring is standard smooth, of relative dimension the number of variables. -/
theorem isStandardSmoothOfRelativeDimension_mvPolynomial (R ι : Type*) [CommRing R] [Finite ι] :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) := by
  let P : Algebra.PreSubmersivePresentation R (MvPolynomial ι R) ι PEmpty.{1} :=
    { toGenerators := .mvPolynomial R ι
      relation := PEmpty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
      map := PEmpty.elim
      map_inj := fun x => x.elim }
  let Q : Algebra.SubmersivePresentation R (MvPolynomial ι R) ι PEmpty.{1} :=
    { __ := P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
          map_one]
        exact isUnit_one }
  exact Q.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-- Affine space over an affine scheme is smooth, of relative dimension the number of
coordinates. -/
theorem smoothOfRelativeDimension_affineSpace (R : CommRingCat.{u}) (n : Type u) [Finite n] :
    SmoothOfRelativeDimension (Nat.card n) (𝔸(n; Spec R) ↘ Spec R) := by
  have h : SmoothOfRelativeDimension (Nat.card n)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial n R))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card n))]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2
      (isStandardSmoothOfRelativeDimension_mvPolynomial R n)
  rw [← Iso.hom_inv_id_assoc (AffineSpace.SpecIso n R) (𝔸(n; Spec R) ↘ Spec R),
    AffineSpace.SpecIso_inv_over]
  exact Nat.zero_add (Nat.card n) ▸ smoothOfRelativeDimension_comp 0 _ _ _

end ComparisonTheorems.GeometricCanonicalBasis

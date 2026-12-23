import Canon.DerivedGeometry.SchemePoints
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.FunctorFibre
import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic

/-!
# Points of the de Rham prestack of a scheme over rings with nilpotents

Over a discrete algebra `R` the points of `X_dR` are the points of `X` over `R_red`.  So they
depend on `R_red` only, and for the affine line over dual numbers `R[ε]`, `R` reduced, they are
the elements of `R`, fewer than the points of the line itself.

## Main results

* `LanglandsTheory.nonempty_schemeDeRham_discretePoints_equiv`
* `LanglandsTheory.nonempty_schemeDeRham_spec_discretePoints_equiv`
* `LanglandsTheory.nonempty_schemeDeRham_reduction_equiv`
* `LanglandsTheory.nonempty_schemeDeRham_line_dualNumber_equiv`
* `LanglandsTheory.not_nonempty_schemeDeRham_line_equiv_points`
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
open scoped DualNumber

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- The points of `X_dR` over the discrete animated algebra of `R`. -/
abbrev DiscreteDeRhamPoints (X : Over (Spec (CommRingCat.of k))) (R : CommAlgCat.{u} k) :
    Type (u + 1) :=
  {P : (schemeDeRham X).points _⦋0⦌ // (schemeDeRham X).proj.app _ P =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)}

/-- **The points of `X_dR` over `R` are the points of `X` over `R_red`.** -/
theorem nonempty_schemeDeRham_discretePoints_equiv (X : Over (Spec (CommRingCat.of k)))
    (R : CommAlgCat.{u} k) :
    Nonempty (DiscreteDeRhamPoints X R ≃ ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj
      ((CommAlgCat.nilradicalReduction k).obj R)) := by
  obtain ⟨e⟩ := nonempty_fibre_deRham_ofFunctor_equiv
    ((Scheme.schemePoints (CommRingCat.of k)).obj X)
    ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R))
  obtain ⟨i⟩ := nonempty_reducedPiZero_ofAlgebraFunctor_iso k R
  exact ⟨e.trans (((Scheme.schemePoints (CommRingCat.of k)).obj X).mapIso i).toEquiv⟩

/-- The points of an affine scheme over an algebra are the maps of algebras. -/
def pointsOfSpecEquiv (A R : CommAlgCat.{u} k) :
    (A ⟶ R) ≃ ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op A))).obj R :=
  haveI : (algSpec (CommRingCat.of k)).Full := algSpec.instFull
  haveI : (algSpec (CommRingCat.of k)).Faithful := algSpec.instFaithful
  Quiver.Hom.opEquiv.trans
    (Functor.FullyFaithful.ofFullyFaithful (algSpec (CommRingCat.of k))).homEquiv

/-- On an affine scheme they are the algebra maps to `R_red`. -/
theorem nonempty_schemeDeRham_spec_discretePoints_equiv (A R : CommAlgCat.{u} k) :
    Nonempty (DiscreteDeRhamPoints ((algSpec (CommRingCat.of k)).obj (op A)) R ≃
      (A ⟶ (CommAlgCat.nilradicalReduction k).obj R)) := by
  obtain ⟨e⟩ := nonempty_schemeDeRham_discretePoints_equiv _ R
  exact ⟨e.trans (pointsOfSpecEquiv A _).symm⟩

/-- The reduction of a reduced algebra is the algebra. -/
theorem nonempty_nilradicalReduction_iso_of_isReduced (R : CommAlgCat.{u} k) [IsReduced R] :
    Nonempty ((CommAlgCat.nilradicalReduction k).obj R ≅ R) :=
  ⟨CommAlgCat.isoMk ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero R)).trans
    (AlgEquiv.quotientBot k R))⟩

/-- **`X_dR` does not see nilpotents**: its points over `R` are those over `R_red`. -/
theorem nonempty_schemeDeRham_reduction_equiv (X : Over (Spec (CommRingCat.of k)))
    (R : CommAlgCat.{u} k) :
    Nonempty (DiscreteDeRhamPoints X R ≃
      DiscreteDeRhamPoints X ((CommAlgCat.nilradicalReduction k).obj R)) := by
  obtain ⟨e⟩ := nonempty_schemeDeRham_discretePoints_equiv X R
  obtain ⟨e'⟩ := nonempty_schemeDeRham_discretePoints_equiv X
    ((CommAlgCat.nilradicalReduction k).obj R)
  have : IsReduced ((CommAlgCat.nilradicalReduction k).obj R) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  obtain ⟨i⟩ := nonempty_nilradicalReduction_iso_of_isReduced
    ((CommAlgCat.nilradicalReduction k).obj R)
  exact ⟨e.trans ((((Scheme.schemePoints (CommRingCat.of k)).obj X).mapIso i.symm).toEquiv.trans
    e'.symm)⟩

/-- Dual numbers over a reduced algebra reduce to the algebra. -/
theorem nonempty_nilradicalReduction_dualNumber_iso (R : CommAlgCat.{u} k) [IsReduced R] :
    Nonempty ((CommAlgCat.nilradicalReduction k).obj (CommAlgCat.of k R[ε]) ≅ R) := by
  have hs : Function.Surjective (TrivSqZeroExt.fstHom k R R) := fun r =>
    ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.fst_inl R r⟩
  have hk : RingHom.ker (TrivSqZeroExt.fstHom k R R) = nilradical R[ε] := Ideal.ext fun x => by
    rw [mem_nilradical, TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero]
    rfl
  exact ⟨CommAlgCat.isoMk ((Ideal.quotientEquivAlgOfEq k hk.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hs))⟩

/-- The affine line over `k`. -/
abbrev line (k : Type u) [CommRing k] : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial PUnit.{u+1} k)

/-- Maps out of the coordinate ring of the line are elements. -/
def lineHomEquiv (R : CommAlgCat.{u} k) : (line k ⟶ R) ≃ R where
  toFun f := f.hom (MvPolynomial.X PUnit.unit)
  invFun r := CommAlgCat.ofHom (MvPolynomial.aeval fun _ => r)
  left_inv _ := CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i)
  right_inv _ := MvPolynomial.aeval_X _ PUnit.unit

/-- **The points of the de Rham line over `R[ε]` are the elements of `R`**, `R` reduced. -/
theorem nonempty_schemeDeRham_line_dualNumber_equiv (R : CommAlgCat.{u} k) [IsReduced R] :
    Nonempty (DiscreteDeRhamPoints ((algSpec (CommRingCat.of k)).obj (op (line k)))
      (CommAlgCat.of k R[ε]) ≃ R) := by
  obtain ⟨e⟩ := nonempty_schemeDeRham_spec_discretePoints_equiv (line k) (CommAlgCat.of k R[ε])
  obtain ⟨i⟩ := nonempty_nilradicalReduction_dualNumber_iso R
  exact ⟨e.trans ((Iso.homToEquiv i).trans (lineHomEquiv R))⟩

/-- Over `𝔽₂[ε]` the de Rham line has two points and the line four: reduction is not the
identity. -/
theorem not_nonempty_schemeDeRham_line_equiv_points :
    ¬ Nonempty (DiscreteDeRhamPoints ((algSpec (CommRingCat.of (ZMod 2))).obj (op (line (ZMod 2))))
        (CommAlgCat.of (ZMod 2) (ZMod 2)[ε]) ≃
      ((Scheme.schemePoints (CommRingCat.of (ZMod 2))).obj
        ((algSpec (CommRingCat.of (ZMod 2))).obj (op (line (ZMod 2))))).obj
          (CommAlgCat.of (ZMod 2) (ZMod 2)[ε])) := by
  rintro ⟨e⟩
  obtain ⟨d⟩ := nonempty_schemeDeRham_line_dualNumber_equiv (CommAlgCat.of (ZMod 2) (ZMod 2))
  have h : ZMod 2 ≃ ZMod 2 × ZMod 2 :=
    d.symm.trans (e.trans ((pointsOfSpecEquiv
      (line (ZMod 2)) _).symm.trans (lineHomEquiv _)))
  exact absurd (Fintype.card_congr h) (by decide)

end LanglandsTheory

end

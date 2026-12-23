/-
The Crane–Yetter state sums of graded lines on the 4-sphere.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.ClosedManifolds
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The state sum of the 4-sphere

For the graded vector spaces of a finite abelian group whose braiding is a bicharacter, every
triangulation of the 4-sphere has the dimension of the category as its state sum.

## Main results

* `FurtherTheory.LineStateSum.eq_premodularDim_of_sphere`
-/

universe u

open CategoryTheory groupCohomology groupCohomology.mulAbelianCocycles₃ Metric
open TensorCat TensorCat.VecG AlgebraicTopology CraneYetter
open scoped Manifold

namespace FurtherTheory.LineStateSum

/-- The second cohomology of the 4-sphere is trivial, with any coefficients. -/
theorem subsingleton_singularCohomology_two_sphere (A : Type) [AddCommGroup A] :
    Subsingleton (singularCohomologyB ℤ (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) A 2) := by
  have h2 := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 2)
    (d := 4) (by norm_num) (by norm_num)
  have h1 : Subsingleton ((singularChainComplexB ℤ
      (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).homology 1) :=
    Hurewicz.subsingleton_homology_one_sphere (R := ℤ) ULift.moduleEquiv (n := 4) (by norm_num)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  refine (Submodule.Quotient.mk_eq_zero _).2 (mem_singularCoboundaries_succ_iff.2
    (exists_singularCoboundary_eq_of_forall_intCycle fun z hz => ?_))
  obtain ⟨b, rfl⟩ := exists_boundary_eq_of_subsingleton_homology 1 h2 hz
  refine (linearCombination_singularCoboundary_eq (R := ℤ) 2 φ.1 b).symm.trans ?_
  rw [mem_singularCocycles_iff.1 φ.2, Finsupp.linearCombination_zero, LinearMap.zero_apply]

variable {k : Type u} [Field k] {A : Type} [AddCommGroup A] [Finite A]
  {ζ : mulAbelianCocycles₃ (Multiplicative A) kˣ}

/-- **The state sum of the 4-sphere** for graded lines is the dimension. -/
theorem eq_premodularDim_of_sphere (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    {o : Manifold.Orientation (𝓡 4) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
    {T : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)} {s : k}
    (h : IsStateSum k (twist ζ) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) o T s) :
    s = premodularDim k (twist ζ) := by
  have := subsingleton_singularCohomology_two_sphere A
  have := subsingleton_singularCohomology_one_sphere (R := ℤ) (A := A) (n := 4) (by norm_num)
  obtain ⟨-, -, oT, -, -, -, -, -, -, hfc, -⟩ := id h
  obtain ⟨Q, hQ⟩ := exists_squareUnit hζ hfc.boundary_eq_zero
  have hQ0 : ∀ x, Q x = 1 := fun x => by
    rw [Subsingleton.elim x (Submodule.Quotient.mk 0 : singularCohomologyB ℤ _ A 2)]
    refine Additive.ofMul.injective ((hQ 0).trans ?_)
    simp
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 4) (by norm_num)
  rw [eq_finsum_cohomology hζ h hfc hQ,
    Nat.card_congr (singularCohomologyZeroEquivOfPathConnected _ _ _).toEquiv,
    Nat.card_unique (α := singularCohomologyB ℤ _ A 1), Nat.cast_one, div_one,
    finsum_eq_single _ 0 fun x hx => (hx (Subsingleton.elim _ _)).elim, hQ0, Units.val_one, mul_one,
    premodularDim_twist, Nat.card_congr (Multiplicative.toAdd (α := A))]

end FurtherTheory.LineStateSum

import Canon.Lemmas.DerivedGeometry.PerfectExamples.PointSheaf
import Canon.Lemmas.FurtherNotions.PerfectStacks.AffinePerfect
import Canon.Lemmas.FurtherNotions.PerfectStacks.IdempotentModule

/-!
# A perfect sheaf without finite resolution

A sheaf on a prestack with an initial point is perfect if its value there is.  If the ground ring
has an idempotent besides `0` and `1`, then the summand that it cuts out gives a perfect sheaf on
the point that no finite semifree module resolves.

## Main results

* `FurtherNotions.isPerfectObject_of_isStronglyInitial`: perfection at an initial point suffices.
* `FurtherNotions.exists_isPerfectObject_not_finite`: a perfect sheaf that is not finite.
-/

universe u

open CategoryTheory Opposite SSet InfinityCat Simplicial DerivedGeometry DerivedGeometry.DGModule
open DerivedGeometry.Prestack

namespace FurtherNotions

open IdempotentModule

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The summand of the ground ring that a nontrivial idempotent cuts out has no finite
resolution. -/
theorem eq_zero_or_one_of_isSemifreeResolution {e : k} (he : IsIdempotentElem e)
    {F : SemifreeModule (groundSemifree k).1.obj} [Finite F.basis]
    (hF : IsSemifreeResolution F (resolution _ he).toDGModule) : e = 0 ∨ e = 1 := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact .inl (Subsingleton.elim _ _)
  have := Fintype.ofFinite F.basis
  have h := sum_negOnePow_degree_eq _ he (fun (a : k) => show a ∈ groundDeg k 0 by simp [groundDeg])
    (fun a b => mul_comm (a : k) b) hF
  have : CharZero k := algebraRat.charZero k
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : k) = e :=
    ⟨∑ b, ((F.degree b).negOnePow : ℤ), (Int.cast_sum _ _).trans h⟩
  subst hn
  have hn : n * n = n := by exact_mod_cast he.eq
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hn with rfl | rfl
  · exact .inl Int.cast_zero
  · exact .inr Int.cast_one

/-- **A sheaf on a prestack with an initial point is perfect if its value there is.** -/
theorem isPerfectObject_of_isStronglyInitial (Y : Prestack k)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ a, ((tupleOf ((evaluation Y y ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
      a).toDGModule.IsPerfect) : IsPerfectObject Y x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  exact isPerfectObject_of_isDualisable Y (IsEquivalence.isDualisable_of_app
    (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩) (D := ⟨_, modProj _, hv _⟩)
    (isSymMonFunctor_evaluation hq Y y)
    (isEquivalence_evaluation_of_isStronglyInitial hq.1 Y hy)
    (isDualisable_of_forall_isPerfect (fun _ _ h => isDualisable_of_isRetractOfFinite h) _ h))

/-- **Perfect sheaves need not be finite.** If the ground ring has an idempotent besides `0` and
`1`, some perfect sheaf on the point has a value without finite resolution. -/
theorem exists_isPerfectObject_not_finite {e : k} (he : IsIdempotentElem e) (h₀ : e ≠ 0)
    (h₁ : e ≠ 1) : ∃ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌, IsPerfectObject (point k) x ∧
      ∃ y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌, ∀ a F, Finite F.basis →
        ¬ IsSemifreeResolution F
          ((tupleOf ((evaluation (point k) y ≫ (DerivedGeometry.Mod _).ι).app _ x.1)).obj
            a).toDGModule := by
  obtain ⟨y, hy, hR⟩ := exists_isStronglyInitial_point (k := k)
  obtain ⟨x, h⟩ := exists_sheaf_tupleOf hy hR (resolution _ he)
  refine ⟨x, isPerfectObject_of_isStronglyInitial _ hy ?_, y, ?_⟩
  · rw [h]
    exact fun _ => (isRetractOfFinite_resolution _ he).isPerfect
  · rw [h]
    exact fun _ F _ hF => (eq_zero_or_one_of_isSemifreeResolution he hF).elim h₀ h₁

end FurtherNotions

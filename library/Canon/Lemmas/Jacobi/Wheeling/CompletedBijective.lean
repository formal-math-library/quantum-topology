import Canon.Lemmas.Jacobi.Wheeling.WheelsSeries

/-!
# The wheeling map is a bijection of the degree completion of the open diagrams

The wheeling map `∂_Ω` of the space of open Jacobi diagrams keeps the degree and is bijective,
as the operator of the exponential of a series of wheels without a constant term. The space is
the direct sum of its parts of given degree, so the map reflects the degree, and applied to
every term of a series it is a bijection of the degree completion.

## Main results

* `Jacobi.mapL_wheelingMap_bijective`: the wheeling map on the degree completion of the space
  of open diagrams is bijective.
-/

noncomputable section

namespace Jacobi

open TangleSpace GradedCompletion

/-- The wheeling map applied to every term of a series of open Jacobi diagrams is a bijection
of the degree completion: the wheels element is the exponential of the series of the wheels with
the modified Bernoulli numbers as coefficients, which has no constant term, and the operator of
such an exponential is bijective in each degree, keeps the degree and so reflects it. -/
theorem mapL_wheelingMap_bijective (k : Type*) [Field k] [CharZero k] :
    Function.Bijective
      (mapL (wheelingMap k () (Or.inl rfl))
        (fun _ _ hx => wheelingMap_mem_degreePart k () (Or.inl rfl) hx) :
        GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
          GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :=
  mapL_bijective_of_apply_of_eq_exp_wheelsSeries
    (c := fun m => algebraMap ℚ k (modifiedBernoulli m))
    (by rw [modifiedBernoulli_zero, map_zero])
    (fun D => (wheelingMap_of k () (Or.inl rfl) D).trans (LinearMap.sum_apply _ _ _).symm) _

end Jacobi

end

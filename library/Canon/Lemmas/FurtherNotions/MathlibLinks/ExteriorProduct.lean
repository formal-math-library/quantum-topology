import Canon.Manifold.Dolbeault
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# The wedge product of forms and Mathlib's exterior product

At every point the wedge product of two forms with values in a topological algebra is Mathlib's exterior
product of alternating maps, followed by the multiplication of the algebra.

## Main results

* `FurtherNotions.toAlternatingMap_wedgeForms`: that comparison.
-/

open scoped Manifold

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*} [Ring A]
  [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A] {p q : ℕ}

/-- The wedge product on a vector space is Mathlib's exterior product. -/
theorem toAlternatingMap_wedgeAt (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) :
    (Manifold.wedgeAt a b).toAlternatingMap = ((LinearMap.mul' ℝ A).compAlternatingMap
      (a.toAlternatingMap.domCoprod b.toAlternatingMap)).domDomCongr finSumFinEquiv := by
  ext v
  have h := congrArg (LinearMap.mul' ℝ A) (congr($(MultilinearMap.domCoprod_alternization_eq
    a.toAlternatingMap b.toAlternatingMap) (v ∘ finSumFinEquiv)))
  rw [MultilinearMap.alternatization_apply] at h
  simp only [map_sum, Fintype.card_fin] at h
  rw [← Equiv.sum_comp (finSumFinEquiv (m := p) (n := q)).symm.permCongr] at h
  refine (inv_smul_eq_iff₀ (by positivity)).2 (Eq.trans ?_ (h.trans ?_))
  · refine (ContinuousMultilinearMap.alternatization_apply_apply _ v).trans
      (Finset.sum_congr rfl fun σ _ => ?_)
    rw [Equiv.Perm.sign_permCongr, Units.smul_def, Units.smul_def, map_zsmul]
    refine congrArg _ ?_
    simp [Function.comp_def]
  · refine (map_nsmul (LinearMap.mul' ℝ A) (p.factorial * q.factorial) _).trans ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul]
    rfl

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H X]

/-- **The wedge product of two forms** is at every point Mathlib's exterior product, followed by the
multiplication of the algebra of values. -/
theorem toAlternatingMap_wedgeForms (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (x : X) :
    (Manifold.wedgeForms α β x).toAlternatingMap = ((LinearMap.mul' ℝ A).compAlternatingMap
      ((α x).toAlternatingMap.domCoprod (β x).toAlternatingMap)).domDomCongr finSumFinEquiv :=
  toAlternatingMap_wedgeAt (E := E) (α x) (β x)

end FurtherNotions

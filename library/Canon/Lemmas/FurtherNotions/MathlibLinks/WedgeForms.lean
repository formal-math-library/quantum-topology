import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# The wedge product of forms and Mathlib's product of alternating maps

Mathlib's product of two alternating maps has its values in a tensor product and its arguments
indexed by a sum of types.  Multiplying the values in an algebra and numbering the arguments gives
the wedge product of forms at a point: `FurtherNotions.wedgeForms_apply_eq_mul'_domCoprod`.
-/

open Equiv

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Type*} [Ring A]
  [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A] {p q : ℕ}

/-- Agreement with Mathlib, on a vector space: the wedge product of two alternating maps with values
in an algebra is Mathlib's product, followed by the multiplication of the values. -/
theorem wedgeAt_apply_eq_mul'_domCoprod (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A)
    (v : Fin (p + q) → E) :
    Manifold.wedgeAt a b v = LinearMap.mul' ℝ A
      (a.toAlternatingMap.domCoprod b.toAlternatingMap (v ∘ finSumFinEquiv)) := by
  have h := congrArg (LinearMap.mul' ℝ A) (DFunLike.congr_fun
    (MultilinearMap.domCoprod_alternization_eq a.toAlternatingMap b.toAlternatingMap)
    (v ∘ finSumFinEquiv))
  rw [AlternatingMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    MultilinearMap.alternatization_apply, map_sum, Fintype.card_fin, Fintype.card_fin,
    ← inv_smul_eq_iff₀ (by positivity)] at h
  rw [← h, Nat.cast_mul, TopologicalWedge.wedgeAt_apply, TopologicalWedge.signedSum]
  congr 1
  refine (Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_).symm
  rw [Perm.sign_permCongr]
  simp [Function.comp_def]

/-- Agreement with Mathlib. The wedge product of two forms on a manifold with values in an algebra
is at every point Mathlib's product of alternating maps, followed by the multiplication of the
values. -/
theorem wedgeForms_apply_eq_mul'_domCoprod {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) (x : X)
    (v : Fin (p + q) → TangentSpace J x) :
    Manifold.wedgeForms α β x v = LinearMap.mul' ℝ A
      ((α x).toAlternatingMap.domCoprod (β x).toAlternatingMap (v ∘ finSumFinEquiv)) :=
  wedgeAt_apply_eq_mul'_domCoprod (E := E) (α x) (β x) v

end FurtherNotions

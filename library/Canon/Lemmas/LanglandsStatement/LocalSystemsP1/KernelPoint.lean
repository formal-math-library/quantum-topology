/-
Points of the Lie algebra functor are tangent vectors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.UniversalConnection

/-!
# Kernel points and tangent vectors

The map from the kernel of `G(R[ε]) → G(R)` to tangent vectors at the unit with values in `R` is a
bijection: a vector `D` comes from the point `a ↦ counit a + D a ε`.

## Main results

* `LanglandsStatement.ProjectiveLine.bijective_tangentVector`
-/

noncomputable section

open CategoryTheory WithConv HopfAlgebra TrivSqZeroExt

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : CommAlgCat.{u} k}

/-- The algebra map of a tangent vector to the dual numbers. -/
def dualPoint (D : TangentVector k H R) : H →ₐ[k] DualNumber R :=
  AlgHom.ofLinearMap
    ((inlAlgHom k (R : Type u) (R : Type u)).toLinearMap ∘ₗ
        (Algebra.linearMap k R ∘ₗ Coalgebra.counit) +
      (inrHom (R : Type u) (R : Type u)).restrictScalars k ∘ₗ D.form.ofConv)
    (TrivSqZeroExt.ext (by simp) (by simp [Bialgebra.tangent_apply_one D.leibniz]))
    (fun a b => TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
      (by simp [D.leibniz, algebraMap_eq_inl']))

/-- The map from kernel points to tangent vectors is bijective. -/
theorem bijective_tangentVector :
    Function.Bijective (tangentVector : (pointReduction k H R).ker → TangentVector k H R) := by
  refine ⟨fun x y h => Subtype.ext (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a =>
    TrivSqZeroExt.ext (by rw [fst_ker_apply, fst_ker_apply]) ?_))), fun D => ?_⟩
  · simpa using congrArg (fun E : TangentVector k H R => E.form.ofConv a) h
  · have hval : ∀ f : H →ₐ[k] DualNumber R,
        (Points.ofAlgHom k H f : WithConv (H →ₐ[k] DualNumber R)).ofConv = f := fun f => by
      simp [Points.ofAlgHom, pointsMap, universalPoint, toUnits]
    refine ⟨⟨Points.ofAlgHom k H (dualPoint D), Units.ext (WithConv.ofConv_injective
      (AlgHom.ext fun a => ?_))⟩, ?_⟩
    · show ((Points.ofAlgHom k H (dualPoint D) : WithConv (H →ₐ[k] DualNumber R)).ofConv a).fst =
        algebraMap k R (Coalgebra.counit a)
      rw [hval]
      simp [dualPoint, algebraMap_eq_inl']
    · obtain ⟨form, hD⟩ := D
      simp only [tangentVector]
      congr 1
      refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
      show ((Points.ofAlgHom k H (dualPoint ⟨form, hD⟩) :
        WithConv (H →ₐ[k] DualNumber R)).ofConv a).snd = _
      rw [hval]
      simp [dualPoint, algebraMap_eq_inl']

end LanglandsStatement.ProjectiveLine

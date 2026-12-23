import Canon.Lemmas.FurtherNotions.FredholmK.Difference
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Even

/-!
# Second gradations of larger bundles

A second gradation of a subbundle is one of the whole bundle: it is the first gradation on the
orthogonal complement.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.push`: this gradation.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle.SecondGradation

variable {τ : EquivariantTwist} {L H : TwistedHilbertBundle τ}
  {κ : C(τ.space, L.fiber →L[ℂ] H.fiber)} (hκ : L.IsEven H κ) (h : ∀ x v, ‖κ x v‖ = ‖v‖)
  (η : L.SecondGradation)

/-- A second gradation of a subbundle as one of the whole bundle. -/
def push : H.SecondGradation where
  toFun := H.grading + ⟨fun x => κ x ∘L η.diff x ∘L adj κ x,
    κ.continuous.clm_comp (η.continuous_diff.clm_comp (adj κ).continuous)⟩
  isField :=
    { isSelfAdjoint := fun x => by
        have h₁ := (η.isSelfAdjoint_diff x).conj_adjoint (κ x)
        exact (H.isSelfAdjoint_grading x).add h₁
      op_apply := fun e x v => by
        show H.op e x (H.grading x v + κ x (η.diff x (adj κ x v))) = _ • (H.grading _ (H.op e x v) +
          κ _ (η.diff _ (adj κ _ (H.op e x v))))
        rw [map_add, H.op_grading, ← hκ.map_op, η.op_diff, hκ.adj.map_op, smul_add, map_smul] }
  mul_self x := ContinuousLinearMap.ext fun v => by
    have h₁ (v) : adj κ x (κ x v) = v :=
      DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (h x)) v
    have h₂ (a) : L.grading x (η.diff x a) + η.diff x (L.grading x a + η.diff x a) = 0 := by
      have h₃ : η.toFun x (η.toFun x a) = a := DFunLike.congr_fun (η.mul_self x) a
      rw [η.diff_apply, add_sub_cancel, η.diff_apply, h₃, map_sub, L.grading_grading]
      abel
    show H.grading x (H.grading x v + κ x (η.diff x (adj κ x v))) +
      κ x (η.diff x (adj κ x (H.grading x v + κ x (η.diff x (adj κ x v))))) = v
    rw [map_add, map_add (adj κ x), h₁, hκ.adj.map_grading, H.grading_grading, ← hκ.map_grading,
      add_assoc, ← map_add, h₂, map_zero, add_zero]

end TwistedHilbertBundle.SecondGradation

end FurtherNotions

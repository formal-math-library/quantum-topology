/-
Differences of solutions of two evolution equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Differences of solutions

Let `x` and `w` solve evolution equations for one operator `T`, with terms `K` and `K₁`.  A multiple
of `x` at moved times, less `w`, solves the moved first equation.  Its right hand side contains the
difference of the terms.

## Main result

* `FurtherProofs.InstantonKnot.SolvesPath.smul_sub`
-/

open Module UniformSpace

namespace FurtherProofs.InstantonKnot

/-- The difference of two solutions, at moved times and with a factor, solves an equation. -/
theorem SolvesPath.smul_sub {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {K K₁ : ℝ → End ℝ S} {f g x w : ℝ → S} (h : SolvesPath T K f x)
    (h₁ : SolvesPath T K₁ g w) (r c : ℝ) : SolvesPath T (fun t => K (t + c))
      (fun t => r • f (t + c) - g t - (K (t + c) (w t) - K₁ t (w t)))
      fun t => r • x (t + c) - w t := fun t => by
  have h2 := (((h (t + c)).comp_add_const t c).const_smul r).sub (h₁ t)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [← Completion.coe_smul, ← Completion.coe_sub]
    congr 1
    rw [map_sub T, map_smul T, map_sub, map_smul]
    module
  · exact (Completion.coe_sub _ _).trans (congrArg (· - _) (Completion.coe_smul _ _))

end FurtherProofs.InstantonKnot

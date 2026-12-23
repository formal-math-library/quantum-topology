/-
The linking cochain of a closed curve of space.
-/
import Canon.Lemmas.GordonLitherland.Branched.CupNormalisationWinding
import Canon.Lemmas.Knot.LinkingPotential
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Knot.LinkingNumber

/-!
# The linking cochain of a closed curve

The winding cochain of the solid angle of a closed curve `z` of `ℝ³` is a cocycle off the curve
whose values on closed curves missing `z` are the linking numbers with `z`.

## Main results

* `Knot.HalfSolvable.exists_linkingCocycle`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set SingularSimplex
open scoped ContDiff

noncomputable section

namespace Knot.HalfSolvable

/-- The chain of a closed curve is the simplex of the loop which runs it once. -/
theorem loopChain_eq_single_ofPath {X : Type} [TopologicalSpace X] (c : C(Circle, X)) :
    loopChain c = Finsupp.single (ofPath ((Circle.loop 0 1).map c.continuous)) 1 := by
  rw [loopChain]
  congr 1
  refine ext_toMap fun t => ?_
  rw [toMap_ofPath]
  simp only [Path.map_coe, Function.comp_apply]
  show c (Circle.loopSimplex t) = c (Circle.exp _)
  rw [Circle.loopSimplex_apply]
  congr 2
  rw [show (stdSimplexHomeomorphUnitInterval t : ℝ) = t 1 from rfl]
  push_cast
  ring

/-- **The linking cochain.**  A closed curve `z` of class `C¹` has an integral cochain of `ℝ³`
which is a cocycle off `z` and takes on each closed curve of class `C¹` that misses `z` the
linking number of the two. -/
theorem exists_linkingCocycle {z : ℝ → EuclideanSpace ℝ (Fin 3)} (hz : ContDiff ℝ 1 z)
    (hp : Function.Periodic z (2 * Real.pi)) :
    ∃ μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1,
      IsVanishingOn (singularCoboundary ℤ (EuclideanSpace ℝ (Fin 3)) ℤ 1 μ) (range z)ᶜ ∧
      ∀ c : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => c (Circle.exp t)) →
        (∀ w, c w ∉ range z) →
          Finsupp.linearCombination ℤ μ (loopChain c) =
            curveLinkingNumber z fun t => c (Circle.exp t) := by
  have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : AddCircle (4 * Real.pi) → ℝ, ∀ a, (s a : AddCircle (4 * Real.pi)) = a :=
    ⟨Function.surjInv QuotientAddGroup.mk_surjective, Function.surjInv_eq _⟩
  refine ⟨AddCircle.windingCochain (solidAngleAt z) s,
    AddCircle.isVanishingOn_coboundary_windingCochain hne hs (continuousOn_solidAngleAt hz hp),
    fun c hc hcz => ?_⟩
  rw [loopChain_eq_single_ofPath, Finsupp.linearCombination_single, one_smul]
  have hper : Function.Periodic (fun t => c (Circle.exp t)) (2 * Real.pi) := fun t => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hmiss : ∀ u t, z u ≠ c (Circle.exp t) := fun u t h => hcz _ ⟨u, h⟩
  have h := AddCircle.mul_windingCochain_ofPath_loop hne hs (continuousOn_solidAngleAt hz hp)
    ((Circle.loop 0 1).map c.continuous) fun t => hcz _
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hz hp hc hmiss
  rw [AddCircle.liftIncrease_eq (c := -solidAngleAt z (c (Circle.exp 0)))
    (θ := fun t => F (2 * Real.pi * t)) (by fun_prop) fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      rw [hFΩ, Path.extend_apply _ ht]
      congr 2
      show c (Circle.exp _) = c (Circle.exp _)
      congr 2
      push_cast
      ring,
    mul_zero, mul_one, hF2] at h
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral hz hc hp hper hmiss
  rw [hk] at h
  rw [curveLinkingNumber, hk, mul_div_cancel_left₀ _ hne, round_intCast]
  exact_mod_cast mul_left_cancel₀ hne h

end Knot.HalfSolvable

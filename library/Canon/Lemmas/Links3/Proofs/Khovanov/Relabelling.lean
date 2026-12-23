import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Published3.Khovanov.ReducedInclusion
import Canon.Published3.Khovanov.ShumakovitchOperator

/-!
# Shumakovitch's operator and the inclusion of the reduced complex

The proof that the reduced Khovanov complex does not depend on the marked point modulo 2 relabels
circles from `x` to `1` (`KhovanovB.relabelSum`) and includes the reduced complex in the Khovanov
complex (`KhovanovB.markedLift`), both given by their coefficients.  These are the official maps,
which are given on basis vectors.  On abstract circles the first is
`KhovanovB.CubeCommutes.relabelSumL`; on the circles of a smoothing this is the official operator.

## Main results

* `Published3.Links.Relabelling.relabelSum_eq_shumakovitchNu`
* `Published3.Links.Relabelling.relabelSumL_eq_shumakovitchNu`
* `Published3.Links.Relabelling.markedLift_eq_reducedInclusion`
-/

namespace Published3.Links.Relabelling

open Diagram KhovanovB Khovanov

variable (R : Type*) [CommRing R] (D : PD)

/-- **Relabelling from `x` to `1`.** The sum of the relabellings of the proofs is Shumakovitch's
operator, over every commutative ring. -/
theorem relabelSum_eq_shumakovitchNu : relabelSum R D = shumakovitchNu R D := by
  refine (Pi.basisFun R (EnhancedState D)).ext fun S => ?_
  rw [shumakovitchNu, Module.Basis.constr_basis, Pi.basisFun_apply]
  obtain ⟨s, l⟩ := S
  refine funext fun T => ?_
  obtain ⟨t, m⟩ := T
  rw [relabelSum_apply, Finset.sum_apply, Finset.sum_filter]
  by_cases hs : t = s
  · subst hs
    apply Finset.sum_congr rfl
    intro b _
    simp only [Pi.single_apply, EnhancedState.mk.injEq, heq_eq_eq, true_and]
    by_cases hm : m b = true
    · rw [if_pos hm, ← ite_and, if_neg]
      rintro ⟨-, h⟩
      rw [h] at hm
      simp at hm
    · rw [if_neg hm, ← ite_and]
      refine if_congr ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩ rfl rfl
      · simp [← h, ← Bool.eq_false_of_not_eq_true hm]
      · simp [h', ← h]
  · trans (0 : R)
    · apply Finset.sum_eq_zero
      intro b _
      simp [hs]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      simp [hs]

/-- **Relabelling of abstract circles.** On the chains over one smoothing `s` of a diagram the
operator of the proofs for the set of circles of `s` is Shumakovitch's operator. -/
theorem relabelSumL_eq_shumakovitchNu (s : D.State) (f : EnhancedState D → R) :
    CubeCommutes.relabelSumL R (fun l => f ⟨s, l⟩) = fun l => shumakovitchNu R D f ⟨s, l⟩ := by
  funext l
  rw [← relabelSum_eq_shumakovitchNu, relabelSum_apply, CubeCommutes.relabelSumL,
    LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- **The inclusion of the reduced complex.** The lift of the proofs is the official inclusion,
over every commutative ring. -/
theorem markedLift_eq_reducedInclusion (p : D.Edge) :
    markedLift R D p = reducedInclusion R D p := by
  refine (Pi.basisFun R (ReducedState D p)).ext fun S => ?_
  rw [reducedInclusion, Module.Basis.constr_basis, Pi.basisFun_apply]
  refine funext fun T => (markedLift_apply R D p _ T).trans ?_
  by_cases hT : T = ⟨S.1.state, Function.update S.1.label (D.circleOf S.1.state p) true⟩
  · subst hT
    rw [if_pos (Function.update_self ..), Pi.single_eq_same]
    refine (congrArg (Pi.single S 1) (Subtype.ext ?_)).trans (Pi.single_eq_same ..)
    simp [← show S.1.label (D.circleOf S.1.state p) = false from S.2]
  · rw [Pi.single_eq_of_ne hT, ite_eq_right_iff]
    refine fun h => Pi.single_eq_of_ne ?_ _
    rintro rfl
    refine hT ?_
    simp [← h]

end Published3.Links.Relabelling

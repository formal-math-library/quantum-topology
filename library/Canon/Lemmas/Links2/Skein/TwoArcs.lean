import Canon.Lemmas.Links2.Skein.LaminationClass
import Canon.Lemmas.Skein.TwoArcsClass

/-!
# Two arcs of the half-plane with a common end

The near arc and the far arc of the closed half-plane end at one marked point.  Both products of
their classes are products over the curves of the lamination that consists of the two arcs.

## Main results

* `Published2.MarkedSurface.TwoArcs.isWeightedProduct`: the two products and their exponents.
-/

open Skein HalfPlaneBand HalfPlaneCrossing EndOrder MullerSkein TwoArcsClass
open scoped Manifold ContDiff

namespace Published2.MarkedSurface.TwoArcs

/-- **The two products** of the classes of the near arc and of the far arc are products over the
curves of the lamination with both arcs, with the exponents `-1` and `1`. -/
theorem isWeightedProduct (R : Type*) [CommRing R] (q : Rˣ)
    (F : MullerSkein halfPlaneOrientation threeMarks R q → ℕ →
      MullerSkein halfPlaneOrientation threeMarks R q) :
    IsWeightedProduct halfPlaneOrientation threeMarks R q F
        (Finsupp.single nearSet 1 + Finsupp.single farSet 1) (-1)
        (mk _ _ R q (nearArc pt_mem_threeMarks) * mk _ _ R q (farArc pt_mem_threeMarks)) ∧
      IsWeightedProduct halfPlaneOrientation threeMarks R q F
        (Finsupp.single nearSet 1 + Finsupp.single farSet 1) 1
        (mk _ _ R q (farArc pt_mem_threeMarks) * mk _ _ R q (nearArc pt_mem_threeMarks)) := by
  classical
  obtain ⟨-, -, hperm, -⟩ := single_add_single nearSet_ne_farSet one_ne_zero one_ne_zero
  have e0 : (Finsupp.single farSet 1 : Set (EuclideanHalfSpace 2) →₀ ℕ) nearSet = 0 :=
    Finsupp.single_eq_of_ne nearSet_ne_farSet
  have e1 : (Finsupp.single nearSet 1 : Set (EuclideanHalfSpace 2) →₀ ℕ) farSet = 0 :=
    Finsupp.single_eq_of_ne nearSet_ne_farSet.symm
  obtain ⟨i0, i1⟩ := inter_threeMarks_ne_empty
  obtain ⟨hc, hc', hs, hs'⟩ := exponents_near_far (fun t => smoothAbs (param (-8) 9 t))
    (fun t => -smoothAbs (param (-10) 9 t))
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  constructor
  · refine ⟨2, ![nearSet, farSet], ![nearParam, farParam],
      ![fun t => smoothAbs (param (-8) 9 t), fun t => -smoothAbs (param (-10) 9 t)],
      ![1 / 4, 1 / 4], ![nearArc pt_mem_threeMarks, farArc pt_mem_threeMarks], hperm,
      fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact ⟨rfl, isBandOver_nearArc⟩
      · exact ⟨rfl, isBandOver_farArc⟩
    · simp [IsQuantumBracelet.exponent, Fin.sum_univ_two, h0, h1, e0, e1, hc, hs, hs']
    · simp [List.ofFn_succ, e0, e1, i0, i1]
  · refine ⟨2, ![farSet, nearSet], ![farParam, nearParam],
      ![fun t => -smoothAbs (param (-10) 9 t), fun t => smoothAbs (param (-8) 9 t)],
      ![1 / 4, 1 / 4], ![farArc pt_mem_threeMarks, nearArc pt_mem_threeMarks],
      (List.Perm.swap _ _ _).trans hperm, fun i => ?_, ?_, ?_⟩
    · fin_cases i
      · exact ⟨rfl, isBandOver_farArc⟩
      · exact ⟨rfl, isBandOver_nearArc⟩
    · simp [IsQuantumBracelet.exponent, Fin.sum_univ_two, h0, h1, e0, e1, hc', hs, hs']
    · simp [List.ofFn_succ, e0, e1, i0, i1]

end Published2.MarkedSurface.TwoArcs

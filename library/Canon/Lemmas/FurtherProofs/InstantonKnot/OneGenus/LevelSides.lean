/-
Maps to the circle with a logarithm, by the sides of a level.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleFibre

/-!
# The sides of a level of a map to the circle

The argument of a map to the circle jumps at the level `-1`.  If the complement of the level has
two parts, so that the jump is always from the one to the other, then a full turn added on one
of them makes the argument continuous.

## Main results

* `InstantonKnot.isNull_of_sides`: such a map has a logarithm.
-/

open Set Filter Topology

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [TopologicalSpace X]

/-- A map to the circle has a logarithm if the complement of its level `-1` has two parts, such
that near the level its imaginary part is negative in the one and positive in the other. -/
theorem isNull_of_sides {u : C(X, Circle)} {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hcov : ∀ x, u x ≠ -1 → x ∈ A ∪ B)
    (h : ∀ x, u x = -1 → ∀ᶠ y in 𝓝 x, (y ∈ A → (u y : ℂ).im < 0) ∧ (y ∈ B → 0 < (u y : ℂ).im)) :
    Bruschlinsky.IsNull u := by
  classical
  have hu : Continuous fun x => (u x : ℂ) := continuous_subtype_val.comp u.continuous
  let F : X → ℝ := fun x => Complex.arg (u x) + if x ∈ A then 2 * Real.pi else 0
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · by_cases hx : u x = -1
    · have h1 : ContinuousAt (fun y => Complex.arg (-(u y : ℂ)) + Real.pi) x :=
        ((Complex.continuousAt_arg (by simp [hx])).comp (f := fun y => -(u y : ℂ))
          hu.neg.continuousAt).add_const _
      refine h1.congr ?_
      filter_upwards [h x hx] with y ⟨hyA, hyB⟩
      by_cases hA' : y ∈ A
      · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (hyA hA')]
        simp only [F, if_pos hA']
        ring
      · simp only [F, if_neg hA', add_zero]
        by_cases hy : u y = -1
        · simp [hy]
        · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hyB ((hcov y hy).resolve_left hA'))]
          ring
    · have h1 : ContinuousAt (fun y => Complex.arg (u y)) x :=
        (Complex.continuousAt_arg (Circle.coe_mem_slitPlane hx)).comp
          (f := fun y => (u y : ℂ)) hu.continuousAt
      rcases hcov x hx with hxA | hxB
      · refine (h1.add_const (2 * Real.pi)).congr ?_
        filter_upwards [hA.mem_nhds hxA] with y hy
        simp [F, hy]
      · refine h1.congr ?_
        filter_upwards [hB.mem_nhds hxB] with y hy
        simp [F, disjoint_right.1 hAB hy]
  · show u x = Circle.exp (F x)
    simp only [F]
    split_ifs
    · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
    · rw [add_zero, Circle.exp_arg]

end FurtherProofs.InstantonKnot

/-
The theory of the Hodge class is even and not topological.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.HodgeTheory
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# The theory of the Hodge class

The exponentials of the multiples of the first Chern class of the Hodge bundle have no parts of odd
degree, and their part of degree zero is another theory.

## Main results

* `FurtherTheory.isEven_hodgeTheory`: the theory is even.
* `FurtherTheory.degreeZero_hodgeTheory_ne`: its part of degree zero differs from it.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

/-- Classes can be multiplied by rational numbers. -/
local instance (X : Type*) [TopologicalSpace X] : Module ℚ (ComplexCohomology X) :=
  Module.compHom _ (algebraMap ℚ ℂ)

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
include hM

/-- **The theory of the Hodge class is even.** -/
theorem isEven_hodgeTheory (t : ℂ) : (hodgeTheory hM t).IsEven := fun g n h v k hk => by
  have hx : IsEvenClass (t • hodgeClass M g n) :=
    (isEvenClass_of_isPureDegree even_two (isPureDegree_hodgeClass hM h)).smul t
  obtain ⟨N, hN⟩ := (isNilpotent_hodgeClass hM h).smul t
  have he : IsEvenClass ((hodgeTheory hM t).omega g n v) := by
    simp only [hodgeTheory, if_pos h, MultilinearMap.smulRight_apply]
    rw [IsNilpotent.exp_eq_sum hN]
    exact (IsEvenClass.sum fun i _ => (hx.pow i).smul _).smul _
  have h2 := congrArg (DirectSum.component ℂ ℕ _ k) (he k hk)
  rw [map_zero] at h2
  exact (DirectSum.component.lof_self ℂ k _).symm.trans h2

/-- **The part of degree zero of the theory is another theory.** -/
theorem degreeZero_hodgeTheory_ne {t : ℂ} (ht : t ≠ 0) :
    (hodgeTheory hM t).degreeZero.omega 1 1 ≠ (hodgeTheory hM t).omega 1 1 := fun e => by
  have H := intersectionFacts_of_isDeligneMumford hM
  have h1 := integral_hodgeTheory_one_one hM t
  rw [← e] at h1
  have h0 : M.integral 1 1 (ComplexCohomology.degreeZero (M.space 1 1)
      ((hodgeTheory hM t).omega 1 1 fun _ => 1)) = 0 :=
    H.toIntegralFacts.eq_zero (by norm_num) (isPureDegree_degreePart 0 _) (by norm_num)
  exact ht (by simpa using h1.symm.trans h0)

end FurtherTheory

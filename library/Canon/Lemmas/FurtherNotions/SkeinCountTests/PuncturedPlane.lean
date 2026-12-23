/-
The first homology of the punctured plane.
-/
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.SkeinCount.DiscTurn
import Mathlib.Analysis.Complex.Isometry

/-!
# Loops about the origin

The first homology of the punctured plane is `ℤ`, by the number of turns about the origin, and the
unit circle is its generator.

## Main definitions

* `FurtherNotions.SkeinCountTests.circleClass`: the class of the unit circle.

## Main results

* `FurtherNotions.SkeinCountTests.exists_puncturedPlane_equiv`: the isomorphism with `ℤ`.
* `FurtherNotions.SkeinCountTests.boundary_discClass`: the circle is the boundary of the disc.
-/

noncomputable section

open Set Metric AlgebraicTopology SkeinsOnBranes JHolomorphic

namespace FurtherNotions.SkeinCountTests

/-- The inclusion of the unit circle in the punctured plane. -/
def circleInclusion : C(Circle, ({0}ᶜ : Set ℂ)) :=
  ⟨fun z => ⟨z, Circle.coe_ne_zero z⟩, by fun_prop⟩

/-- The class of the unit circle, run through once. -/
def circleClass : (singularChainComplexB ℤ ({0}ᶜ : Set ℂ)).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ ({0}ᶜ : Set ℂ)) 1
    (simplexChain (circleInclusion.comp (TopCat.circleLoopSimplex 1)))

/-- A map that takes the value one on a group isomorphic to `ℤ` is bijective. -/
theorem bijective_of_apply_eq_one {H : Type*} [AddCommGroup H] (ψ : H ≃+ ℤ) (k : H →+ ℤ) {x : H}
    (hx : k x = 1) : Function.Bijective k := by
  have hz : ∀ n : ℤ, k (ψ.symm n) = n * k (ψ.symm 1) := fun n => by
    rw [← smul_eq_mul, ← map_zsmul k, ← map_zsmul ψ.symm, smul_eq_mul, mul_one]
  have hne : k (ψ.symm 1) ≠ 0 := fun h0 => by
    have := hz (ψ x)
    rw [ψ.symm_apply_apply, hx, h0, mul_zero] at this
    exact one_ne_zero this
  refine ⟨(injective_iff_map_eq_zero k).2 fun z h0 => ?_, fun n => ⟨n • x, by simp [hx]⟩⟩
  have := hz (ψ z)
  rw [ψ.symm_apply_apply, h0] at this
  exact ψ.map_eq_zero_iff.1 ((mul_eq_zero.1 this.symm).resolve_right hne)

/-- The first homology of the punctured plane is infinite cyclic. -/
theorem nonempty_puncturedPlane_equiv :
    Nonempty ((singularChainComplexB ℤ ({0}ᶜ : Set ℂ)).homology 1 ≃+ ℤ) := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  let down : C ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨ψ₁⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  obtain ⟨e⟩ := nonempty_homotopyEquiv_compl_zero_sphere (F := EuclideanSpace ℝ (Fin 2))
  let h : ({0}ᶜ : Set ℂ) ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  exact ⟨(((singularHomologyLinearEquivOfHomotopyEquiv C 1 (h.toHomotopyEquiv.trans e)).trans
    ψ₁).trans down).toAddEquiv⟩

/-- The direction turns once along the unit circle. -/
theorem turn_circleClass : turn direction circleClass = 2 * Real.pi := by
  refine (turn_cycleClass direction _ ((isCycle_succ_iff ℤ 0 _).2 ?_)).trans ?_
  · refine (d_simplexChain (n := 0) _).trans ?_
    rw [Fin.sum_univ_two, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      TopCat.circleLoopSimplex_comp_stdFace, TopCat.circleLoopSimplex_comp_stdFace]
    simp
  · have h : direction.comp circleInclusion = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z => Subtype.ext <| (coe_direction _).trans <| by
        show (z : ℂ) / (‖(z : ℂ)‖ : ℂ) = z
        rw [Circle.norm_coe, Complex.ofReal_one, div_one]
    rw [turnChain_simplexChain, ← ContinuousMap.comp_assoc, h, ContinuousMap.id_comp]
    exact (TopCat.sweptAngle_circleLoopSimplex 1).trans (by simp)

/-- The first homology of the punctured plane is `ℤ`: a class is the number of its turns about the
origin, and the unit circle is the generator. -/
theorem exists_puncturedPlane_equiv :
    ∃ φ : (singularChainComplexB ℤ ({0}ᶜ : Set ℂ)).homology 1 ≃ₗ[ℤ] ℤ, φ circleClass = 1 ∧
      ∀ x, turn direction x = 2 * Real.pi * φ x := by
  obtain ⟨k, hk⟩ := exists_turn_hom direction
  obtain ⟨ψ⟩ := nonempty_puncturedPlane_equiv
  have h1 : k circleClass = 1 := by
    have h := (hk circleClass).symm.trans turn_circleClass
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      (h.trans (mul_one _).symm)
  exact ⟨(AddEquiv.ofBijective k (bijective_of_apply_eq_one ψ k h1)).toIntLinearEquiv, h1, hk⟩

/-- The unit circle is the boundary of the unit disc. -/
theorem boundary_discClass :
    (relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
      (discClass ({0}ᶜ : Set ℂ) fun z => z) = circleClass := by
  obtain ⟨φ, -, hφ⟩ := exists_puncturedPlane_equiv
  have h := (turn_boundary_discClass_id.trans turn_circleClass.symm)
  rw [hφ, hφ] at h
  exact φ.injective (by exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h)

end FurtherNotions.SkeinCountTests

end

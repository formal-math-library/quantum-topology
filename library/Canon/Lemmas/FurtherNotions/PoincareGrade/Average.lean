/-
Polynomials of small degree averaged over the quaternion group.
-/
import Canon.Lemmas.FurtherNotions.PoincareGrade.SphereFields

/-!
# Averages over the quaternion group

The sum of a polynomial of degree at most three over the translates of a point by the eight
quaternions `±1, ±i, ±j, ±k` from the left does not depend on the point.  So such a polynomial is
constant if it does not change under these translations.

## Main results

* `FurtherNotions.PoincareGrade.eq_of_forall_leftUnit`: invariant polynomials of small degree.
-/

open Module InstantonFloer.Closed FarTopology.InstantonClosed
open scoped Manifold ContDiff RealInnerProductSpace
open Manifold (RoundThree)

noncomputable section

namespace FurtherNotions.PoincareGrade

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The product with one of the quaternions `1, i, j, k` from the left. -/
def leftUnit (k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ![x, !₂[-x 1, x 0, -x 3, x 2], !₂[-x 2, x 3, x 0, -x 1], !₂[-x 3, -x 2, x 1, x 0]] k

/-- The four products are an orthonormal basis up to the length of the point. -/
theorem sum_inner_leftUnit (η ξ x : EuclideanSpace ℝ (Fin 4)) :
    ∑ k, ⟪η, leftUnit k x⟫ * ⟪ξ, leftUnit k x⟫ = ⟪η, ξ⟫ * ⟪x, x⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  simp [leftUnit]
  ring

/-- The products keep the length. -/
theorem norm_leftUnit (k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : ‖leftUnit k x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases k <;> simp [leftUnit] <;> ring

/-- The product as a map of the three-sphere. -/
def leftPoint (k : Fin 4) (x : RoundThree) : RoundThree :=
  ⟨leftUnit k x.1, by rw [mem_sphere_zero_iff_norm, norm_leftUnit, norm_eq_of_mem_sphere]⟩

variable (P) in
/-- The sum over the eight translates. -/
def translateSum : SphereFields P →ₗ[ℝ] (RoundThree → P) where
  toFun u x := ∑ k, (u (leftPoint k x) + u (-leftPoint k x))
  map_add' u v := funext fun x => by
    simp only [FrameFields.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' c u := funext fun x => by simp [Finset.smul_sum]

variable (P) in
/-- The functions for which that sum is constant. -/
def balanced : Submodule ℝ (SphereFields P) :=
  (LinearMap.range (LinearMap.pi fun _ : RoundThree => LinearMap.id (R := ℝ) (M := P))).comap
    (translateSum P)

/-- Odd functions are balanced. -/
theorem mem_balanced_of_odd {u : SphereFields P} (h : ∀ x, u (-x) = -u x) : u ∈ balanced P :=
  ⟨0, funext fun x => by simp [translateSum, h]⟩

/-- **Polynomials of degree at most three are balanced.** -/
theorem polynomials_four_le : polynomials P 4 ≤ balanced P := by
  refine polynomials_succ_le ?_ fun η => ?_
  · rintro _ ⟨p, rfl⟩
    refine ⟨(8 : ℝ) • p, funext fun x => ?_⟩
    change (8 : ℝ) • p = ∑ _k : Fin 4, (p + p)
    rw [Fin.sum_univ_four]
    module
  change polynomials P 3 ≤ (balanced P).comap (height P η)
  refine polynomials_succ_le ?_ fun ξ => ?_
  · rintro _ ⟨p, rfl⟩
    exact mem_balanced_of_odd fun x => by simp [height_apply]
  change polynomials P 2 ≤ ((balanced P).comap (height P η)).comap (height P ξ)
  refine polynomials_succ_le ?_ fun ζ => ?_
  · rintro _ ⟨p, rfl⟩
    refine ⟨(2 * ⟪η, ξ⟫) • p, funext fun x => ?_⟩
    have h := sum_inner_leftUnit η ξ x.1
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one] at h
    rw [← h]
    simp [translateSum, height_apply, leftPoint, smul_smul, ← add_smul, ← Finset.sum_smul,
      Finset.mul_sum, two_mul]
  change polynomials P 1 ≤ (((balanced P).comap (height P η)).comap (height P ξ)).comap
    (height P ζ)
  refine polynomials_succ_le ?_ fun θ u hu => ?_
  · rintro _ ⟨p, rfl⟩
    exact mem_balanced_of_odd fun x => by simp [height_apply]
  rw [(Submodule.mem_bot ℝ).1 hu, map_zero]
  exact zero_mem _

/-- **An invariant polynomial of degree at most three is constant.** -/
theorem eq_of_forall_leftUnit {u : SphereFields P} (hu : u ∈ polynomials P 4)
    (h : ∀ k x, u (leftPoint k x) = u x ∧ u (-leftPoint k x) = u x) (x y : RoundThree) :
    u x = u y := by
  obtain ⟨c, hc⟩ := polynomials_four_le hu
  have h8 : ∀ z, (8 : ℝ) • u z = c := fun z => by
    rw [show c = translateSum P u z from congrFun hc z]
    simp only [translateSum, LinearMap.coe_mk, AddHom.coe_mk, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    module
  exact smul_right_injective P (by norm_num : (8 : ℝ) ≠ 0) ((h8 x).trans (h8 y).symm)

end FurtherNotions.PoincareGrade

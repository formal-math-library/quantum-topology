/-
The symplectic plane at its closed points.
-/
import Canon.Lemmas.Poisson.PlaneBracket
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# The symplectic plane at its closed points

A polynomial vanishing at a point with both derivatives lies in the square of the maximal ideal,
and the local rings of the plane are regular and normal domains.

## Main results

* `HamiltonianWitness.plane_nondegenerate`: the bracket `{x, y} = 1` is nondegenerate.
* `HamiltonianWitness.plane_localRing`: the local rings of the plane.
-/

noncomputable section

open MvPolynomial

namespace HamiltonianWitness

/-- The first two terms of the expansion at a point. -/
theorem sub_linear_mem (p : Fin 2 → ℂ) (a : PoissonPlane.Plane ℂ) :
    a - C (eval p a) - C (eval p (pderiv 0 a)) * (X 0 - C (p 0)) -
      C (eval p (pderiv 1 a)) * (X 1 - C (p 1)) ∈ vanishingIdeal ℂ {p} ^ 2 := by
  have hm : ∀ i : Fin 2, (X i - C (p i) : PoissonPlane.Plane ℂ) ∈ vanishingIdeal ℂ {p} := fun i ↦
    (mem_vanishingIdeal_singleton_iff p _).2 (by simp)
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add u v hu hv =>
    convert add_mem hu hv using 1
    simp only [map_add]
    ring
  | mul_X u i h =>
    have hu : u - C (eval p u) ∈ vanishingIdeal ℂ {p} :=
      (mem_vanishingIdeal_singleton_iff p _).2 (by simp)
    have h2 := add_mem (Ideal.mul_mem_left _ (C (p i)) h)
      (pow_two (vanishingIdeal ℂ {p}) ▸ Ideal.mul_mem_mul hu (hm i))
    convert h2 using 1
    fin_cases i <;> simp [pderiv_mul, Pi.single_apply] <;> ring

/-- The bracket `{x, y} = 1` is nondegenerate at every maximal ideal. -/
theorem plane_nondegenerate (m : Ideal (PoissonPlane.Plane ℂ)) (hm : m.IsMaximal) :
    ∀ a ∈ m, (∀ b, (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).bracket a b ∈ m) →
      a ∈ m ^ 2 := by
  obtain ⟨p, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
  intro a ha hb
  have h0 : eval p a = 0 := by simpa using (mem_vanishingIdeal_singleton_iff p a).1 ha
  have h1 : eval p (pderiv 0 a) = 0 := by
    simpa [PoissonPlane.planeBracket_apply] using
      (mem_vanishingIdeal_singleton_iff p _).1 (hb (X 1))
  have h2 : eval p (pderiv 1 a) = 0 := by
    simpa [PoissonPlane.planeBracket_apply] using
      (mem_vanishingIdeal_singleton_iff p _).1 (hb (X 0))
  simpa [h0, h1, h2] using sub_linear_mem p a

/-- The local rings of the plane at closed points are regular and normal domains. -/
theorem plane_localRing (m : Ideal (PoissonPlane.Plane ℂ)) [m.IsMaximal] :
    IsDomain (Localization.AtPrime m) ∧ IsIntegrallyClosed (Localization.AtPrime m) ∧
      IsRegularLocalRing (Localization.AtPrime m) := by
  have : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors m)
  exact ⟨this, isIntegrallyClosed_of_isLocalization (R := PoissonPlane.Plane ℂ) _
    m.primeCompl (Ideal.primeCompl_le_nonZeroDivisors m), inferInstance⟩

/-- The origin of the plane is a maximal ideal. -/
theorem origin_isMaximal : (vanishingIdeal ℂ {(0 : Fin 2 → ℂ)}).IsMaximal :=
  isMaximal_iff_eq_vanishingIdeal_singleton.2 ⟨0, rfl⟩

/-- A coordinate is not in the square of the ideal of the origin. -/
theorem X_zero_notMem_sq :
    (X 0 : PoissonPlane.Plane ℂ) ∉ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} ^ 2 := by
  intro h
  rw [pow_two] at h
  have key : ∀ q ∈ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} * vanishingIdeal ℂ {(0 : Fin 2 → ℂ)},
      eval (0 : Fin 2 → ℂ) (pderiv 0 q) = 0 := by
    intro q hq
    induction hq using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      have hu0 : eval (0 : Fin 2 → ℂ) u = 0 := by
        simpa using (mem_vanishingIdeal_singleton_iff _ u).1 hu
      have hv0 : eval (0 : Fin 2 → ℂ) v = 0 := by
        simpa using (mem_vanishingIdeal_singleton_iff _ v).1 hv
      rw [pderiv_mul, map_add, map_mul, map_mul, hu0, hv0, mul_zero, zero_mul, add_zero]
    | add x _ y _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  simpa using key _ h

end HamiltonianWitness

end

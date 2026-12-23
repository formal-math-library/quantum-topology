/-
The energy of maps into the traceless matrices and the official Dirichlet energy.
-/
import Canon.Lemmas.Links2.HalfSpaceDerivative
import Canon.Lemmas.Links2.Proofs.Hyperbolic.FormFlux
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize
import Canon.Published2.AdjointMetric
import Canon.Published2.DirichletEnergy

/-!
# The energy of maps into the traceless matrices

The proof of infinitesimal rigidity takes the energy of maps from hyperbolic 3-space into the
traceless matrices, which it writes as triples.  It is the official Dirichlet energy for the metric
of the adjoint bundle.

## Main results

* `Published2.Links.DirichletEnergy.energy_eq`: the energies agree.
* `Published2.Links.DirichletEnergy.energyInner_eq`: so do the inner products.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity Matrix

namespace Published2.Links.DirichletEnergy

open Published2.Links.FlatForm (toMatrix toMatrix_adVec trace_toMatrix)

/-- The metric of the adjoint bundle for traceless matrices that are written as triples. -/
def tripleMetric (p : UpperHalfSpace) : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) →ₗ[ℝ] ℝ :=
  (AdjointMetric.adjointMetric p).compl₁₂ toMatrix.toLinearMap toMatrix.toLinearMap

/-- The metric is the inner product in the triangular frame. -/
theorem tripleMetric_apply (p : UpperHalfSpace) (v w : Fin 3 → ℂ) :
    tripleMetric p v w = frobInner (frameAd (coords p) v) (frameAd (coords p) w) := by
  set G := (toPointMatrix p).1
  set K := ((toPointMatrix p)⁻¹).1
  have hK : G * K = 1 := congrArg Subtype.val (mul_inv_cancel (toPointMatrix p))
  have hK' : K * G = 1 := congrArg Subtype.val (inv_mul_cancel (toPointMatrix p))
  have hH : HermitianModel.toHermitian p = G * Gᴴ := by
    rw [toPointMatrix_mul_conjTranspose]
    have := Complex.ofReal_ne_zero.2 p.t_pos.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HermitianModel.toHermitian, hermitianMatrix, coords] <;>
      field_simp
  have hH' : (G * Gᴴ)⁻¹ = Kᴴ * K := inv_eq_left_inv (by
    rw [mul_assoc, ← mul_assoc K, hK', one_mul, ← conjTranspose_mul, hK, conjTranspose_one])
  have hc (u : Fin 3 → ℂ) : toMatrix (frameAd (coords p) u) = K * (toMatrix u * G) := by
    rw [frameAd_coords, toMatrix_adVec]
    change K * (toMatrix u * ((toPointMatrix p)⁻¹⁻¹).1) = _
    rw [inv_inv]
  have h : K * (toMatrix v * G) * (K * (toMatrix w * G))ᴴ =
      K * toMatrix v * G * Gᴴ * (toMatrix w)ᴴ * Kᴴ := by
    simp only [conjTranspose_mul, mul_assoc]
  rw [← trace_toMatrix, hc, hc, h, trace_mul_comm]
  change ((HermitianModel.toHermitian p)⁻¹ * toMatrix v * HermitianModel.toHermitian p *
    (toMatrix w)ᴴ).trace.re = _
  rw [hH, hH']
  simp only [mul_assoc]

/-- The inner product of the differentials of two maps is the official one. -/
theorem energyPair_eq (f g : ℂ × ℝ → Fin 3 → ℂ) (p : UpperHalfSpace) :
    energyPair f g (coords p) = Published2.DirichletEnergy.pairing tripleMetric
      (fun q => f (q.z, q.t)) (fun q => g (q.z, q.t)) p := by
  have h (i : Fin 3) : frobInner (frameField f (coords p) i) (frameField g (coords p) i) =
      p.t ^ 2 * tripleMetric p (fderiv ℝ f (p.z, p.t) (tangentBasis i))
        (fderiv ℝ g (p.z, p.t) (tangentBasis i)) := by
    refine (tripleMetric_apply p (fderiv ℝ f (p.z, p.t) (p.t • tangentBasis i))
      (fderiv ℝ g (p.z, p.t) (p.t • tangentBasis i))).symm.trans ?_
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, Fin.sum_univ_three]
  simp only [Published2.DirichletEnergy.pairing, HalfSpaceDerivative.fderiv_extend]
  rfl

/-- **The energies agree**: the energy of a map over a set, in the sense of the proofs, is its
official Dirichlet energy for the metric of the adjoint bundle. -/
theorem energy_eq (S : Set UpperHalfSpace) (f : ℂ × ℝ → Fin 3 → ℂ) :
    energy S f = Published2.DirichletEnergy.energy tripleMetric S fun q => f (q.z, q.t) := by
  simp only [energy, energyPair_eq, Published2.DirichletEnergy.energy]

/-- **The inner products agree**: the pairing of the differentials of two maps over a set, in the
sense of the proofs, is their official Dirichlet inner product for the metric of the adjoint
bundle. -/
theorem energyInner_eq (S : Set UpperHalfSpace) (f g : ℂ × ℝ → Fin 3 → ℂ) :
    energyInner S f g = Published2.DirichletEnergy.energyInner tripleMetric S
      (fun q => f (q.z, q.t)) fun q => g (q.z, q.t) := by
  simp only [energyInner, energyPair_eq, Published2.DirichletEnergy.energyInner]

end Published2.Links.DirichletEnergy

end

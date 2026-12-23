/-
Holomorphic homomorphisms between flat unitary bundles of rank two.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Holomorphic homomorphisms between flat unitary bundles

A holomorphic homomorphism between two flat unitary bundles on a closed quotient of the half-plane
is constant, by the maximum principle.

## Main results

* `FurtherTheory.Faithful.Szego.eq_of_equivariant`.
-/

open Complex Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {H : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}

/-- The entries of a matrix as a vector. -/
private def toVector (M : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun x => M x.1 x.2

private theorem norm_toVector (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖toVector M‖ = √(Matrix.trace (star M * M)).re := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [toVector, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.mul_apply, Matrix.star_apply, add_re, ← normSq_eq_norm_sq, star_def,
    ← normSq_eq_conj_mul_self, ofReal_re]
  ring

/-- **A holomorphic homomorphism between flat unitary bundles is constant.** -/
theorem eq_of_equivariant (h : IsProperCocompact ι)
    (hH : ∀ z ∈ upperHalfPlaneSet, ∀ i j, AnalyticAt ℂ (fun z => H z i j) z)
    (heq : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      H (moebius (ι γ) z) = (ρ' γ).1 * H z * star (ρ γ).1) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) : H z = H w := by
  have hd : DifferentiableOn ℂ (fun z => toVector (H z)) upperHalfPlaneSet := fun z hz =>
    (differentiableAt_euclidean.2 fun x =>
    (hH z hz x.1 x.2).differentiableAt).differentiableWithinAt
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖toVector (H (moebius (ι γ) z))‖ = ‖toVector (H z)‖ := fun γ z hz => by
    have h1 : star (ρ' γ).1 * (ρ' γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ' γ).2).1
    have h2 : star (ρ γ).1 * (ρ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
    rw [norm_toVector, norm_toVector, heq γ z hz, star_mul, star_mul, star_star,
      show (ρ γ).1 * (star (H z) * star (ρ' γ).1) * ((ρ' γ).1 * H z * star (ρ γ).1) =
        (ρ γ).1 * (star (H z) * (star (ρ' γ).1 * (ρ' γ).1) * H z * star (ρ γ).1) by
          simp only [mul_assoc], h1, mul_one, Matrix.trace_mul_comm, mul_assoc, h2, mul_one]
  obtain ⟨K, hK, hKU, hKG⟩ := h.2
  obtain ⟨γ₀, hγ₀⟩ := hKG z hz
  obtain ⟨c, hc, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩ (hd.continuousOn.mono hKU).norm
  have hm : IsMaxOn (norm ∘ fun z => toVector (H z)) upperHalfPlaneSet c := fun v hv => by
    obtain ⟨γ, hγ⟩ := hKG v hv
    have := hmax hγ
    simp only [mem_ofPred_eq, hinv γ v hv] at this
    exact this
  have key := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hd (hKU hc) hm
  have h3 := (key hz).trans (key hw).symm
  ext i j
  exact congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (i, j)) h3

end FurtherTheory.Faithful.Szego

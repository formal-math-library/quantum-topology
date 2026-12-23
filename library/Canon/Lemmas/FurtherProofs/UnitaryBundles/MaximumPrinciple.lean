/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The maximum principle for flat unitary bundles

A holomorphic function on the half-plane with values in the matrices is constant if a group with
compact quotient changes its values by unitary matrices.

## Main results

* `UnitaryBundles.eq_of_forall_mem_unitaryGroup`: **the maximum principle**.
-/

open LowDimensionalTopology.TwistedHodge Matrix UpperHalfPlane
open scoped MatrixGroups

namespace UnitaryBundles

variable {κ : Type*} [Fintype κ]

/-- The entries of a matrix as a vector. -/
private def entries (M : Matrix κ κ ℂ) : EuclideanSpace ℂ (κ × κ) :=
  WithLp.toLp 2 fun x => M x.1 x.2

private theorem norm_entries (M : Matrix κ κ ℂ) : ‖entries M‖ = √(star M * M).trace.re := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type_right]
  congr 1
  simp only [entries, Matrix.trace, diag, mul_apply, star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

variable [DecidableEq κ]

private theorem norm_entries_mul {M X Y : Matrix κ κ ℂ} (hX : X ∈ unitaryGroup κ ℂ)
    (hY : Y ∈ unitaryGroup κ ℂ) : ‖entries (X * M * Y)‖ = ‖entries M‖ := by
  have h1 := mem_unitaryGroup_iff'.1 hX
  have h2 := mem_unitaryGroup_iff.1 hY
  rw [norm_entries, norm_entries, star_mul, star_mul,
    show star Y * (star M * star X) * (X * M * Y) = star Y * (star M * (star X * X) * M * Y) by
      simp only [mul_assoc], h1, mul_one, trace_mul_comm, mul_assoc, h2, mul_one]

/-- **The maximum principle.** A holomorphic function with values in the matrices is constant if
generators of a cocompact group change its values by unitary matrices. -/
theorem eq_of_forall_mem_unitaryGroup {Γ : Type*} [Group Γ] {j : Γ →* SL(2, ℝ)}
    (hj : IsProperCocompact j) {f : ℍ → Matrix κ κ ℂ}
    (hf : ∀ a b, DifferentiableOn ℂ ((fun z => f z a b) ∘ ofComplex) upperHalfPlaneSet) {S : Set Γ}
    (hS : Subgroup.closure S = ⊤) (h : ∀ γ ∈ S, ∀ z, ∃ X ∈ unitaryGroup κ ℂ,
      ∃ Y ∈ unitaryGroup κ ℂ, f (j γ • z) = X * f z * Y) (z w : ℍ) : f z = f w := by
  let F : ℂ → EuclideanSpace ℂ (κ × κ) := fun z => entries (f (ofComplex z))
  have hF : DifferentiableOn ℂ F upperHalfPlaneSet :=
    differentiableOn_euclidean.2 fun x => hf x.1 x.2
  have hinv (γ) (z : ℍ) : ‖F (j γ • z : ℍ)‖ = ‖F z‖ := by
    simp only [F, ofComplex_apply]
    induction hS.ge (Subgroup.mem_top γ) using Subgroup.closure_induction generalizing z with
    | mem γ hγ =>
      obtain ⟨X, hX, Y, hY, hXY⟩ := h γ hγ z
      rw [hXY, norm_entries_mul hX hY]
    | one => rw [map_one, one_smul]
    | mul a b _ _ ha hb => rw [map_mul, mul_smul, ha, hb]
    | inv a _ ha => rw [← ha, map_inv, smul_inv_smul]
  obtain ⟨K, hK, hKU, hKG⟩ := hj.2
  obtain ⟨γ₀, hγ₀⟩ := hKG z z.im_pos
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩ (hF.continuousOn.mono hKU).norm
  have hm : IsMaxOn (norm ∘ F) upperHalfPlaneSet b := fun v hv => by
    lift v to ℍ using hv
    obtain ⟨γ, hγ⟩ := hKG v v.im_pos
    rw [moebius_coe] at hγ
    exact (hinv γ v).symm.trans_le (hmax hγ)
  have key := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hF (hKU hb) hm
  have h3 := (key z.im_pos).trans (key w.im_pos).symm
  simp only [F, ofComplex_apply] at h3
  ext i k
  exact congrArg (fun v : EuclideanSpace ℂ (κ × κ) => v (i, k)) h3

end UnitaryBundles

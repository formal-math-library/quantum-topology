import Canon.FockGoncharov.DonaldsonThomas.Proofs.MatrixReturn
import Canon.FockGoncharov.DonaldsonThomas.Proofs.RunExponent

/-!
# Runs that return

A run of mutations that is a relabelling on the positive points returns on the basic tropical
points.

## Main results

* `FurtherTheorems.QuantumDouble.exponent_unique`: functions that agree on the positive points have
  the same exponents at the origin.
* `FurtherTheorems.QuantumDouble.tropicalXRun_single_of_run_eq`: the run of the basic tropical points.
* `FurtherTheorems.QuantumDouble.foldl_matrixMutation_eq_of_run_eq`: runs that agree on the positive
  points lead to the same matrix.
-/

open Cluster MvPolynomial Filter Topology GarsideBaxter.DonaldsonThomas

noncomputable section

namespace FurtherTheorems.QuantumDouble

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A function that is one on the positive points has no exponents. -/
theorem exponent_eq_zero {c : I → ℤ} {f : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}
    (hf : HasExponent c f) (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → f ℝ x = 1) : c = 0 := by
  obtain ⟨q, P, Q, hq, hP, hQ, hval⟩ := hf
  have key : ∀ w : I → ℕ, (∀ j, 0 < w j) → ∑ j, c j * w j = 0 := by
    intro w hw
    have hx : Tendsto (fun (t : ℝ) (j : I) => t ^ w j) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun j => ?_
      simpa [zero_pow (hw j).ne'] using
        ((continuous_pow (w j)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h1 := (hQ.tendsto_aeval hx).div (hP.tendsto_aeval hx) one_ne_zero
    rw [div_one] at h1
    refine eq_zero_of_tendsto_zpow one_pos (h1.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpos : ∀ j, 0 < t ^ w j := fun j => pow_pos ht _
    have hnn : ∀ j, 0 ≤ t ^ w j := fun j => (hpos j).le
    obtain ⟨h2, h3, h4⟩ := hval ℝ (fun j => t ^ w j) (fun j => (hpos j).ne')
      (one_pos.trans_le (hq.one_le_aeval hnn)).ne'
    rw [h _ hpos] at h4
    have h5 : ∏ j, (t ^ w j) ^ c j = t ^ ∑ j, c j * w j := by
      have h6 : ∀ s : Finset I, ∏ j ∈ s, (t ^ w j) ^ c j = t ^ ∑ j ∈ s, c j * w j := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht.ne', mul_comm (c a),
            zpow_mul, zpow_natCast]
      exact h6 _
    rw [h5] at h4
    rw [Pi.div_apply]
    field_simp at h4 ⊢
    linarith
  funext l
  have h1 := key (fun _ => 1) fun _ => one_pos
  have h2 := key (fun j => if j = l then 2 else 1) fun j => by split <;> norm_num
  have h3 : ∀ j, c j * ((if j = l then 2 else 1 : ℕ) : ℤ) =
      c j * ((1 : ℕ) : ℤ) + if j = l then c j else 0 := fun j => by
    split <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib, h1, zero_add,
    Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ l)] at h2
  exact h2

/-- Functions that agree on the positive points have the same exponents. -/
theorem exponent_unique {c d : I → ℤ} {f g : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K}
    (hf : HasExponent c f) (hg : HasExponent d g)
    (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → f ℝ x = g ℝ x ∧ g ℝ x ≠ 0) : c = d := by
  have h1 := exponent_eq_zero (hf.mul hg.inv) fun x hx => by
    rw [(h x hx).1, mul_inv_cancel₀ (h x hx).2]
  rwa [← sub_eq_add_neg, sub_eq_zero] at h1

/-- **A run of mutations that is a relabelling on the positive points returns on the basic tropical
points.** -/
theorem tropicalXRun_single_of_run_eq {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) {ks : List I}
    {π : I → I} (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → ∀ i, xMutationRun ε ks x (π i) = x i) (l i : I) :
    tropicalXRun ε ks (Pi.single l 1) (π i) = if l = i then 1 else 0 := by
  have h1 := exponent_unique (hasExponent_run hε ks (π i)) (HasExponent.coord i) fun x hx =>
    ⟨h x hx i, (hx i).ne'⟩
  exact (congrFun h1 l).trans (Pi.single_apply ..)

/-- A run that returns on the basic tropical points leads back to the matrix. -/
theorem foldl_matrixMutation_eq_of_return {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    {ks : List I} {π : I → I}
    (h : ∀ l i, tropicalXRun ε ks (Pi.single l 1) (π i) = if l = i then 1 else 0) (i j : I) :
    ks.foldl (matrixMutation id) ε (π i) (π j) = ε i j := by
  have h1 : ∀ i, runCoordinates ε ks (π i) = Pi.single i 1 := fun i => funext fun l =>
    (h l i).trans (Pi.single_apply ..).symm
  simp [foldl_matrixMutation_eq_dotProduct hε, h1, Matrix.mulVec_single]

/-- **Runs that agree on the positive points lead to the same matrix.** -/
theorem foldl_matrixMutation_eq_of_run_eq {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    {ks ls : List I} {π σ : I → I}
    (h : ∀ x : I → ℝ, (∀ i, 0 < x i) → xMutationRun ε ks x ∘ π = xMutationRun ε ls x ∘ σ)
    (i j : I) :
    ks.foldl (matrixMutation id) ε (π i) (π j) = ls.foldl (matrixMutation id) ε (σ i) (σ j) := by
  have h1 : ∀ i, runCoordinates ε ks (π i) = runCoordinates ε ls (σ i) := fun i =>
    exponent_unique (hasExponent_run hε ks (π i)) (hasExponent_run hε ls (σ i)) fun x hx =>
      ⟨congrFun (h x hx) i, (xMutationRun_pos ls ε hx _).ne'⟩
  rw [foldl_matrixMutation_eq_dotProduct hε, foldl_matrixMutation_eq_dotProduct hε, h1, h1]

end FurtherTheorems.QuantumDouble

/-
Small vertical pushes of space by the perturbing functions are diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.GenericHeight
import Canon.Lemmas.PlaneIsotopy.Linearize

/-!
# Small pushes along an axis

Cut off, the perturbing functions push space along the last axis; for small coefficients the push
is a diffeomorphism with compact support, with smooth inverse.

## Main result

* `HandleCalculus.Gamma4.exists_smallPush`
-/

noncomputable section

open Set Function
open scoped ContDiff NNReal

namespace HandleCalculus.Gamma4

/-- A perturbing function with one coefficient. -/
theorem perturbation_single (j : Fin 5 → Fin 4) (p : Space) :
    perturbation (Pi.single j 1) p = ∏ k, homCoord p (j k) := by
  rw [perturbation, Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_mul]

/-- The push along the last axis by a cut-off perturbing function. -/
def verticalPush (χ : Space → ℝ) (a : Coeff) (p : Space) : Space :=
  p + (χ p * perturbation a p) • EuclideanSpace.single 2 1

/-- The push is smooth. -/
theorem contDiff_verticalPush {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (a : Coeff) :
    ContDiff ℝ ∞ (verticalPush χ a) :=
  contDiff_id.add ((hχ.mul (contDiff_perturbation.comp (contDiff_const.prodMk contDiff_id))).smul
    contDiff_const)

/-- The push raises the last coordinate by the cut-off perturbing function. -/
theorem verticalPush_apply_two (χ : Space → ℝ) (a : Coeff) (p : Space) :
    verticalPush χ a p 2 = p 2 + χ p * perturbation a p := by
  simp [verticalPush]

/-- Combinations of Lipschitz maps with small coefficients vary little. -/
theorem dist_sum_smul_le {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] {u : ι → X → Space}
    {K : ι → ℝ≥0} (hK : ∀ j, LipschitzWith (K j) (u j)) (a : ι → ℝ) (p q : X) :
    dist (∑ j, a j • u j p) (∑ j, a j • u j q) ≤ ‖a‖ * (↑(∑ j, K j) : ℝ) * dist p q := by
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul (norm_le_pi_norm a j) (by simpa [dist_eq_norm] using (hK j).dist_le_mul p q)
    (norm_nonneg _) (norm_nonneg _)

/-- **Small pushes are diffeomorphisms.** -/
theorem exists_smallPush {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ ε > 0, ∀ a : Coeff, ‖a‖ < ε → ∃ Θi : Space → Space, ContDiff ℝ ∞ Θi ∧
      (∀ p, Θi (verticalPush χ a p) = p) ∧ (∀ p, verticalPush χ a (Θi p) = p) ∧
      ∀ p ∉ tsupport χ, verticalPush χ a p = p ∧ Θi p = p := by
  classical
  let u : Coeff → Space → Space := fun a p =>
    (χ p * perturbation a p) • EuclideanSpace.single 2 1
  have hu : ∀ a, ContDiff ℝ ∞ (u a) := fun a =>
    (hχ.mul (contDiff_perturbation.comp (contDiff_const.prodMk contDiff_id))).smul contDiff_const
  have husupp : ∀ a, HasCompactSupport (u a) := fun a =>
    (hc.mul_right (f' := perturbation a)).smul_right
  choose K hK using fun j : Fin 5 → Fin 4 =>
    (hu (Pi.single j 1)).lipschitzWith_of_hasCompactSupport (husupp _) (by simp)
  set T : ℝ≥0 := ∑ j, K j
  refine ⟨1 / (2 * ((T : ℝ) + 1)), by positivity, fun a ha => ?_⟩
  have hdec : ∀ p, u a p = ∑ j, a j • u (Pi.single j 1) p := fun p => by
    simp only [u, smul_smul, perturbation_single, ← Finset.sum_smul]
    congr 1
    rw [perturbation, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hlip : LipschitzWith (1 / 2) (u a) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [hdec, hdec]
    refine (dist_sum_smul_le hK a p q).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    rw [lt_div_iff₀ (by positivity)] at ha
    have h0 : ((∑ j, K j : ℝ≥0) : ℝ) = T := rfl
    rw [h0]
    push_cast
    nlinarith [norm_nonneg a, T.coe_nonneg]
  have hbij : Bijective (verticalPush χ a) :=
    PlaneIsotopy.bijective_id_add_of_lipschitzWith (by norm_num) hlip
  have hexp : ∀ p q, dist p q ≤ 2 * dist (verticalPush χ a p) (verticalPush χ a q) := fun p q => by
    have h := hlip.dist_le_mul p q
    simp only [dist_eq_norm] at h ⊢
    have e : verticalPush χ a p - verticalPush χ a q = (p - q) + (u a p - u a q) := by
      simp only [verticalPush, u]; abel
    rw [e]
    have h' := norm_sub_le_norm_add (p - q) (u a p - u a q)
    push_cast at h
    linarith
  set e := Equiv.ofBijective _ hbij
  have hsymm : LipschitzWith 2 e.symm := LipschitzWith.of_dist_le_mul fun p q => by
    have := hexp (e.symm p) (e.symm q)
    rw [show verticalPush χ a (e.symm p) = p from e.apply_symm_apply p,
      show verticalPush χ a (e.symm q) = q from e.apply_symm_apply q] at this
    simpa using this
  let H : Space ≃ₜ Space :=
    { toEquiv := e
      continuous_toFun := (contDiff_verticalPush hχ a).continuous
      continuous_invFun := hsymm.continuous }
  choose f' hf' using PlaneIsotopy.exists_equiv_hasFDerivAt_id_add (by norm_num : (1 / 2 : ℝ≥0) < 1)
    hlip ((hu a).differentiable (by simp))
  refine ⟨H.symm, H.contDiff_symm hf' (contDiff_verticalPush hχ a), H.symm_apply_apply,
    H.apply_symm_apply, fun p hp => ?_⟩
  have h1 : verticalPush χ a p = p := by simp [verticalPush, image_eq_zero_of_notMem_tsupport hp]
  exact ⟨h1, H.symm_apply_eq.2 h1.symm⟩

end HandleCalculus.Gamma4

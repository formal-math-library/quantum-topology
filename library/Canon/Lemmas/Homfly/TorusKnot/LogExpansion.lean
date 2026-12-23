/-
The logarithm of the generating function as a sum over words.
-/
import Canon.Lemmas.Checks.Homfly.LogarithmTerms
import Canon.Lemmas.LieSuper.SlTwoTrace.Symmetrized
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The logarithm over ordered words

For `Z = ∑_R W R s_R` with `W ⊥ = 1` there is one family of numbers `A_w`, symmetric in the letters
of the words `w = (w₁, …, w_h)`, with `log Z = ∑_h (1 / h!) ∑_w A_w p_(w₁) ⋯ p_(w_h)`. The connected
amplitude of the word is `w₁ ⋯ w_h A_w`.

## Main results

* `Homfly.TorusKnot.hasSum_log_iff`: a symmetric family has the logarithm as its sum exactly when
  it gives the connected amplitudes.
* `Homfly.TorusKnot.hasSum_log`: the family exists.
-/

noncomputable section

namespace Homfly.TorusKnot

open Finset Equiv
open scoped MvPowerSeries.WithPiTopology Nat

variable {K : Type*} [CommRing K] [Algebra ℚ K] {h : ℕ}

omit [Algebra ℚ K] in
/-- The monomial of a word. -/
theorem prod_X_eq (w : Fin h → ℕ+) :
    (∏ i, MvPowerSeries.X ((w i : ℕ) - 1) : MvPowerSeries ℕ K) =
      MvPowerSeries.monomial (∑ i, Finsupp.single ((w i : ℕ) - 1) 1) 1 := by
  have h1 := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom (σ := ℕ) (R := K))
    (MvPolynomial.monomial_sum_one univ fun i => Finsupp.single ((w i : ℕ) - 1) 1)
  rw [map_prod] at h1
  simpa [MvPolynomial.coe_monomial, MvPowerSeries.X] using h1.symm

/-- Words with the same monomial are rearrangements of each other. -/
theorem exists_perm_of_sum_single_eq {v w : Fin h → ℕ+}
    (hvw : (∑ i, Finsupp.single ((v i : ℕ) - 1) 1 : ℕ →₀ ℕ) =
      ∑ i, Finsupp.single ((w i : ℕ) - 1) 1) :
    ∃ σ : Perm (Fin h), w ∘ σ = v := by
  obtain ⟨σ, hσ⟩ := SlTwoTrace.exists_perm_of_content_eq (f := fun i => (w i : ℕ) - 1)
    (g := fun i => (v i : ℕ) - 1) hvw.symm
  refine ⟨σ, funext fun i => PNat.eq ?_⟩
  have h1 := congrFun hσ i
  have h2 := (w (σ i)).pos
  have h3 := (v i).pos
  simp only [Function.comp_apply] at h1 ⊢
  omega

omit [Algebra ℚ K] in
/-- A symmetric function summed over the words with the monomial of `w`. -/
theorem prod_factorial_smul_sum (G : (Fin h → ℕ+) → K)
    (hG : ∀ w (σ : Perm (Fin h)), G (w ∘ σ) = G w) (w : Fin h → ℕ+) :
    ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k !) •
      ∑ v ∈ univ.image fun σ : Perm (Fin h) => w ∘ σ, G v = h ! • G w := by
  have h1 : ∑ σ : Perm (Fin h), G (w ∘ σ) = h ! • G w := by
    simp [hG, Fintype.card_perm]
  rw [← h1, ← sum_fiberwise_of_maps_to (t := univ.image fun σ : Perm (Fin h) => w ∘ σ)
    (g := fun σ : Perm (Fin h) => w ∘ σ) fun σ _ => mem_image_of_mem _ (mem_univ σ), smul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨σ₀, -, rfl⟩ := mem_image.1 hv
  rw [sum_congr rfl (g := fun _ => G (w ∘ σ₀)) fun σ hσ => by rw [(mem_filter.1 hσ).2], sum_const]
  congr 1
  have h2 := DomMulAct.stabilizer_card' fun i => (w i : ℕ) - 1
  have h3 : (SlTwoTrace.content fun i => (w i : ℕ) - 1).support =
      univ.image fun i => (w i : ℕ) - 1 := by
    ext j
    simp [SlTwoTrace.content_apply, filter_eq_empty_iff]
  change (SlTwoTrace.content fun i => (w i : ℕ) - 1).prod (fun _ k => k !) = _
  rw [Finsupp.prod, h3]
  simp only [SlTwoTrace.content_apply, ← Fintype.card_subtype]
  rw [← h2]
  refine Fintype.card_congr ((Equiv.mulRight σ₀).subtypeEquiv fun σ => ?_)
  rw [Equiv.coe_mulRight, Perm.coe_mul, ← Function.comp_assoc,
    σ₀.surjective.injective_comp_right.eq_iff]
  refine ⟨fun e => funext fun i => PNat.eq ?_, fun e => funext fun i => ?_⟩
  · have h4 := congrFun e i
    have h5 := (w i).pos
    have h6 := (w (σ i)).pos
    simp only [Function.comp_apply] at h4 ⊢
    omega
  · exact congrArg (fun x : ℕ+ => (x : ℕ) - 1) (congrFun e i)

/-- Every monomial is one of a word. -/
theorem exists_sum_single_eq (m : ℕ →₀ ℕ) :
    ∃ (h : ℕ) (w : Fin h → ℕ+), ∑ i, Finsupp.single ((w i : ℕ) - 1) 1 = m := by
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, v, hv⟩ := hf
    obtain ⟨b, w, hw⟩ := hg
    exact ⟨a + b, Fin.append v w, by simp [Fin.sum_univ_add, hv, hw]⟩
  | single j k => exact ⟨k, fun _ => j.succPNat, by simp⟩

/-- The numbers `A_w` from the coefficients of the logarithm. -/
theorem orderedCorrelator_eq_smul_coeff {W : YoungDiagram → K} (hW : W ⊥ = 1) (w : Fin h → ℕ+) :
    orderedCorrelator W w =
      ((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k !) •
        MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
          ((PowerSeries.log K).subst (generatingFunction W - 1)) := by
  have h0 : (generatingFunction W - 1).constantCoeff = 0 := by
    rw [map_sub, ChecksLogarithmTerms.constantCoeff_generatingFunction, hW, map_one, sub_self]
  rw [orderedCorrelator, PowerSeries.coeff_subst (.of_constantCoeff_zero h0),
    finsum_eq_sum_of_support_subset (s := Finset.Icc 1 h)]
  · congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [PowerSeries.coeff_log, if_neg (by have := mem_Icc.1 hk; omega), algebraMap_smul]
  · intro k hk
    rw [Function.mem_support] at hk
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.2 fun e => hk (by simp [e]), not_lt.1 fun hlt => hk ?_⟩
    rw [ChecksLogarithmTerms.coeff_pow_eq_zero hW w hlt, smul_zero]

/-- The sum over the words with one monomial. -/
theorem hasSum_coeff [TopologicalSpace K] (A : (h : ℕ) → (Fin (h + 1) → ℕ+) → K)
    (hA : ∀ h w (σ : Perm (Fin (h + 1))), A h (w ∘ σ) = A h w) (w₀ : Fin (h + 1) → ℕ+) :
    HasSum (fun w : Σ h : ℕ, Fin (h + 1) → ℕ+ =>
      MvPowerSeries.coeff (∑ i, Finsupp.single ((w₀ i : ℕ) - 1) 1)
        ((((w.1 + 1)! : ℚ)⁻¹ • A w.1 w.2) •
          ∏ i, (MvPowerSeries.X ((w.2 i : ℕ) - 1) : MvPowerSeries ℕ K)))
      (((((∑ i, Finsupp.single ((w₀ i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k ! : ℕ)) : ℚ)⁻¹ •
        A h w₀) := by
  classical
  have h1 := prod_factorial_smul_sum (A h) (hA h) w₀
  set m : ℕ →₀ ℕ := ∑ i, Finsupp.single ((w₀ i : ℕ) - 1) 1 with hm
  have hF : ∀ w : Σ h : ℕ, Fin (h + 1) → ℕ+,
      MvPowerSeries.coeff m ((((w.1 + 1)! : ℚ)⁻¹ • A w.1 w.2) •
          ∏ i, (MvPowerSeries.X ((w.2 i : ℕ) - 1) : MvPowerSeries ℕ K)) =
      if m = ∑ i, Finsupp.single ((w.2 i : ℕ) - 1) 1 then ((w.1 + 1)! : ℚ)⁻¹ • A w.1 w.2
        else 0 := by
    intro w
    rw [prod_X_eq, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  simp only [hF]
  have hmem : ∀ w : Σ h : ℕ, Fin (h + 1) → ℕ+, m = ∑ i, Finsupp.single ((w.2 i : ℕ) - 1) 1 ↔
      w ∈ (univ.image fun σ : Perm (Fin (h + 1)) => w₀ ∘ σ).map
        ⟨Sigma.mk h, sigma_mk_injective⟩ := by
    rintro ⟨k, w⟩
    constructor
    · intro e
      have hk : k = h := by
        have h2 := congrArg Finsupp.degree e
        simp [hm] at h2
        omega
      subst hk
      obtain ⟨σ, hσ⟩ := exists_perm_of_sum_single_eq (w := w₀) e.symm
      exact mem_map.2 ⟨w, mem_image.2 ⟨σ, mem_univ σ, hσ⟩, rfl⟩
    · intro e
      obtain ⟨v, hv, hvw⟩ := mem_map.1 e
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hv
      cases hvw
      exact (Equiv.sum_comp σ fun i => Finsupp.single ((w₀ i : ℕ) - 1) 1).symm
  have h2 : HasSum (fun w : Σ h : ℕ, Fin (h + 1) → ℕ+ =>
      if m = ∑ i, Finsupp.single ((w.2 i : ℕ) - 1) 1 then ((w.1 + 1)! : ℚ)⁻¹ • A w.1 w.2
        else 0) _ :=
    hasSum_sum_of_ne_finset_zero fun w hw => if_neg ((hmem w).not.2 hw)
  rw [sum_congr rfl fun w hw => if_pos ((hmem w).2 hw), sum_map] at h2
  simp only [Function.Embedding.coeFn_mk, ← smul_sum] at h2
  convert h2 using 1
  have h3 : (((m.prod fun _ k => k ! : ℕ)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
  have h4 : ((h + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [inv_smul_eq_iff₀ h3, smul_comm, eq_inv_smul_iff₀ h4, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul, h1]

/-- **The symmetric numbers `A_w` of the logarithm are the amplitudes over `w₁ ⋯ w_h`.** -/
theorem hasSum_log_iff [TopologicalSpace K] [DiscreteTopology K] {W : YoungDiagram → K}
    (hW : W ⊥ = 1) (A : (h : ℕ) → (Fin (h + 1) → ℕ+) → K)
    (hA : ∀ h w (σ : Perm (Fin (h + 1))), A h (w ∘ σ) = A h w) :
    HasSum (fun w : Σ h : ℕ, Fin (h + 1) → ℕ+ => (((w.1 + 1)! : ℚ)⁻¹ • A w.1 w.2) •
        ∏ i, (MvPowerSeries.X ((w.2 i : ℕ) - 1) : MvPowerSeries ℕ K))
      ((PowerSeries.log K).subst (generatingFunction W - 1)) ↔
      ∀ (h : ℕ) (w : Fin (h + 1) → ℕ+), connectedCorrelator W w = (∏ i, (w i : ℕ)) • A h w := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  have h1 : ∀ (h : ℕ) (w : Fin (h + 1) → ℕ+), connectedCorrelator W w = (∏ i, (w i : ℕ)) • A h w ↔
      MvPowerSeries.coeff (∑ i, Finsupp.single ((w i : ℕ) - 1) 1)
          ((PowerSeries.log K).subst (generatingFunction W - 1)) =
        ((((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k ! : ℕ)) : ℚ)⁻¹ •
          A h w := by
    intro h w
    have h3 : ((((∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ).prod fun _ k => k ! : ℕ)) : ℚ) ≠
        0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)
    have h4 : ((∏ i, (w i : ℕ) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (w i).ne_zero)
    rw [connectedCorrelator_eq_smul, orderedCorrelator_eq_smul_coeff hW, eq_inv_smul_iff₀ h3,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ]
    exact (IsUnit.mk0 _ h4).smul_left_cancel
  simp only [h1]
  refine ⟨fun H h w => (H _).unique (hasSum_coeff A hA w), fun H m => ?_⟩
  obtain ⟨k, w, rfl⟩ := exists_sum_single_eq m
  cases k with
  | zero =>
    have h2 := (orderedCorrelator_eq_smul_coeff hW w).symm
    simp only [univ_eq_empty, sum_empty, Finsupp.prod_zero_index, one_smul] at h2 ⊢
    rw [h2, orderedCorrelator, Icc_eq_empty (by omega), sum_empty, smul_zero]
    convert hasSum_zero using 2 with v
    rw [prod_X_eq, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial, if_neg, mul_zero]
    intro e
    simpa using congrArg Finsupp.degree e
  | succ k =>
    rw [H]
    exact hasSum_coeff A hA w

/-- **The logarithm is the sum `∑_h (1 / h!) ∑_w A_w p_(w₁) ⋯ p_(w_h)`.** -/
theorem hasSum_log [TopologicalSpace K] [DiscreteTopology K] {W : YoungDiagram → K}
    (hW : W ⊥ = 1) :
    HasSum (fun w : Σ h : ℕ, Fin (h + 1) → ℕ+ => (((w.1 + 1)! : ℚ)⁻¹ • orderedCorrelator W w.2) •
        ∏ i, (MvPowerSeries.X ((w.2 i : ℕ) - 1) : MvPowerSeries ℕ K))
      ((PowerSeries.log K).subst (generatingFunction W - 1)) := by
  refine (hasSum_log_iff hW (fun _ w => orderedCorrelator W w) fun h w σ => ?_).2 fun h w =>
    connectedCorrelator_eq_smul W w
  have h1 : ∑ i, Finsupp.single (((w ∘ σ) i : ℕ) - 1) 1 =
      (∑ i, Finsupp.single ((w i : ℕ) - 1) 1 : ℕ →₀ ℕ) :=
    Equiv.sum_comp σ fun i => Finsupp.single ((w i : ℕ) - 1) 1
  simp only [orderedCorrelator, h1]

end Homfly.TorusKnot

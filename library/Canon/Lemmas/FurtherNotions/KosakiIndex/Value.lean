/-
The index of Kosaki from finite bases.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Existence
import Canon.Lemmas.FurtherNotions.KosakiIndex.QuasiBasis
import Canon.Lemmas.FurtherNotions.KosakiIndex.Unique
import Canon.Lemmas.Subfactor.PimsnerPopa

/-!
# The index of Kosaki from finite bases

If `M` has a finite quasi-basis `b` for `E`, then the inverse of `E` carries `x` to `∑ bᵢ x bᵢ⋆`.
Conversely a finite index gives a finite quasi-basis, for factors of every type.

## Main results

* `FurtherNotions.kosakiIndex.inverseWeight_eq_rowForm`: the inverse in terms of a quasi-basis.
* `FurtherNotions.kosakiIndex_eq_kosakiIndex`: the index of Kosaki is the index from finite bases.
* `FurtherNotions.kosakiIndex_eq_coe_iff_exists_finite_basis`: the same, with the bases written out.
-/

universe u

open scoped InnerProductSpace ENNReal NNReal
open VonNeumannAlgebra

noncomputable section

namespace FurtherNotions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι]

namespace kosakiIndex

/-- The coefficients in a quasi-basis of a combination of a family in `M`. -/
theorem sum_norm_coefficient_sq (hE : Subfactor.IsExpectation N M E) {b : ι → H →L[ℂ] H}
    (hb : Subfactor.IsQuasiBasis M E b) {κ : Type*} [Fintype κ] {c : κ → H →L[ℂ] H}
    (hc : ∀ k, c k ∈ M) (w : κ → H) :
    ∑ i, ‖∑ k, E (star (b i) * c k) (w k)‖ ^ 2 =
      (∑ k, ∑ l, ⟪w k, E (star (c k) * c l) (w l)⟫_ℂ).re := by
  have hbc : ∀ i k, star (b i) * c k ∈ M := fun i k => mul_mem (star_mem (hb.mem i)) (hc k)
  have hcb : ∀ i k, star (c k) * b i ∈ M := fun i k => mul_mem (star_mem (hc k)) (hb.mem i)
  have h1 : ∀ k l, E (star (c k) * c l) =
      ∑ i, star (E (star (b i) * c k)) * E (star (b i) * c l) := fun k l => by
    conv_lhs => rw [← hb.expansion (hc l), Finset.mul_sum]
    rw [hE.map_sum _ fun i _ => mul_mem (star_mem (hc k))
      (mul_mem (hb.mem i) (hE.map_mem' (hbc i l)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hE.map_mul_right (hcb i k) (hE.map_mem (hbc i l)), ← hE.map_star (hbc i k),
      star_mul, star_star]
  have h2 : ∀ i, ‖∑ k, E (star (b i) * c k) (w k)‖ ^ 2 =
      (∑ k, ∑ l, ⟪w k, (star (E (star (b i) * c k)) * E (star (b i) * c l)) (w l)⟫_ℂ).re := by
    intro i
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
    refine congrArg Complex.re (Finset.sum_congr rfl fun k _ => ?_)
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint (E _),
      ContinuousLinearMap.adjoint_inner_right]
  simp only [h1, h2, sum_apply, inner_sum]
  rw [← Complex.re_sum, Finset.sum_comm]
  exact congrArg Complex.re (Finset.sum_congr rfl fun k _ => Finset.sum_comm)

omit [CompleteSpace H] in
/-- The inequality of Cauchy and Schwarz for finite families, solved for a common value. -/
private theorem le_sum_norm_sq {v u : ι → H} {W : ℝ} (h : W ≤ (∑ i, ⟪v i, u i⟫_ℂ).re)
    (hu : ∑ i, ‖u i‖ ^ 2 ≤ W) : W ≤ ∑ i, ‖v i‖ ^ 2 := by
  have hW : 0 ≤ W := (Finset.sum_nonneg fun i _ => sq_nonneg _).trans hu
  have h1 : W ≤ ∑ i, ‖v i‖ * ‖u i‖ := h.trans ((Complex.re_le_norm _).trans
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _)))
  rcases hW.eq_or_lt with h0 | h0
  · exact h0 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    calc W * W = W ^ 2 := (sq W).symm
      _ ≤ (∑ i, ‖v i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ hW h1 2
      _ ≤ (∑ i, ‖v i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ i, ‖v i‖ ^ 2) * W :=
        mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- A quasi-basis is a contractive row. -/
theorem isContractiveRow_of_isQuasiBasis (hE : Subfactor.IsExpectation N M E)
    {b : ι → H →L[ℂ] H} (hb : Subfactor.IsQuasiBasis M E b) : IsContractiveRow M E b where
  mem := hb.mem
  le v := le_sum_norm_sq (u := fun i => ∑ k, E (star (b i) * b k) (v k))
    (by simp only [inner_sum]; rfl)
    (sum_norm_coefficient_sq hE hb hb.mem v).le

/-- **The inverse in terms of a quasi-basis** is `x ↦ ∑ bᵢ x bᵢ⋆`. -/
theorem inverseWeight_eq_rowForm (hE : Subfactor.IsExpectation N M E)
    {b : ι → H →L[ℂ] H} (hb : Subfactor.IsQuasiBasis M E b) {x : H →L[ℂ] H}
    (hxN : x ∈ N.commutant) (hx : 0 ≤ x) (ζ : H) :
    inverseWeight M E x ζ = ENNReal.ofReal (rowForm b x ζ) := by
  refine le_antisymm (iSup_le fun ⟨n, c, hc⟩ => ENNReal.ofReal_le_ofReal ?_)
    ((isContractiveRow_of_isQuasiBasis hE hb).ofReal_rowForm_le x ζ)
  set s := CFC.sqrt x
  have hs : star s = s := (CFC.sqrt_nonneg x).isSelfAdjoint
  have hsN : s ∈ N.commutant := sqrt_mem _ hxN
  have hss : star s * s = x := by rw [hs]; exact CFC.sqrt_mul_sqrt_self x hx
  rw [← hss, rowForm_star_mul_self, rowForm_star_mul_self]
  set w : Fin n → H := fun k => s (star (c k) ζ) with hw
  refine le_sum_norm_sq (u := fun i => ∑ k, E (star (b i) * c k) (w k)) (le_of_eq ?_)
    ((sum_norm_coefficient_sq hE hb hc.mem w).trans_le (hc.le w))
  have hadj : ∀ (A : H →L[ℂ] H) (x y : H), ⟪s (star A x), y⟫_ℂ = ⟪x, A (s y)⟫_ℂ := fun A x y => by
    rw [← A.adjoint_inner_left, ← s.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, hs]
  have h1 : ∀ i k, ⟪s (star (b i) ζ), E (star (b i) * c k) (w k)⟫_ℂ =
      ⟪ζ, (b i * E (star (b i) * c k)) (s (w k))⟫_ℂ := fun i k => by
    rw [hadj, mul_apply_eq_comp]
    exact congrArg (fun A : H →L[ℂ] H => ⟪ζ, b i (A (w k))⟫_ℂ) (mem_commutant_iff.1 hsN _
      (hE.map_mem (mul_mem (star_mem (hb.mem i)) (hc.mem k)))).symm
  have h3 : ∀ k, ∑ i, ⟪ζ, (b i * E (star (b i) * c k)) (s (w k))⟫_ℂ = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [← inner_sum, ← sum_apply, hb.expansion (hc.mem k), ← hadj, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (w k)
  simp only [inner_sum, h1]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => h3 k, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- A bounded value at `1` is a constant for the complete inequality. -/
theorem completeInequality_of_inverseWeight_le (hE : Subfactor.IsExpectation N M E) {C : ℝ≥0}
    (h : ∀ ζ, inverseWeight M E 1 ζ ≤ C * ‖ζ‖ₑ ^ 2) : CompleteInequality M E C := by
  intro n x hx v
  set S := ∑ i, x i (v i) with hS
  set F := (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re
  have hF : 0 ≤ F := re_sum_inner_expectation_nonneg hE x hx v
  rcases eq_or_ne S 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg C.coe_nonneg hF
  have hS0 : 0 < ‖S‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set V := ∑ i, ‖v i‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCV : 0 < (C : ℝ) * V + 1 := by positivity
  obtain ⟨b, hb, hbx⟩ := exists_isContractiveRow hE hx (δ := ε / (C * V + 1)) (by positivity)
  have h1 := hbx 1 (one_mem _) S v
  have h2 : ∑ j, ‖star (1 : H →L[ℂ] H) (star (b j) S)‖ ^ 2 ≤ C * ‖S‖ ^ 2 := by
    have h3 := (hb.ofReal_rowForm_le 1 S).trans (h S)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have h4 := rowForm_star_mul_self b 1 S
    rw [star_one, one_mul] at h4
    rwa [star_one, ← h4]
  have h3 : ‖∑ i, ⟪S, x i ((1 : H →L[ℂ] H) (v i))⟫_ℂ‖ = ‖S‖ ^ 2 := by
    simp only [one_apply_eq_self]
    rw [← inner_sum, ← hS, inner_self_eq_norm_sq_to_K, norm_pow]
    simp
  rw [h3] at h1
  have h4 : 0 ≤ F + ε / (C * V + 1) * V := by positivity
  have h5 : ‖S‖ ^ 2 ≤ C * (F + ε / (C * V + 1) * V) := by
    refine le_of_mul_le_mul_right ?_ hS0
    nlinarith [mul_le_mul_of_nonneg_right h2 h4]
  refine h5.trans ?_
  have h6 : C * (ε / (C * V + 1) * V) ≤ ε := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ hCV]
    nlinarith
  linarith

/-- The value at `1` of the inverse for a quasi-basis with a scalar sum. -/
theorem inverseWeight_one_eq (hE : Subfactor.IsExpectation N M E) {b : ι → H →L[ℂ] H}
    (hb : Subfactor.IsQuasiBasis M E b) {r : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (ζ : H) :
    inverseWeight M E 1 ζ = r * ‖ζ‖ₑ ^ 2 := by
  have h1 : rowForm b 1 ζ = r * ‖ζ‖ ^ 2 := by
    have h2 : ∀ i, (1 : H →L[ℂ] H).reApplyInnerSelf (star (b i) ζ) =
        RCLike.re ⟪ζ, (b i * star (b i)) ζ⟫_ℂ := fun i => by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply, one_apply_eq_self, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [rowForm, Finset.sum_congr rfl fun i _ => h2 i, ← map_sum, ← inner_sum, ← sum_apply, hr,
      smul_apply, one_apply_eq_self, inner_smul_right, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact Complex.re_ofReal_mul _ _
  rw [inverseWeight_eq_rowForm hE hb (one_mem _) zero_le_one, h1, ENNReal.ofReal_mul r.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The sum of a quasi-basis of a factor is a scalar. -/
theorem exists_sum_mul_star_eq_smul [Nontrivial H] (hM : M.IsFactorB)
    (hE : Subfactor.IsExpectation N M E) {b : ι → H →L[ℂ] H}
    (hb : Subfactor.IsQuasiBasis M E b) :
    ∃ r : ℝ≥0, ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  obtain ⟨c, hc⟩ := hM _ (sum_mem fun i _ => mul_mem (hb.mem i) (star_mem (hb.mem i)))
    (mem_commutant_iff.2 fun x hx => hb.sum_mul_star_comm hE hx)
  obtain ⟨r, rfl⟩ := Subfactor.exists_nnreal_of_smul_one_nonneg
    (hc ▸ Finset.sum_nonneg fun i _ => mul_star_self_nonneg (b i))
  exact ⟨r, hc⟩

end kosakiIndex

open kosakiIndex

/-- The index is at least `1`. -/
theorem one_le_kosakiIndex (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    1 ≤ kosakiIndex N M E := by
  refine le_sInf fun r ⟨_, _, _, T, hT, hr⟩ => ?_
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : H)
  have h1 := vectorWeight_le_inverseWeight (M := M) hT.1 1 ζ
  rw [← hT.eq_inverseWeight (one_mem _) zero_le_one, hr, vectorWeight_one] at h1
  refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 (enorm_ne_zero.2 hζ)) (by simp)).1 ?_
  rwa [one_mul]

/-- The index from a quasi-basis with a scalar sum. -/
theorem kosakiIndex_eq_of_isQuasiBasis [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : Subfactor.IsExpectation N M E) (hn : Subfactor.IsNormalOn M E)
    (hf : Subfactor.IsFaithfulOn M E) {b : ι → H →L[ℂ] H} (hb : Subfactor.IsQuasiBasis M E b)
    {r : ℝ≥0} (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) :
    kosakiIndex N M E = r := by
  refine le_antisymm (sInf_le ⟨inferInstance, hN, hM, _, isInverseWeight_inverseWeight hE hn hf,
    inverseWeight_one_eq hE hb hr⟩) (le_sInf fun s ⟨_, _, _, T, hT, hs⟩ => ?_)
  obtain ⟨ζ, hζ⟩ := exists_ne (0 : H)
  have h1 := (inverseWeight_one_eq hE hb hr ζ).symm.trans
    (hT.eq_inverseWeight (one_mem _) zero_le_one ▸ hs ζ)
  exact ((ENNReal.mul_left_inj (pow_ne_zero 2 (enorm_ne_zero.2 hζ)) (by simp)).1 h1).le

/-- A finite index gives a finite quasi-basis, for factors of every type. -/
theorem exists_isQuasiBasis_of_kosakiIndex_ne_top (h : kosakiIndex N M E ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), Subfactor.IsQuasiBasis M E b := by
  simp only [kosakiIndex, ne_eq, sInf_eq_top, not_forall] at h
  obtain ⟨r, ⟨-, hN, -, T, hT, hr⟩, hr0⟩ := h
  lift r to ℝ≥0 using hr0
  exact exists_isQuasiBasis hN hT.1 hT.2.1 (completeInequality_of_inverseWeight_le (C := r) hT.1
    fun ζ => by rw [← hT.eq_inverseWeight (one_mem _) zero_le_one, hr])

/-- **The index of Kosaki is the index from finite bases**, for factors of every type. -/
theorem kosakiIndex_eq_kosakiIndex [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : Subfactor.IsExpectation N M E) (hn : Subfactor.IsNormalOn M E)
    (hf : Subfactor.IsFaithfulOn M E) : kosakiIndex N M E = Subfactor.kosakiIndex N M E := by
  rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hN hM hE]
  by_cases h : ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), Subfactor.IsQuasiBasis M E b
  · obtain ⟨n, b, hb⟩ := h
    obtain ⟨r, hr⟩ := exists_sum_mul_star_eq_smul hM hE hb
    rw [Subfactor.quasiBasisIndex_eq hE hb hr, kosakiIndex_eq_of_isQuasiBasis hN hM hE hn hf hb hr]
  · rw [not_ne_iff.1 fun h' => h (exists_isQuasiBasis_of_kosakiIndex_ne_top h')]
    refine (not_ne_iff.1 fun h' => ?_).symm
    obtain ⟨n, b, -, hb, -⟩ := Subfactor.exists_basis_of_quasiBasisIndex_ne_top h'
    exact h ⟨n, b, hb⟩

/-- **Kosaki's index is the sum `∑ bᵢ bᵢ⋆` of a finite basis.** For factors of every type it is the
finite number `r` exactly if `M` has elements `b₁, …, bₙ` with `x = ∑ bᵢ E(bᵢ⋆ x)` for all `x` in
`M` and `∑ bᵢ bᵢ⋆ = r`; it is infinite if there are none. -/
theorem kosakiIndex_eq_coe_iff_exists_finite_basis [Nontrivial H] (hN : N.IsFactorB)
    (hM : M.IsFactorB) (hE : Subfactor.IsExpectation N M E) (hn : Subfactor.IsNormalOn M E)
    (hf : Subfactor.IsFaithfulOn M E) (r : ℝ≥0) :
    kosakiIndex N M E = r ↔ ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), (∀ i, b i ∈ M) ∧
      (∀ x ∈ M, ∑ i, b i * E (star (b i) * x) = x) ∧
        ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) := by
  refine ⟨fun h => ?_, fun ⟨n, b, hb, hx, hr⟩ =>
    kosakiIndex_eq_of_isQuasiBasis hN hM hE hn hf ⟨hb, hx⟩ hr⟩
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_kosakiIndex_ne_top (h ▸ ENNReal.coe_ne_top)
  obtain ⟨s, hs⟩ := exists_sum_mul_star_eq_smul hM hE hb
  have h₁ := (kosakiIndex_eq_of_isQuasiBasis hN hM hE hn hf hb hs).symm.trans h
  exact ⟨n, b, hb.1, hb.2, ENNReal.coe_injective h₁ ▸ hs⟩

end FurtherNotions

end

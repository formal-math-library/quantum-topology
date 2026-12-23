/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.TwistProjection
import Canon.Lemmas.WittenVolume.CharacterDense
import Canon.Lemmas.WittenVolume.IrrepFamily
import Canon.RepresentationTheory.Compact.GroupAlgebra

/-!
# Class functions transforming by the scalars of a twist

Let `q : E → H` be a homomorphism of a compact group with a faithful matrix representation and
`χ` a function on `E`.  A continuous class function `F` on `E` with `F (k e) = χ k F e` on the
kernel of `q` is orthogonal to every irreducible character that is not twisted by `χ`.  If its
Fourier coefficients at the twisted irreducible characters are integers, then only finitely many
of them are nonzero by the inequality of Bessel, and `F` is the resulting combination of
characters, as these span a dense subspace of the continuous class functions.

## Main results

* `KTheory.exists_nat_integral_trace_eq`: the integral of a character is a natural number.
* `KTheory.integral_mul_trace_inv_eq_zero`: orthogonality to the characters that are not twisted.
* `KTheory.exists_sum_trace_eq`: `F` is an integral combination of twisted irreducible
  characters.
-/

open Matrix MeasureTheory WittenVolume
open scoped ComplexConjugate

namespace KTheory

variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [MeasurableSpace E] [BorelSpace E] {q : E →* H} {χ F : E → ℂ}

instance : (compactHaar E).IsHaarMeasure :=
  inferInstanceAs (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts E)).IsHaarMeasure

instance : (compactHaar E).IsMulRightInvariant :=
  ContinuousMap.isMulRightInvariant_of_isHaarMeasure _

/-- The Haar integral on a compact group is invariant under conjugation. -/
theorem integral_conj_eq_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : E → V) (g : E) :
    ∫ e, f (g * e * g⁻¹) ∂compactHaar E = ∫ e, f e ∂compactHaar E := by
  rw [integral_mul_left_eq_self (fun e => f (e * g⁻¹)) g, integral_mul_right_eq_self f g⁻¹]

/-- The integral of a character is a natural number, the rank of the projection onto the fixed
vectors. -/
theorem exists_nat_integral_trace_eq {d : ℕ} (ρ : E →* Matrix (Fin d) (Fin d) ℂ)
    (hρ : Continuous ρ) : ∃ k : ℕ, ∫ e, (ρ e).trace ∂compactHaar E = k := by
  have hint := integrable_entry (compactHaar E) hρ
  set P := matrixAvg (compactHaar E) fun e => ρ e with hP
  have hfix : ∀ g, ρ g * P = P := fun g => by
    ext i j
    rw [hP, ← matrixAvg_const_mul _ _ _ hint, matrixAvg_apply, matrixAvg_apply]
    simp only [← map_mul]
    exact integral_mul_left_eq_self (fun e => ρ e i j) g
  have hidem : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    conv_lhs => arg 1; rw [hP]
    rw [← matrixAvg_mul_const _ _ _ hint]
    ext i j
    simp [hfix]
  have hlin : IsIdempotentElem (Matrix.toLin' P) :=
    show Matrix.toLin' P ∘ₗ Matrix.toLin' P = Matrix.toLin' P by
      rw [← Matrix.toLin'_mul, hidem.eq]
  refine ⟨Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)), ?_⟩
  rw [← trace_matrixAvg _ _ fun i => hint i i, ← hP, ← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ hlin).trace

/-- A continuous class function that transforms by `χ` on the kernel is orthogonal to the
irreducible characters that are not twisted by `χ`. -/
theorem integral_mul_trace_inv_eq_zero (hF : Continuous F)
    (hclass : ∀ g e, F (g * e * g⁻¹) = F e) (htw : ∀ k e, q k = 1 → F (k * e) = χ k * F e)
    {d : ℕ} {θ : E →* Matrix (Fin d) (Fin d) ℂ} (hθ : MatrixIrrep θ)
    (hne : ¬ IsTwisted q χ θ) : ∫ e, F e * (θ e⁻¹).trace ∂compactHaar E = 0 := by
  have hc : Continuous fun e => F e • θ e⁻¹ := hF.smul (hθ.continuous.comp continuous_inv)
  have hint := integrable_entry (compactHaar E) hc
  set A := matrixAvg (compactHaar E) fun e => F e • θ e⁻¹ with hA
  have hcomm : ∀ g, θ g * A = A * θ g := by
    intro g
    ext i j
    rw [hA, ← matrixAvg_const_mul _ _ _ hint, ← matrixAvg_mul_const _ _ _ hint, matrixAvg_apply,
      matrixAvg_apply, ← integral_conj_eq_self (fun e => ((F e • θ e⁻¹) * θ g) i j) g]
    refine integral_congr_ae (.of_forall fun e => ?_)
    have hFe : F (g * (e * g⁻¹)) = F e := by rw [← mul_assoc, hclass]
    simp [hFe, ← map_mul, mul_assoc]
  have hker : ∀ k, q k = 1 → θ k * A = χ k • A := by
    intro k hk
    ext i j
    rw [hA, ← matrixAvg_const_mul _ _ _ hint, Matrix.smul_apply, matrixAvg_apply, matrixAvg_apply,
      smul_eq_mul, ← integral_const_mul,
      ← integral_mul_right_eq_self (fun e => (θ k * (F e • θ e⁻¹)) i j) k]
    refine integral_congr_ae (.of_forall fun e => ?_)
    have hFe : F (e * k) = χ k * F e := by
      rw [← htw k e hk, ← hclass e (k * e), ← mul_assoc e, mul_inv_cancel_right]
    simp [hFe, ← map_mul, mul_assoc]
  have htr : A.trace = ∫ e, F e * (θ e⁻¹).trace ∂compactHaar E := by
    rw [hA, trace_matrixAvg _ _ fun i => hint i i]
    simp [Matrix.trace_smul]
  by_contra h0
  rw [← htr] at h0
  apply hne
  intro k hk
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hθ.pos.ne'
  have hs := hker k hk
  rw [hθ.eq_trace_smul_one hcomm, Matrix.mul_smul, Matrix.mul_one, smul_comm] at hs
  exact smul_right_injective _ (div_ne_zero h0 hd) hs

/-- A continuous class function that transforms by `χ` on the kernel and has integral Fourier
coefficients at the twisted irreducible characters is a finite integral combination of them. -/
theorem exists_sum_trace_eq [T2Space E] {m : Type*} [Fintype m] [DecidableEq m]
    (ι : E →* Matrix m m ℂ) (hι : Continuous ι) (hinj : Function.Injective ι)
    (hF : Continuous F) (hclass : ∀ g e, F (g * e * g⁻¹) = F e)
    (htw : ∀ k e, q k = 1 → F (k * e) = χ k * F e)
    (hint : ∀ (d : ℕ) (θ : E →* Matrix (Fin d) (Fin d) ℂ), MatrixIrrep θ → IsTwisted q χ θ →
      ∃ n : ℤ, ∫ e, F e * (θ e⁻¹).trace ∂compactHaar E = n) :
    ∃ (N : ℕ) (d : Fin N → ℕ) (θ : ∀ i, E →* Matrix (Fin (d i)) (Fin (d i)) ℂ) (a : Fin N → ℤ),
      (∀ i, MatrixIrrep (θ i) ∧ IsTwisted q χ (θ i)) ∧
        ∀ e, F e = ∑ i, (a i : ℂ) * (θ i e).trace := by
  classical
  set μ := compactHaar E
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem E
  have hn : ∀ j, ∃ n : ℤ, ∫ e, F e * (π j e⁻¹).trace ∂μ = n := fun j =>
    if h : IsTwisted q χ (π j) then hint _ _ (hπ.irrep j) h
    else ⟨0, by
      rw [integral_mul_trace_inv_eq_zero hF hclass htw (hπ.irrep j) h, Int.cast_zero]⟩
  choose n hn using hn
  have hI : ∀ {f : E → ℂ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hχc : ∀ j, Continuous fun e => (π j e).trace := fun j =>
    (hπ.irrep j).continuous.matrix_trace
  have hχi : ∀ j, Continuous fun e => (π j e⁻¹).trace := fun j => (hχc j).comp continuous_inv
  have horth : ∀ i j, ∫ e, (π i e).trace * (π j e⁻¹).trace ∂μ = if i = j then 1 else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, (hπ.irrep i).integral_trace_mul_trace_inv μ]
    · rw [if_neg hij]
      exact (hπ.irrep i).integral_trace_mul_trace_inv_eq_zero μ (hπ.irrep j)
        fun M hM hb => hij (hπ.eq_of_areEquivalent i j ⟨M, hM, hb⟩)
  let G : Finset J → E → ℂ := fun s e => F e - ∑ j ∈ s, (n j : ℂ) * (π j e).trace
  have hG : ∀ s, Continuous (G s) := fun s =>
    hF.sub (continuous_finsetSum _ fun j _ => continuous_const.fun_mul (hχc j))
  have hGn : ∀ (s : Finset J) (i : J),
      ∫ e, G s e * (π i e⁻¹).trace ∂μ = if i ∈ s then 0 else (n i : ℂ) := by
    intro s i
    simp only [G, sub_mul, Finset.sum_mul, mul_assoc]
    rw [integral_sub (hI (hF.fun_mul (hχi i)))
      (hI (continuous_finsetSum _ fun j _ => continuous_const.fun_mul ((hχc j).fun_mul (hχi i)))),
      integral_finsetSum _ fun j _ => hI (continuous_const.fun_mul ((hχc j).fun_mul (hχi i)))]
    simp only [integral_const_mul, horth, hn, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split <;> simp
  have hstar : ∀ i e, (π i e⁻¹).trace = conj (π i e).trace := fun i e =>
    trace_inv_eq_star μ (hπ.irrep i).continuous e
  have hconjI : ∀ (s : Finset J) (j : J), ∫ e, (π j e).trace * conj (G s e) ∂μ =
      if j ∈ s then 0 else (n j : ℂ) := by
    intro s j
    have h : ∀ e, (π j e).trace * conj (G s e) = conj (G s e * (π j e⁻¹).trace) := fun e => by
      rw [map_mul, hstar, Complex.conj_conj, mul_comm]
    simp only [h, integral_conj, hGn]
    split <;> simp
  have hbessel : ∀ s : Finset J,
      ((∫ e, ‖G s e‖ ^ 2 ∂μ : ℝ) : ℂ) + ∑ j ∈ s, (n j : ℂ) ^ 2 =
        ((∫ e, ‖F e‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro s
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [Complex.ofReal_pow, ← Complex.mul_conj']
    have h1 : ∀ e, G s e * conj (G s e) =
        F e * conj (G s e) - ∑ j ∈ s, (n j : ℂ) * ((π j e).trace * conj (G s e)) := fun e => by
      simp only [G, sub_mul, Finset.sum_mul, mul_assoc]
    have h2 : ∀ e, F e * conj (G s e) =
        F e * conj (F e) - ∑ j ∈ s, (n j : ℂ) * (F e * (π j e⁻¹).trace) := fun e => by
      simp only [G, map_sub, map_sum, map_mul, map_intCast, hstar, mul_sub, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
    have hc : Continuous fun e => conj (G s e) := Complex.continuous_conj.comp (hG s)
    have hcF : Continuous fun e => conj (F e) := Complex.continuous_conj.comp hF
    simp only [h1]
    rw [integral_sub (hI (hF.fun_mul hc))
      (hI (continuous_finsetSum _ fun j _ => continuous_const.fun_mul ((hχc j).fun_mul hc))),
      integral_finsetSum _ fun j _ => hI (continuous_const.fun_mul ((hχc j).fun_mul hc))]
    rw [Finset.sum_eq_zero (s := s) (f := fun j => ∫ e, _ ∂μ) fun j hj => by
      rw [integral_const_mul, hconjI, if_pos hj, mul_zero]]
    simp only [h2, sub_zero]
    rw [integral_sub (hI (hF.fun_mul hcF))
      (hI (continuous_finsetSum _ fun j _ => continuous_const.fun_mul (hF.fun_mul (hχi j)))),
      integral_finsetSum _ fun j _ => hI (continuous_const.fun_mul (hF.fun_mul (hχi j)))]
    simp only [integral_const_mul, hn, ← sq, sub_add_cancel]
  have hle : ∀ s : Finset J, (∀ j ∈ s, n j ≠ 0) → (s.card : ℝ) ≤ ∫ e, ‖F e‖ ^ 2 ∂μ := by
    intro s hs
    have h := congrArg Complex.re (hbessel s)
    rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, Complex.re_sum] at h
    have hpos : 0 ≤ ∫ e, ‖G s e‖ ^ 2 ∂μ := integral_nonneg fun e => sq_nonneg _
    have hone : ∀ j ∈ s, (1 : ℝ) ≤ ((n j : ℂ) ^ 2).re := fun j hj => by
      rw [← Int.cast_pow, Complex.intCast_re]
      exact_mod_cast (sq_pos_of_ne_zero (hs j hj))
    have := Finset.card_nsmul_le_sum s _ _ hone
    rw [nsmul_one] at this
    linarith
  have hfin : {j | n j ≠ 0}.Finite := by
    by_contra hinf
    obtain ⟨B, hB⟩ := exists_nat_gt (∫ e, ‖F e‖ ^ 2 ∂μ)
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf B
    have := hle s fun j hj => hs hj
    rw [hcard] at this
    linarith
  set S := hfin.toFinset with hSdef
  have hzero : ∀ j, ∫ e, (π j e).trace * conj (G S e) ∂μ = 0 := by
    intro j
    rw [hconjI]
    split_ifs with hj
    · rfl
    · simpa [S] using hj
  have hGclass : ∀ g e, G S (g * e * g⁻¹) = G S e := by
    intro g e
    have : ∀ j, (π j (g * e * g⁻¹)).trace = (π j e).trace := fun j => by
      rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    simp only [G, hclass, this]
  have hGint : Integrable (fun e => ‖G S e‖) μ :=
    (hG S).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcS : Continuous fun e => conj (G S e) := Complex.continuous_conj.comp (hG S)
  let L : C(E, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f => ∫ e, f e * conj (G S e) ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (hI (f.continuous.fun_mul hcS)) (hI (g.continuous.fun_mul hcS))
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
    (∫ e, ‖G S e‖ ∂μ) fun f => by
      rw [mul_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hGint.const_mul _) (.of_forall fun e => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm e) (norm_nonneg _)
  have hL : ∀ f : C(E, ℂ), L f = ∫ e, f e * conj (G S e) ∂μ := fun f => rfl
  have hL0 : L = 0 := by
    refine functional_eq_zero_of_charMap L (fun a f => ?_) (fun k σ hσ => ?_) μ ι hι hinj
    · rw [hL, hL, ← integral_conj_eq_self (fun e => f e * conj (G S e)) a]
      simp only [ContinuousMap.coe_mk, hGclass, μ]
    · obtain ⟨j, hj⟩ := hπ.exists_areEquivalent k σ hσ
      rw [hL]
      simpa only [charMap, ContinuousMap.coe_mk, ← hj.trace_eq] using hzero j
  have hG0 : ∀ e, G S e = 0 := by
    have h := hL ⟨G S, hG S⟩
    simp only [hL0, _root_.zero_apply, ContinuousMap.coe_mk, Complex.mul_conj',
      ← Complex.ofReal_pow, integral_complex_ofReal] at h
    have h' : ∫ e, ‖G S e‖ ^ 2 ∂μ = 0 := by exact_mod_cast h.symm
    have hc : Continuous fun e => ‖G S e‖ ^ 2 := (hG S).norm.pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun e => sq_nonneg _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h'
    intro e
    simpa using congrFun ((hc.ae_eq_iff_eq μ continuous_zero).1 hae) e
  have hS : ∀ j ∈ S, IsTwisted q χ (π j) := fun j hj => by
    by_contra h
    have h0 := hn j
    rw [integral_mul_trace_inv_eq_zero hF hclass htw (hπ.irrep j) h] at h0
    exact (hfin.mem_toFinset.1 hj) (by exact_mod_cast h0.symm)
  refine ⟨S.card, fun i => d (S.equivFin.symm i).1, fun i => π (S.equivFin.symm i).1,
    fun i => n (S.equivFin.symm i).1, fun i => ⟨hπ.irrep _, hS _ (S.equivFin.symm i).2⟩,
    fun e => ?_⟩
  have h := hG0 e
  simp only [G, sub_eq_zero] at h
  rw [h, ← Finset.sum_coe_sort S]
  exact (Equiv.sum_comp S.equivFin.symm fun j => (n j.1 : ℂ) * (π j.1 e).trace).symm

end KTheory

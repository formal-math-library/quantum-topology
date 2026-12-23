/-
The charge of a connection on a four-manifold with ends is the value of its limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge

/-!
# The charge and the limits at the ends

Let a connection of finite energy come close to a bounded form `B` on the ends of a framed
four-manifold.  By Stokes' formula the integral of its charge density is the limit of the integrals
of the Chern-Simons form over far slices, and the terms with the curvature do not contribute to
the limit: what remains is the integral of `⟨B ∧ B ∧ B⟩`.  For `B = u⁻¹ du` this is a degree.

## Main results

* `FurtherProofs.PropertyP.sum_mul_wedgeField`: the three-form `⟨B ∧ B ∧ B⟩` in a turned frame.
* `FurtherProofs.PropertyP.integral_mul_chargeDensity`: the Chern-Simons form.
* `FurtherProofs.PropertyP.integral_chargeDensity_eq`: the charge is the value of the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The triple product of imaginary quaternions under a linear substitution. -/
theorem inner_lie_sum_smul (P : Fin 3 → Fin 4 → ℝ) {b : Fin 3 → ℍ[ℝ]} (hb : ∀ i, (b i).re = 0)
    (j k l : Fin 4) :
    inner ℝ (∑ i, P i j • b i) ⁅∑ i, P i k • b i, ∑ i, P i l • b i⁆ =
      2 * (P 0 j * P 1 k * P 2 l - P 0 j * P 1 l * P 2 k - P 0 k * P 1 j * P 2 l +
        P 0 k * P 1 l * P 2 j + P 0 l * P 1 j * P 2 k - P 0 l * P 1 k * P 2 j) *
      inner ℝ (b 0) (b 1 * b 2) := by
  simp only [Fin.sum_univ_three, Quaternion.inner_def, Ring.lie_def]
  simp [hb]
  ring

/-- **Laplace expansion** of the three-form `⟨B ∧ B ∧ B⟩` on the last three rows of a matrix along
the first row. -/
theorem sum_mul_wedgeField (O : Matrix (Fin 4) (Fin 4) ℝ) {b : Fin 3 → ℍ[ℝ]}
    (hb : ∀ i, (b i).re = 0) :
    ∑ j, O 0 j * wedgeField (fun j => ∑ i : Fin 3, O i.succ j • b i)
        (fun k l => ⁅∑ i : Fin 3, O i.succ k • b i, ∑ i : Fin 3, O i.succ l • b i⁆) j =
      -6 * O.det * inner ℝ (b 0) (b 1 * b 2) := by
  have h := inner_lie_sum_smul (fun i j => O i.succ j) hb
  set B : Fin 4 → ℍ[ℝ] := fun j => ∑ i : Fin 3, O i.succ j • b i
  have h' : ∀ j k l, inner ℝ (B j) ⁅B k, B l⁆ = _ := h
  have e0 : wedgeField B (fun k l => ⁅B k, B l⁆) 0 =
      -(inner ℝ (B 1) ⁅B 2, B 3⁆ + inner ℝ (B 2) ⁅B 3, B 1⁆ + inner ℝ (B 3) ⁅B 1, B 2⁆) := by
    simp only [wedgeField, Fin.cons_zero, Fin.sum_univ_three]
    rfl
  have e1 : wedgeField B (fun k l => ⁅B k, B l⁆) 1 =
      inner ℝ (B 0) ⁅B 2, B 3⁆ - inner ℝ (B 2) ⁅B 0, B 3⁆ + inner ℝ (B 3) ⁅B 0, B 2⁆ := rfl
  have e2 : wedgeField B (fun k l => ⁅B k, B l⁆) 2 =
      inner ℝ (B 0) ⁅B 3, B 1⁆ - inner ℝ (B 3) ⁅B 0, B 1⁆ + inner ℝ (B 1) ⁅B 0, B 3⁆ := rfl
  have e3 : wedgeField B (fun k l => ⁅B k, B l⁆) 3 =
      inner ℝ (B 0) ⁅B 1, B 2⁆ - inner ℝ (B 1) ⁅B 0, B 2⁆ + inner ℝ (B 2) ⁅B 0, B 1⁆ := rfl
  rw [Fin.sum_univ_four, e0, e1, e2, e3, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [h', Matrix.det_fin_three, Matrix.submatrix_apply]
  have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [Fin.isValue, s0, s1, s2, neg_add_rev, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, Fin.succAbove, Fin.castSucc_zero,
    lt_self_iff_false, ↓reduceIte, Fin.castSucc_one, not_lt_zero, Fin.reduceCastSucc, Nat.one_mod,
    pow_one, neg_mul, zero_lt_one, Fin.lt_one_iff, Fin.reduceEq, Nat.reduceMod, even_two,
    Even.neg_pow, one_pow, Fin.reduceLT, Nat.mod_succ]
  ring

section Shells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Ω → ℝ}

/-- Integrable functions have small integrals over far shells. -/
theorem tendsto_setIntegral_shell (hτ : Measurable τ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |f x| ∂μ) atTop (𝓝 0) := by
  set S : ℕ → Set Ω := fun n => {x | τ x ∈ Icc (n : ℝ) (n + 1)}
  have hS : ∀ n, MeasurableSet (S n) := fun n => hτ measurableSet_Icc
  have h1 : Tendsto (fun n => ∫ x, (S n).indicator (fun x => |f x|) x ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (hf.abs.indicator (hS n)).aestronglyMeasurable) hf.abs
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ S n <;> simp [hx]
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [indicator_of_notMem]
      exact fun hx => (hx.1.trans_lt hN).not_ge (by exact_mod_cast hn)
  rw [integral_zero] at h1
  exact h1.congr fun n => integral_indicator (hS n)

/-- Square integrable functions have small integrals over far shells of bounded volume. -/
theorem tendsto_setIntegral_shell_of_memLp (hτ : Measurable τ) {V : ℝ}
    (hV : ∀ n : ℕ, μ {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ ENNReal.ofReal V) {f : Ω → ℝ}
    (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |f x| ∂μ) atTop (𝓝 0) := by
  have hsq := tendsto_setIntegral_shell hτ hf.integrable_sq
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_)
    (g := fun n : ℕ => √(∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)}, |f x ^ 2| ∂μ) * √(max V 0))
    (by simpa using hsq.sqrt.mul_const _)
  have : IsFiniteMeasure (μ.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)}) :=
    isFiniteMeasure_restrict.2 ((hV n).trans_lt ENNReal.ofReal_lt_top).ne
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)})
    (Real.HolderConjugate.two_two) (f := f) (g := fun _ => (1 : ℝ))
    (by simpa using hf.restrict _) (memLp_const 1)
  simp only [norm_one, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    Real.rpow_two, one_pow, mul_one, Real.norm_eq_abs, sq_abs] at hh
  simp only [abs_pow, sq_abs]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg ?_
    (by norm_num)) (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV n)).trans_eq ENNReal.toReal_ofReal'

/-- The field `⟨a ∧ F⟩` is in `Lᵖ` if all pairings are. -/
theorem memLp_wedgeField {a : Fin 4 → Ω → ℍ[ℝ]} {F : Fin 4 → Fin 4 → Ω → ℍ[ℝ]} {p : ℝ≥0∞}
    (h : ∀ i j k, MemLp (fun x => inner ℝ (a i x) (F j k x)) p μ) (l : Fin 4) :
    MemLp (fun x => wedgeField (fun i => a i x) (fun i j => F i j x) l) p μ := by
  refine Fin.cases ?_ (fun l => ?_) l
  · exact (memLp_finsetSum _ fun i _ => h _ _ _).neg
  · exact ((h _ _ _).sub (h _ _ _)).add (h _ _ _)

/-- The transgression field of a form with square integrable curvature, less that of a bounded form
at a distance in `L²` and `L⁴`, has small integrals over far shells. -/
theorem tendsto_setIntegral_shell_wedgeField (hτ : Measurable τ) {V : ℝ}
    (hV : ∀ n : ℕ, μ {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ ENNReal.ofReal V)
    {A B : Fin 4 → Ω → ℍ[ℝ]} {F : Fin 4 → Fin 4 → Ω → ℍ[ℝ]} (hF : ∀ i j, MemLp (F i j) 2 μ)
    {K : ℝ} (hB : ∀ i, AEStronglyMeasurable (B i) μ) (hBK : ∀ i x, ‖B i x‖ ≤ K)
    (h2 : ∀ i, MemLp (fun x => A i x - B i x) 2 μ) (h4 : ∀ i, MemLp (fun x => A i x - B i x) 4 μ)
    (l : Fin 4) :
    (∀ n : ℕ, IntegrableOn (fun x => wedgeField (fun i => A i x)
        (fun i j => (2⁻¹ : ℝ) • F i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l -
          wedgeField (fun i => B i x) (fun i j => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)) l)
      {x | τ x ∈ Icc (n : ℝ) (n + 1)} μ) ∧
    Tendsto (fun n : ℕ => ∫ x in {x | τ x ∈ Icc (n : ℝ) (n + 1)},
      |wedgeField (fun i => A i x) (fun i j => (2⁻¹ : ℝ) • F i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l -
        wedgeField (fun i => B i x) (fun i j => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)) l| ∂μ)
      atTop (𝓝 0) := by
  set a : Fin 4 → Ω → ℍ[ℝ] := fun i x => A i x - B i x
  -- products with bounded functions
  have hl : ∀ {u w : Ω → ℍ[ℝ]} {C : ℝ}, MemLp u 2 μ → AEStronglyMeasurable w μ →
      (∀ x, ‖w x‖ ≤ C) → MemLp (fun x => u x * w x) 2 μ := fun {u w C} hu hw hC =>
    hu.of_le_mul (hu.1.mul hw) (ae_of_all _ fun x => by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hr : ∀ {u w : Ω → ℍ[ℝ]} {C : ℝ}, MemLp u 2 μ → AEStronglyMeasurable w μ →
      (∀ x, ‖w x‖ ≤ C) → MemLp (fun x => w x * u x) 2 μ := fun {u w C} hu hw hC =>
    hu.of_le_mul (hw.mul hu.1) (ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have hi : ∀ {u w : Ω → ℍ[ℝ]} {C : ℝ}, MemLp u 2 μ → AEStronglyMeasurable w μ →
      (∀ x, ‖w x‖ ≤ C) → MemLp (fun x => inner ℝ (u x) (w x)) 2 μ := fun {u w C} hu hw hC =>
    hu.of_le_mul (hu.1.inner hw) (ae_of_all _ fun x => by
      rw [mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)))
  set R : Fin 4 → Fin 4 → Ω → ℍ[ℝ] := fun i j x => (2⁻¹ : ℝ) • F i j x -
    (6⁻¹ : ℝ) • (⁅a i x, B j x⁆ + ⁅B i x, a j x⁆ + ⁅a i x, a j x⁆)
  set G : Fin 4 → Fin 4 → Ω → ℍ[ℝ] := fun i j x => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)
  have hR : ∀ i j, MemLp (R i j) 2 μ := fun i j => by
    have h1 : MemLp (fun x => ⁅a i x, B j x⁆) 2 μ :=
      (hl (h2 i) (hB j) (hBK j)).sub (hr (h2 i) (hB j) (hBK j))
    have h3 : MemLp (fun x => ⁅B i x, a j x⁆) 2 μ :=
      (hr (h2 j) (hB i) (hBK i)).sub (hl (h2 j) (hB i) (hBK i))
    have h5 : MemLp (fun x => ⁅a i x, a j x⁆) 2 μ :=
      (memLp_mul_of_memLp_four (h4 i) (h4 j)).sub (memLp_mul_of_memLp_four (h4 j) (h4 i))
    exact ((hF i j).const_smul (2⁻¹ : ℝ)).sub (((h1.add h3).add h5).const_smul (6⁻¹ : ℝ))
  have hGm : ∀ i j, AEStronglyMeasurable (G i j) μ := fun i j =>
    ((((hB i).mul (hB j)).sub ((hB j).mul (hB i))).const_smul (6⁻¹ : ℝ)).neg
  have hGK : ∀ i j x, ‖G i j x‖ ≤ K * K := fun i j x => by
    have hK : ∀ i j, ‖B i x * B j x‖ ≤ K * K := fun i j => by
      rw [norm_mul]
      exact mul_le_mul (hBK i x) (hBK j x) (norm_nonneg _) ((norm_nonneg _).trans (hBK i x))
    have h1 : ‖⁅B i x, B j x⁆‖ ≤ K * K + K * K :=
      (norm_sub_le _ _).trans (add_le_add (hK _ _) (hK _ _))
    have h0 : 0 ≤ K * K := mul_self_nonneg K
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hsum : ∀ x, wedgeField (fun i => A i x)
      (fun i j => (2⁻¹ : ℝ) • F i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l -
        wedgeField (fun i => B i x) (fun i j => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)) l =
      wedgeField (fun i => a i x) (fun i j => R i j x) l +
        (wedgeField (fun i => a i x) (fun i j => G i j x) l +
          wedgeField (fun i => B i x) (fun i j => R i j x) l) := fun x => by
    have h1 : (fun i => A i x) = fun i => a i x + B i x := funext fun i => (sub_add_cancel _ _).symm
    have h3 : (fun i j => (2⁻¹ : ℝ) • F i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) =
        fun i j => (1 : ℝ) • R i j x + (1 : ℝ) • G i j x := funext fun i => funext fun j => by
      simp only [R, G, a, Ring.lie_def, sub_mul, mul_sub]
      module
    rw [h3, h1, wedgeField_add_left, wedgeField_add_smul, wedgeField_add_smul]
    ring
  have hf1 := tendsto_setIntegral_shell hτ (integrable_wedgeField h2 hR l)
  have hm : MemLp (fun x => wedgeField (fun i => a i x) (fun i j => G i j x) l +
      wedgeField (fun i => B i x) (fun i j => R i j x) l) 2 μ :=
    (memLp_wedgeField (fun i j k => hi (h2 i) (hGm j k) (hGK j k)) l).add
      (memLp_wedgeField (fun i j k => by
        simpa only [real_inner_comm] using hi (hR j k) (hB i) (hBK i)) l)
  have hf2 := tendsto_setIntegral_shell_of_memLp hτ hV hm
  simp only [hsum]
  have hfin : ∀ n : ℕ, IsFiniteMeasure (μ.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)}) := fun n =>
    isFiniteMeasure_restrict.2 ((hV n).trans_lt ENNReal.ofReal_lt_top).ne
  have hg1 := fun n : ℕ =>
    (integrable_wedgeField h2 hR l).integrableOn (s := {x | τ x ∈ Icc (n : ℝ) (n + 1)})
  have hg2 := fun n : ℕ =>
    (hm.restrict {x | τ x ∈ Icc (n : ℝ) (n + 1)}).integrable (by norm_num)
  refine ⟨fun n => (hg1 n).add (hg2 n), squeeze_zero
    (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_)
    (by simpa only [add_zero] using hf1.add hf2)⟩
  exact (integral_mono ((hg1 n).add (hg2 n)).abs ((hg1 n).abs.add (hg2 n).abs)
    fun x => abs_add_le _ _).trans_eq (integral_add (hg1 n).abs (hg2 n).abs)

end Shells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]} {τ : M → ℝ}

/-- **The Chern-Simons form**: the integral of the charge density with a cut-off as an integral with
the derivatives of the cut-off. -/
theorem integral_mul_chargeDensity {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hc : HasCompactSupport ψ) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) :
    Integrable (fun x => ∑ l, frameDeriv e l ψ x * wedgeField (fun i => A i x)
      (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l)
      (frameVolume e) ∧
    ∫ x, ψ x * chargeDensity he A x ∂frameVolume e =
      -∫ x, ∑ l, frameDeriv e l ψ x * wedgeField (fun i => A i x)
        (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l
        ∂frameVolume e := by
  have h0 : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ((0 : Fin 4 → M → ℍ[ℝ]) i) := fun i => contMDiff_const
  have hd0 : ∀ x, chargeDensity he (0 : Fin 4 → M → ℍ[ℝ]) x = 0 := fun x => by
    simp [chargeDensity, curvature_zero he]
  have hT : ∀ l, transgression he 0 A l = fun x => wedgeField (fun i => A i x)
      (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l := fun l =>
    funext fun x => by simp [transgression, curvature_zero he]
  have hs := fun x => chargeDensity_sub he h0 (fun _ _ => rfl) hA hA0 x
  simp only [hd0, sub_zero, hT] at hs
  have h := integral_sum_frameDeriv_mul_eq_neg he (c := fun x l => transgression he 0 A l x)
    (fun l => (contMDiff_transgression he h0 hA l).of_le (by simp)) hψ hc
  simp only [hT] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun x => congrArg _ (hs x))

/-- The integral of the charge density before a shell as an integral over the shell. -/
theorem integral_step_mul_chargeDensity (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) (r : ℝ) :
    Integrable (fun x => deriv (stepCutoff r) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => A i x)
        (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l)
      (frameVolume e) ∧
    ∫ x, stepCutoff r (τ x) * chargeDensity he A x ∂frameVolume e =
      -∫ x, deriv (stepCutoff r) (τ x) * ∑ l, frameDeriv e l τ x *
        wedgeField (fun i => A i x)
          (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l
        ∂frameVolume e := by
  have h := integral_mul_chargeDensity he (hτ.isBoundedCutoff_step r).contMDiff
    (hτ.hasCompactSupport_comp (r := r + 1) fun t ht => stepCutoff_eq_zero ht) hA hA0
  simpa only [hτ.frameDeriv_comp ((contDiff_stepCutoff r).differentiable (by simp)), mul_assoc,
    ← Finset.mul_sum] using h

/-- **The charge is the value of the limit at the ends.**  The connection `A` of finite energy is at
a distance in `L²` and `L⁴` from the bounded form `B` on the ends, and `v` is the value of the
three-form `⟨B ∧ B ∧ B⟩` on the slices. -/
theorem integral_chargeDensity_eq (hτ : IsExhaustion e τ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {V K v : ℝ}
    (hV : ∀ n : ℕ, frameVolume e {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ ENNReal.ofReal V)
    (hB : ∀ i, AEStronglyMeasurable (B i) ((frameVolume e).restrict {x | 1 ≤ τ x}))
    (hBK : ∀ i x, ‖B i x‖ ≤ K)
    (h2 : ∀ i, MemLp (fun x => A i x - B i x) 2 ((frameVolume e).restrict {x | 1 ≤ τ x}))
    (h4 : ∀ i, MemLp (fun x => A i x - B i x) 4 ((frameVolume e).restrict {x | 1 ≤ τ x}))
    (hv : ∀ n : ℕ, 1 ≤ n → ∫ x, deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => B i x) (fun i j => ⁅B i x, B j x⁆) l ∂frameVolume e = 6 * v) :
    ∫ x, chargeDensity he A x ∂frameVolume e = v := by
  have hτm : Measurable τ := hτ.contMDiff.continuous.measurable
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨C, hC⟩ := hτ.exists_bound
  set S : ℕ → Set M := fun n => {x | τ x ∈ Icc (n : ℝ) (n + 1)} with hS
  set f : Fin 4 → M → ℝ := fun l x => wedgeField (fun i => A i x)
    (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l -
      wedgeField (fun i => B i x) (fun i j => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)) l with hf
  have hM := fun l => tendsto_setIntegral_shell_wedgeField hτm
    (fun n => (Measure.restrict_apply_le _ _).trans (hV n))
    (fun i j => (memLp_curvature he hA hE i j).restrict _) hB hBK h2 h4 l
  -- the integral before the shells tends to the whole integral
  have hcd : Integrable (chargeDensity he A) (frameVolume e) := hE.mono'
    (continuous_chargeDensity he hA).aestronglyMeasurable
    (ae_of_all _ fun x => abs_chargeDensity_le he _ x)
  have hl1 : Tendsto (fun n : ℕ => ∫ x, stepCutoff n (τ x) * chargeDensity he A x ∂frameVolume e)
      atTop (𝓝 (∫ x, chargeDensity he A x ∂frameVolume e)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((contDiff_stepCutoff n).continuous.comp hτ.contMDiff.continuous).aestronglyMeasurable.mul
        hcd.aestronglyMeasurable) hcd.norm (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_stepCutoff_le_one _ _)
    · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [stepCutoff_eq_one (by linarith), one_mul]
  refine tendsto_nhds_unique hl1 ?_
  -- and to the value at the ends
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (g := fun n => D * |C| * ∑ l, ∫ x in S n, |f l x| ∂(frameVolume e).restrict {x | 1 ≤ τ x}) ?_
    (by simpa only [Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum _ fun l _ => (hM l).2).const_mul (D * |C|))
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨hGi, hG⟩ := integral_step_mul_chargeDensity he hτ hA hA0 (n : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hSm : MeasurableSet (S n) := hτm measurableSet_Icc
  have hres : ((frameVolume e).restrict {x | 1 ≤ τ x}).restrict (S n) =
      (frameVolume e).restrict (S n) :=
    Measure.restrict_restrict_of_subset fun x hx => hn'.trans hx.1
  have hfi : ∀ l, IntegrableOn (f l) (S n) (frameVolume e) := fun l => by
    have h := (hM l).1 n
    rwa [IntegrableOn, hres] at h
  set Q : M → ℝ := fun x => deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x * f l x with hQ
  have hQ0 : ∀ x ∉ S n, Q x = 0 := fun x hx => by
    rw [hQ]
    simp only [deriv_stepCutoff_eq_zero hx, zero_mul]
  have hQb : ∀ x, ‖Q x‖ ≤ D * |C| * ∑ l, |f l x| := fun x => by
    rw [hQ, norm_mul, mul_assoc, Finset.mul_sum]
    refine mul_le_mul (hD _ _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_))
      (norm_nonneg _) hD0
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x l).trans (le_abs_self C)) (norm_nonneg _)
  have hbi : IntegrableOn (fun x => D * |C| * ∑ l, |f l x|) (S n) (frameVolume e) :=
    (integrable_finsetSum _ fun l _ => (hfi l).abs).const_mul _
  have hQi : Integrable Q (frameVolume e) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (hbi.mono' ?_ (ae_of_all _ hQb)) hQ0
    refine (((contDiff_stepCutoff n).continuous_deriv (by simp)).comp
      hτ.contMDiff.continuous).aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_sum _ fun l _ => ?_)
    exact (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn l))
      hτ.contMDiff).continuous.aestronglyMeasurable.mul (hfi l).aestronglyMeasurable
  have hneg : ∀ x l, wedgeField (fun i => B i x) (fun i j => -((6⁻¹ : ℝ) • ⁅B i x, B j x⁆)) l =
      -6⁻¹ * wedgeField (fun i => B i x) (fun i j => ⁅B i x, B j x⁆) l := fun x l => by
    have h := wedgeField_add_smul (fun i => B i x) (fun i j => ⁅B i x, B j x⁆)
      (fun i j => ⁅B i x, B j x⁆) (-6⁻¹) 0 l
    simpa only [zero_smul, add_zero, zero_mul, neg_smul] using h
  have h1 := integral_sub hGi hQi
  have h3 : ∀ x, deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => A i x)
        (fun i j => (2⁻¹ : ℝ) • curvature he A i j x - (6⁻¹ : ℝ) • ⁅A i x, A j x⁆) l - Q x =
      -6⁻¹ * (deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
        wedgeField (fun i => B i x) (fun i j => ⁅B i x, B j x⁆) l) := fun x => by
    simp only [hQ, hf, hneg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [integral_congr_ae (ae_of_all _ h3), integral_const_mul, hv n hn] at h1
  rw [hG, show ∀ p q : ℝ, -p - q = -(p - ∫ x, Q x ∂frameVolume e) - q - ∫ x, Q x ∂frameVolume e by
    intros; ring, ← h1, show -(-6⁻¹ * (6 * v)) - v - ∫ x, Q x ∂frameVolume e =
    -∫ x, Q x ∂frameVolume e by ring, norm_neg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hQ0]
  refine (norm_integral_le_of_norm_le hbi (ae_of_all _ hQb)).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun l _ => (hfi l).abs, hres]

end FurtherProofs.PropertyP

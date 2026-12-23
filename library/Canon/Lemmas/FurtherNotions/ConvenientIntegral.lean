/-
Integrals of curves in convenient vector spaces.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals of curves in convenient vector spaces

A curve in a convenient vector space that is continuously differentiable under each of the linear
forms has an integral over the unit interval.  It is the limit of Riemann sums, and every linear
form that is bounded on the bounded sets may be taken under the integral.
-/

open Filter Topology Set

namespace FurtherNotions.ConvenientIntegral

/-- The Riemann sums of a Lipschitz function are close to its integral. -/
theorem abs_riemannSum_sub_le {f g : ℝ → ℝ} {K : ℝ} (hg : ∀ t, HasDerivAt g (f t) t)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |f s - f t| ≤ K * |s - t|) (m : ℕ) :
    |(m + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), f (j * (m + 1 : ℝ)⁻¹) - (g 1 - g 0)| ≤
      K * (m + 1 : ℝ)⁻¹ := by
  set h : ℝ := (m + 1 : ℝ)⁻¹ with hh
  have h0 : 0 < h := by positivity
  have hm : (m + 1 : ℝ) * h = 1 := mul_inv_cancel₀ (by positivity)
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hf 0 (by simp) 1 (by simp))
  have hsum : g 1 - g 0 = ∑ j ∈ Finset.range (m + 1), (g ((j + 1 : ℕ) * h) - g (j * h)) := by
    rw [Finset.sum_range_sub fun j : ℕ => g (j * h)]
    push_cast
    rw [hm, zero_mul]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      |h * f (j * h) - (g ((j + 1 : ℕ) * h) - g (j * h))| ≤ K * h * h := fun j hj => by
    have hj1 : (j : ℝ) + 1 ≤ m + 1 := by exact_mod_cast Finset.mem_range.1 hj
    have hle : (j : ℝ) * h ≤ (j + 1 : ℕ) * h := by push_cast; nlinarith
    have hI : Icc ((j : ℝ) * h) ((j + 1 : ℕ) * h) ⊆ Icc 0 1 := fun t ht =>
      ⟨(by positivity : (0 : ℝ) ≤ j * h).trans ht.1, ht.2.trans (by
        rw [← hm]; push_cast; exact mul_le_mul_of_nonneg_right hj1 h0.le)⟩
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc ((j : ℝ) * h) ((j + 1 : ℕ) * h)) (f := fun t => g t - t * f (j * h))
      (f' := fun t => f t - f (j * h)) (C := K * h) (fun t _ => by
        simpa using ((hg t).fun_sub ((hasDerivAt_id' t).mul_const (f (j * h)))).hasDerivWithinAt)
      (fun t ht => (hf t (hI ht) _ (hI (left_mem_Icc.2 hle))).trans
        (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [ht.1], by
          have := ht.2; push_cast at this; linarith⟩) hK))
      (convex_Icc _ _) (left_mem_Icc.2 hle) (right_mem_Icc.2 hle)
    have e : ((j + 1 : ℕ) : ℝ) * h - j * h = h := by push_cast; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_of_pos h0, abs_sub_comm] at key
    refine (congrArg abs ?_).trans_le key
    push_cast
    ring
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linear_combination (K * h) * hm

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] {φ : ι → V → ℝ}

/-- **A curve in a convenient vector space that is continuously differentiable under the linear
forms has an integral**: a vector on which each bounded linear form has the value that the
fundamental theorem of calculus gives. -/
theorem exists_integral (hφ : IsConvenientOn φ univ) {c : ℝ → V}
    (hc : ∀ i, ContDiff ℝ 1 fun t => φ i (c t)) :
    ∃ a : V, ∀ ψ : V →ₗ[ℝ] ℝ,
      (∀ B, IsScalarlyBounded φ B → ∃ C, ∀ b ∈ B, |ψ b| ≤ C) →
      ∀ g : ℝ → ℝ, (∀ t, HasDerivAt g (ψ (c t)) t) → ψ a = g 1 - g 0 := by
  let f (i : ι) : V →ₗ[ℝ] ℝ :=
    { toFun := φ i
      map_add' := fun a b => hφ.map_add i a trivial b trivial
      map_smul' := fun r a => hφ.map_smul i r a trivial }
  have hL (i : ι) : ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |f i (c s) - f i (c t)| ≤ K * |s - t| := by
    obtain ⟨K, hK⟩ := ((hc i).contDiffOn (s := Icc 0 1)).exists_lipschitzOnWith one_ne_zero
      (convex_Icc 0 1) isCompact_Icc
    exact ⟨K, fun s hs t ht => hK.dist_le_mul s hs t ht⟩
  choose K hK using hL
  have hG (i : ι) : ∃ G : ℝ → ℝ, ∀ t, HasDerivAt G (f i (c t)) t :=
    ⟨fun t => ∫ s in (0 : ℝ)..t, f i (c s), fun t =>
      ((hc i).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt⟩
  choose G hG using hG
  let x (m : ℕ) : V := (m + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.range (m + 1), c (j * (m + 1 : ℝ)⁻¹)
  have hx (ψ : V →ₗ[ℝ] ℝ) (m : ℕ) : ψ (x m) =
      (m + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1), ψ (c (j * (m + 1 : ℝ)⁻¹)) := by
    simp [x]
  have hxG (i : ι) (m : ℕ) : |f i (x m) - (G i 1 - G i 0)| ≤ K i * (m + 1 : ℝ)⁻¹ := by
    rw [hx]
    exact abs_riemannSum_sub_le (hG i) (hK i) m
  have hinv : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let B : Set V := {b | ∀ i, |f i b| ≤ K i}
  have hB : IsScalarlyBounded φ B := fun i => ⟨K i, fun b hb => hb i⟩
  obtain ⟨a, -, ha⟩ := hφ.exists_tendsto x (fun j k => (j + 1 : ℝ)⁻¹ + (k + 1 : ℝ)⁻¹) B
    (fun _ => trivial) (subset_univ _) hB
    (by
      rw [← prod_atTop_atTop_eq]
      simpa using (hinv.comp tendsto_fst).add (hinv.comp tendsto_snd))
    fun j k => by
      have h0 : (0 : ℝ) < (j + 1 : ℝ)⁻¹ + (k + 1 : ℝ)⁻¹ := by positivity
      refine ⟨((j + 1 : ℝ)⁻¹ + (k + 1 : ℝ)⁻¹)⁻¹ • (x j - x k), fun i => ?_,
        (smul_inv_smul₀ h0.ne' _).symm⟩
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h0, inv_mul_le_iff₀ h0, map_sub,
        ← sub_sub_sub_cancel_right _ _ (G i 1 - G i 0)]
      refine (abs_sub _ _).trans ((add_le_add (hxG i j) (hxG i k)).trans_eq ?_)
      ring
  have hGa (i : ι) : f i a = G i 1 - G i 0 := tendsto_nhds_unique (ha i)
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (hxG i)
      (by simpa using hinv.const_mul (K i))))
  refine ⟨a, fun ψ hψ g hg => ?_⟩
  obtain ⟨C, hC⟩ := hψ _ hB
  obtain ⟨L, hLψ⟩ := hψ {b | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      b = (s - t)⁻¹ • (c s - c t)} fun i => ⟨|K i|, by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    change |f i _| ≤ _
    rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_inv]
    rcases eq_or_ne s t with rfl | hst
    · simp
    · rw [inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst)), mul_comm]
      exact (hK i s hs t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))⟩
  have h₁ : Tendsto (fun m => ψ (x m)) atTop (𝓝 (g 1 - g 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun m : ℕ => L * (m + 1 : ℝ)⁻¹)
      (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hinv.const_mul L))
    rw [hx]
    refine abs_riemannSum_sub_le hg (fun s hs t ht => ?_) m
    rcases eq_or_ne s t with rfl | hst
    · simp
    · have := hLψ _ ⟨s, hs, t, ht, rfl⟩
      rwa [map_smul, map_sub, smul_eq_mul, abs_mul, abs_inv,
        inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst)), mul_comm] at this
  have h₂ : Tendsto (fun m => ψ (x m)) atTop (𝓝 (ψ a)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (g := fun m : ℕ => C * (m + 1 : ℝ)⁻¹)
      (fun _ => norm_nonneg _) (fun m => ?_) (by simpa using hinv.const_mul C))
    have h0 : (0 : ℝ) < m + 1 := by positivity
    have := hC ((m + 1 : ℝ) • (x m - a)) fun i => by
      rw [map_smul, map_sub, hGa, smul_eq_mul, abs_mul, abs_of_pos h0]
      exact (mul_le_mul_of_nonneg_left (hxG i m) h0.le).trans_eq (by field_simp)
    rw [map_smul, map_sub, smul_eq_mul, abs_mul, abs_of_pos h0] at this
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ h0, mul_comm]
    exact this
  exact tendsto_nhds_unique h₂ h₁

end FurtherNotions.ConvenientIntegral

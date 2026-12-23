/-
The Laplace equation on the product of the line and a torus.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Modes
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.PeriodicCylinder

/-!
# The Laplacian of a cylinder over a torus

On functions of `(t, x)`, periodic in `x` and of mean zero at each time, that decay exponentially
with all derivatives, the Laplacian is bijective: the equation of the mode `n` is
`c'' = 4 π² |n|² c + g`, with a gap for `n ≠ 0`.

## Main definitions

* `GaugeAnalysis.WebIndexValue.axis`, `GaugeAnalysis.WebIndexValue.cylinderLaplace`.
* `GaugeAnalysis.WebIndexValue.HasMeanZero`.

## Main results

* `GaugeAnalysis.WebIndexValue.exists_cylinderLaplace_eq`: the decaying solution.
* `GaugeAnalysis.WebIndexValue.eq_zero_of_cylinderLaplace_eq_zero`: uniqueness.
-/

open MeasureTheory Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.WebIndexValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate vectors: the time and the coordinates of the torus. -/
def axis : Option ι → ℝ × (ι → ℝ)
  | none => (1, 0)
  | some i => (0, Pi.single i 1)

/-- The Laplacian of time and space. -/
def cylinderLaplace (f : ℝ × (ι → ℝ) → E) (p : ℝ × (ι → ℝ)) : E :=
  ∑ a, dirDeriv (axis a) (dirDeriv (axis a) f) p

/-- The length of a mode. -/
def modeLength (n : ι → ℤ) : ℝ := 2 * Real.pi * Real.sqrt (∑ i, (n i : ℝ) ^ 2)

omit [DecidableEq ι] in
/-- A mode other than zero has length at least one. -/
theorem one_le_modeLength {n : ι → ℤ} (hn : n ≠ 0) : 1 ≤ modeLength n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have h1 : (1 : ℝ) ≤ (n i : ℝ) ^ 2 := mod_cast (sq_pos_of_ne_zero hi : 0 < n i ^ 2)
  have h2 : (1 : ℝ) ≤ ∑ j, (n j : ℝ) ^ 2 := h1.trans (Finset.single_le_sum
    (f := fun j => (n j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have h3 : 1 ≤ Real.sqrt (∑ j, (n j : ℝ) ^ 2) := Real.one_le_sqrt.2 h2
  unfold modeLength
  nlinarith [Real.two_le_pi]

omit [DecidableEq ι] in
/-- The squares of the factors of a mode add up to minus the square of its length. -/
theorem sum_factor_sq (n : ι → ℤ) :
    ∑ i, (2 * Real.pi * Complex.I * (n i : ℂ)) ^ 2 = -((modeLength n : ℂ) ^ 2) := by
  rw [show (modeLength n : ℂ) ^ 2 = ((modeLength n ^ 2 : ℝ) : ℂ) by norm_num, modeLength,
    mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [mul_pow, Finset.mul_sum]

omit [DecidableEq ι] in
/-- Two directional derivatives are the second derivative. -/
theorem dirDeriv_dirDeriv {f : ℝ × (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (v : ℝ × (ι → ℝ))
    (p : ℝ × (ι → ℝ)) : dirDeriv v (dirDeriv v f) p = iteratedFDeriv ℝ 2 f p ![v, v] := by
  have hd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  show fderiv ℝ (fun q => fderiv ℝ f q v) p v = _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The second derivatives of a term of the series. -/
theorem cylinderLaplace_term {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (n : ι → ℤ)
    (p : ℝ × (ι → ℝ)) :
    cylinderLaplace (fun q => character n q.2 * c q.1) p =
      character n p.2 * (deriv (deriv c) p.1 - (modeLength n : ℂ) ^ 2 * c p.1) := by
  have hch : ∀ q : ℝ × (ι → ℝ), HasFDerivAt (fun r : ℝ × (ι → ℝ) => character n r.2)
      ((fderiv ℝ (character n) q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))) q := fun q =>
    ((contDiff_character n (k := 1)).differentiable one_ne_zero q.2).hasFDerivAt.comp q
      hasFDerivAt_snd
  have hd : ∀ {e : ℝ → ℂ}, Differentiable ℝ e → ∀ (q : ℝ × (ι → ℝ)) (v : ℝ × (ι → ℝ)),
      dirDeriv v (fun r => character n r.2 * e r.1) q =
        character n q.2 * ((2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (v.2 i : ℂ)) * e q.1 +
          v.1 * deriv e q.1) := by
    intro e he q v
    have h2 : HasFDerivAt (fun r : ℝ × (ι → ℝ) => e r.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv e q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ))) q :=
      (he q.1).hasDerivAt.hasFDerivAt.comp q hasFDerivAt_fst
    rw [dirDeriv, ((hch q).fun_mul h2).fderiv]
    simp [fderiv_character_apply, Complex.real_smul]
    ring
  have hc1 : Differentiable ℝ c := hc.differentiable (by simp)
  have hc2 : Differentiable ℝ (deriv c) := (hc.iterate_deriv 1).differentiable (by simp)
  have hone : dirDeriv ((1 : ℝ), (0 : ι → ℝ)) (fun q => character n q.2 * c q.1) =
      fun q => character n q.2 * deriv c q.1 := funext fun q => by simp [hd hc1]
  have hsp : ∀ i, dirDeriv ((0 : ℝ), Pi.single i (1 : ℝ)) (fun q => character n q.2 * c q.1) =
      fun q : ℝ × (ι → ℝ) => character n q.2 * ((2 * Real.pi * Complex.I * (n i : ℂ)) * c q.1) :=
    fun i => funext fun q => by simp [hd hc1, Pi.single_apply, apply_ite Complex.ofReal]
  rw [cylinderLaplace, Fintype.sum_option]
  simp only [axis, hone, hsp]
  rw [hd hc2, sub_eq_add_neg, ← neg_mul, ← sum_factor_sq, Finset.sum_mul,
    mul_add (character n p.2) (deriv (deriv c) p.1)]
  rw [Finset.mul_sum (a := character n p.2)]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · simp
  · rw [hd (hc1.const_mul _)]
    simp [Pi.single_apply, apply_ite Complex.ofReal]
    left
    ring

omit [DecidableEq ι] in
/-- The derivatives of a term decay with the mode. -/
theorem norm_iteratedFDeriv_term_le {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (n : ι → ℤ) (k : ℕ)
    (p : ℝ × (ι → ℝ)) :
    ‖iteratedFDeriv ℝ k (fun q : ℝ × (ι → ℝ) => character n q.2 * c q.1) p‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (2 * Real.pi * weight n) ^ i * ‖iteratedDeriv (k - i) c p.1‖ := by
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) ((contDiff_character n).comp contDiff_snd)
    (hc.comp contDiff_fst) p (by exact_mod_cast le_top)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp [norm_snd_le]
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simpa using (norm_fst_le q)
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) ?_ (norm_nonneg _) ?_
  · rw [show (character n ∘ Prod.snd : ℝ × (ι → ℝ) → ℂ) =
        character n ∘ ContinuousLinearMap.snd ℝ ℝ (ι → ℝ) from rfl,
      (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).iteratedFDeriv_comp_right (n := ∞)
        (contDiff_character n) p (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hsnd)).trans ?_
    simpa using norm_iteratedFDeriv_character_smul_le i n (1 : ℂ) p.2
  · rw [show (c ∘ Prod.fst : ℝ × (ι → ℝ) → ℂ) = c ∘ ContinuousLinearMap.fst ℝ ℝ (ι → ℝ) from rfl,
      (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).iteratedFDeriv_comp_right (n := ∞)
        hc p (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hfst)
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity [weight_pos n]) _)

/-- A series over the modes whose terms decay, with all weights of the lattice, is decaying and
periodic, has these terms for coefficients, and is differentiated term by term. -/
theorem exists_modeSeries (hδ : 0 ≤ δ) {w : (ι → ℤ) → ℝ → ℂ} (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hwb : ∀ k r, ∃ C, ∀ n t,
      weight n ^ r * ‖iteratedDeriv k (w n) t‖ ≤ C * Real.exp (-δ * |t|)) :
    IsDecaying δ (fun p => ∑' n, character n p.2 * w n p.1) ∧
      IsSlicePeriodic (fun p => ∑' n, character n p.2 * w n p.1) ∧
      (∀ n t, sliceCoeff (fun p => ∑' n, character n p.2 * w n p.1) n t = w n t) ∧
      (∀ p, cylinderLaplace (fun p => ∑' n, character n p.2 * w n p.1) p =
        ∑' n, character n p.2 *
          (deriv (deriv (w n)) p.1 - (modeLength n : ℂ) ^ 2 * w n p.1)) ∧
      ∀ p, dirDeriv (1, 0) (fun p => ∑' n, character n p.2 * w n p.1) p =
        ∑' n, character n p.2 * deriv (w n) p.1 := by
  let g : (ι → ℤ) → ℝ × (ι → ℝ) → ℂ := fun n q => character n q.2 * w n q.1
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n =>
    ((contDiff_character n).comp contDiff_snd).mul ((hw n).comp contDiff_fst)
  have hgb : ∀ k, ∃ v : (ι → ℤ) → ℝ, Summable v ∧
      ∀ n p, ‖iteratedFDeriv ℝ k (g n) p‖ ≤ v n * Real.exp (-δ * |p.1|) := by
    intro k
    choose C hC using fun i : ℕ => hwb i (k + 2 * Fintype.card ι)
    let D : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * Real.pi) ^ i * |C (k - i)|
    refine ⟨fun n => D * (weight n ^ (2 * Fintype.card ι))⁻¹,
      (summable_inv_weight_pow le_rfl).mul_left _, fun n p => ?_⟩
    refine (norm_iteratedFDeriv_term_le (hw n) n k p).trans ?_
    show _ ≤ D * (weight n ^ (2 * Fintype.card ι))⁻¹ * Real.exp (-δ * |p.1|)
    rw [mul_right_comm D, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (weight_pos n) _), Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : weight n ^ i * weight n ^ (2 * Fintype.card ι) ≤
        weight n ^ (k + 2 * Fintype.card ι) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_weight n) (by simp only [Finset.mem_range] at hi; omega)
    have h2 : weight n ^ i * weight n ^ (2 * Fintype.card ι) *
        ‖iteratedDeriv (k - i) (w n) p.1‖ ≤ |C (k - i)| * Real.exp (-δ * |p.1|) :=
      ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (hC (k - i) n p.1)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    calc (k.choose i : ℝ) * (2 * Real.pi * weight n) ^ i *
          ‖iteratedDeriv (k - i) (w n) p.1‖ * weight n ^ (2 * Fintype.card ι)
        = (k.choose i : ℝ) * (2 * Real.pi) ^ i *
          (weight n ^ i * weight n ^ (2 * Fintype.card ι) *
            ‖iteratedDeriv (k - i) (w n) p.1‖) := by ring
      _ ≤ (k.choose i : ℝ) * (2 * Real.pi) ^ i * (|C (k - i)| * Real.exp (-δ * |p.1|)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  obtain ⟨hu, hud⟩ := exists_isDecaying_series hδ hg hgb
  have hker : ∀ t, kerNorm 0 (fun n => w n t) ≠ ⊤ := fun t => by
    obtain ⟨C, hC⟩ := hwb 0 (0 + 2 * Fintype.card ι)
    exact kerNorm_ne_top_of_bound le_rfl fun n => by simpa using hC n t
  refine ⟨hu, fun t x m => tsum_congr fun n => ?_, fun n t => ?_, fun p => ?_, fun p => ?_⟩
  · rw [isPeriodic_character n x m]
  · exact congrFun (coeff_fourierSeries (hker t)) n
  · obtain ⟨v, hv, hvb⟩ := hgb 2
    have hs : Summable fun n => iteratedFDeriv ℝ 2 (g n) p :=
      Summable.of_norm_bounded (hv.mul_right _) fun n => hvb n p
    let app : Option ι → (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × (ι → ℝ)) ℂ →L[ℝ] ℂ) :=
      fun a => ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × (ι → ℝ)) ℂ ![axis a, axis a]
    calc cylinderLaplace (fun q => ∑' n, g n q) p
        = ∑ a, app a (iteratedFDeriv ℝ 2 (fun q => ∑' n, g n q) p) := by
          simp only [cylinderLaplace, dirDeriv_dirDeriv hu.1]
          rfl
      _ = (∑ a, app a) (∑' n, iteratedFDeriv ℝ 2 (g n) p) := by rw [hud, sum_apply]
      _ = _ := by
          rw [(∑ a, app a).map_tsum hs]
          refine tsum_congr fun n => ?_
          rw [sum_apply, ← cylinderLaplace_term (hw n) n p]
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (dirDeriv_dirDeriv (hg n) (axis a) p).symm
  · obtain ⟨v, hv, hvb⟩ := hgb 1
    have hs : Summable fun n => iteratedFDeriv ℝ 1 (g n) p :=
      Summable.of_norm_bounded (hv.mul_right _) fun n => hvb n p
    have hone : ∀ n, iteratedFDeriv ℝ 1 (g n) p ![axis none] =
        character n p.2 * deriv (w n) p.1 := fun n => by
      have h1 := (((contDiff_character n (k := 1)).differentiable one_ne_zero
        p.2).hasFDerivAt.comp p hasFDerivAt_snd).fun_mul
        ((((hw n).differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst)
      rw [iteratedFDeriv_one_apply]
      simp only [Function.comp_def] at h1
      rw [h1.fderiv]
      simp [axis]
    calc dirDeriv (1, 0) (fun q => ∑' n, g n q) p
        = (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ℝ × (ι → ℝ)) ℂ ![axis none])
            (iteratedFDeriv ℝ 1 (fun q => ∑' n, g n q) p) := by
          rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
          rfl
      _ = _ := by
          rw [hud, ContinuousLinearMap.map_tsum _ hs]
          exact tsum_congr hone

omit [DecidableEq ι] in
/-- The bounds of the solutions of the modes, times a constant, give the decay of the series. -/
theorem exists_weight_bound (hδ : 0 ≤ δ) {f : ℝ × (ι → ℝ) → ℂ} (hf : IsDecaying δ f)
    (hp : IsSlicePeriodic f) {w : (ι → ℤ) → ℝ → ℂ} {B : ℝ}
    (h : ∀ n k K, 0 ≤ K →
      (∀ t, ‖iteratedDeriv k (sliceCoeff f n) t‖ ≤ K * Real.exp (-δ * |t|)) →
        ∀ t, ‖iteratedDeriv k (w n) t‖ ≤ B * K * Real.exp (-δ * |t|)) (k r : ℕ) :
    ∃ C, ∀ n t, weight n ^ r * ‖iteratedDeriv k (w n) t‖ ≤ C * Real.exp (-δ * |t|) := by
  have hper : ∀ j, IsSlicePeriodic ((dirDeriv (1, 0))^[j] f) := fun j => by
    induction j with
    | zero => exact hp
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.dirDeriv _
  obtain ⟨C, hC⟩ := exists_sliceCoeff_bound r (hf.iterate_dirDeriv (1, 0) k) (hper k)
  have hC0 : 0 ≤ C := by
    have := (mul_nonneg (pow_nonneg (weight_pos (0 : ι → ℤ)).le r) (norm_nonneg _)).trans (hC 0 0)
    simpa using this
  refine ⟨B * C, fun n t => ?_⟩
  have hw := h n k (C / weight n ^ r) (div_nonneg hC0 (pow_nonneg (weight_pos n).le _)) (fun s => by
    rw [iteratedDeriv_sliceCoeff hδ hf, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos (weight_pos n) _), mul_comm]
    exact hC n s) t
  calc weight n ^ r * ‖iteratedDeriv k (w n) t‖
      ≤ weight n ^ r * (B * (C / weight n ^ r) * Real.exp (-δ * |t|)) :=
        mul_le_mul_of_nonneg_left hw (pow_nonneg (weight_pos n).le _)
    _ = B * C * Real.exp (-δ * |t|) := by field_simp [(pow_pos (weight_pos n) r).ne']

/-- The Laplace equation with a complex right-hand side without zero mode. -/
theorem exists_cylinderLaplace_eq_complex (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    {f : ℝ × (ι → ℝ) → ℂ} (hf : IsDecaying δ f) (hp : IsSlicePeriodic f)
    (h0 : ∀ t, sliceCoeff f 0 t = 0) :
    ∃ u, IsDecaying δ u ∧ IsSlicePeriodic u ∧ (∀ t, sliceCoeff u 0 t = 0) ∧
      ∀ p, cylinderLaplace u p = f p := by
  have hb : ∀ n k, ∃ K, ∀ t, ‖iteratedDeriv k (sliceCoeff f n) t‖ ≤ K * Real.exp (-δ * |t|) :=
    fun n k => by
    obtain ⟨C, hC⟩ := (hf.iterate_dirDeriv (1, 0) k).exists_bound
    exact ⟨C, fun t => by rw [iteratedDeriv_sliceCoeff hδ hf]; exact norm_sliceCoeff_le hC n t⟩
  choose c hc hce hcb using fun (n : ι → ℤ) (hn : n ≠ 0) =>
    exists_secondOrder (one_le_modeLength hn) hδ hδ' (contDiff_sliceCoeff hδ hf n) (hb n)
  let w : (ι → ℤ) → ℝ → ℂ := fun n => if hn : n = 0 then 0 else c n hn
  have hw : ∀ n, ContDiff ℝ ∞ (w n) := fun n => by
    by_cases hn : n = 0
    · simp only [w, dif_pos hn]; exact contDiff_const
    · simp only [w, dif_neg hn]; exact hc n hn
  have hwb := exists_weight_bound hδ hf hp (w := w) (B := 16) fun n k K hK0 hK t => by
    by_cases hn : n = 0
    · rw [show w n = fun _ => (0 : ℂ) by simp [w, hn]; rfl]
      simp only [iteratedDeriv_fun_const_zero, norm_zero]
      positivity
    · simp only [w, dif_neg hn]
      exact hcb n hn k K hK t
  obtain ⟨hu, hup, huc, hul, -⟩ := exists_modeSeries hδ hw hwb
  refine ⟨_, hu, hup, fun t => by simp [huc, w], fun p => ?_⟩
  rw [hul]
  have hsl := contDiff_slice hf p.1
  refine (tsum_congr fun n => congrArg (character n p.2 * ·) ?_).trans
    (tsum_character_smul_coeff (hp p.1) hsl.continuous
      (summable_norm_of_kerNorm (kerNorm_coeff_ne_top 0 (hp p.1) hsl)) p.2)
  by_cases hn : n = 0
  · subst hn
    simp [w, show coeff (fun x => f (p.1, x)) 0 = 0 from h0 p.1]
  · simp only [w, dif_neg hn, hce n hn]
    simp [sliceCoeff]

/-- The coefficients of the Laplacian. -/
theorem sliceCoeff_cylinderLaplace {f : ℝ × (ι → ℝ) → ℂ} (hf : IsDecaying δ f)
    (hp : IsSlicePeriodic f) (n : ι → ℤ) (t : ℝ) :
    sliceCoeff (cylinderLaplace f) n t =
      sliceCoeff (dirDeriv (1, 0) (dirDeriv (1, 0) f)) n t -
        (modeLength n : ℂ) ^ 2 * sliceCoeff f n t := by
  have hcs : ∀ a, IntegrableOn (fun x => dirDeriv (axis a) (dirDeriv (axis a) f) (t, x))
      (unitCube ι) := fun a =>
    integrableOn_unitCube (contDiff_slice ((hf.dirDeriv _).dirDeriv _) t).continuous
  have e2 : ∀ i, sliceCoeff (dirDeriv (axis (some i)) (dirDeriv (axis (some i)) f)) n t =
      (2 * Real.pi * Complex.I * (n i : ℂ)) ^ 2 * sliceCoeff f n t := fun i => by
    simp only [axis]
    rw [sliceCoeff_dirDeriv_snd (hf.dirDeriv _) (hp.dirDeriv _), sliceCoeff_dirDeriv_snd hf hp]
    simp [Pi.single_apply, apply_ite Complex.ofReal]
    ring
  have e : sliceCoeff (cylinderLaplace f) n t =
      ∑ a, sliceCoeff (dirDeriv (axis a) (dirDeriv (axis a) f)) n t := by
    simp only [sliceCoeff, coeff, cylinderLaplace, Finset.smul_sum]
    exact integral_finsetSum _ fun a _ => integrable_character_smul (hcs a) _
  rw [e, Fintype.sum_option, Finset.sum_congr rfl fun i _ => e2 i, ← Finset.sum_mul, sum_factor_sq,
    neg_mul, sub_eq_add_neg]
  rfl

/-- Mean zero at each time. -/
def HasMeanZero (f : ℝ × (ι → ℝ) → ℝ) : Prop := ∀ t, ∫ x in unitCube ι, f (t, x) = 0

omit [DecidableEq ι] in
/-- The zero mode of a real function is its mean. -/
theorem sliceCoeff_ofReal_zero (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) :
    sliceCoeff (fun p => (f p : ℂ)) 0 t = ((∫ x in unitCube ι, f (t, x) : ℝ) : ℂ) := by
  simp [sliceCoeff, coeff, character_zero, integral_complex_ofReal]

/-- The Laplacian commutes with linear maps. -/
theorem cylinderLaplace_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ × (ι → ℝ) → E} (hf : ContDiff ℝ ∞ f) (p : ℝ × (ι → ℝ)) :
    cylinderLaplace (fun q => L (f q)) p = L (cylinderLaplace f p) := by
  have e : ∀ {g : ℝ × (ι → ℝ) → E}, ContDiff ℝ ∞ g → ∀ v,
      dirDeriv v (fun q => L (g q)) = fun q => L (dirDeriv v g q) := fun {g} hg v => funext fun q => by
    simp [dirDeriv, fderiv_fun_comp q L.differentiableAt (hg.differentiable (by simp) q)]
  have hd : ∀ v, ContDiff ℝ ∞ (dirDeriv v f) := fun v =>
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [cylinderLaplace, e hf, e (hd _), map_sum]

/-- The decaying periodic solution of mean zero of the Laplace equation. -/
theorem exists_cylinderLaplace_eq (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {f : ℝ × (ι → ℝ) → ℝ}
    (hf : IsDecaying δ f) (hp : IsSlicePeriodic f) (h0 : HasMeanZero f) :
    ∃ u, IsDecaying δ u ∧ IsSlicePeriodic u ∧ HasMeanZero u ∧
      ∀ p, cylinderLaplace u p = f p := by
  obtain ⟨u, hu, hup, hu0, he⟩ := exists_cylinderLaplace_eq_complex hδ hδ'
    (hf.clm_comp Complex.ofRealCLM) (hp.comp _)
    fun t => (sliceCoeff_ofReal_zero f t).trans (by simp [h0 t])
  refine ⟨fun p => Complex.reCLM (u p), hu.clm_comp _, hup.comp _, fun t => ?_, fun p => ?_⟩
  · have h : ∫ x in unitCube ι, u (t, x) = 0 := by
      simpa [sliceCoeff, coeff, character_zero] using hu0 t
    rw [Complex.reCLM.integral_comp_comm (integrableOn_unitCube (contDiff_slice hu t).continuous), h]
    simp
  · rw [cylinderLaplace_clm_comp _ hu.1, he]
    simp

/-- A decaying periodic solution of mean zero without right-hand side is zero. -/
theorem eq_zero_of_cylinderLaplace_eq_zero (hδ : 0 ≤ δ) {u : ℝ × (ι → ℝ) → ℝ}
    (hu : IsDecaying δ u) (hp : IsSlicePeriodic u) (h0 : HasMeanZero u)
    (h : ∀ p, cylinderLaplace u p = 0) : u = 0 := by
  let f : ℝ × (ι → ℝ) → ℂ := fun p => Complex.ofRealCLM (u p)
  have hf : IsDecaying δ f := hu.clm_comp _
  have hfp : IsSlicePeriodic f := hp.comp _
  have hz : ∀ n t, sliceCoeff f n t = 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact fun t => (sliceCoeff_ofReal_zero u t).trans (by simp [h0 t])
    refine congrFun ?_
    have hd : IsDecaying δ (dirDeriv (1, 0) f) := hf.dirDeriv _
    obtain ⟨A, hA⟩ := hf.exists_bound
    obtain ⟨B, hB⟩ := hd.exists_bound
    have hexp : ∀ {K : ℝ}, (∀ t : ℝ, (0 : ℝ) ≤ K * Real.exp (-δ * |t|)) → ∀ t,
        K * Real.exp (-δ * |t|) ≤ K := fun hK t =>
      mul_le_of_le_one_right (by simpa using hK 0)
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
    refine eq_zero_of_secondOrder (one_le_modeLength hn) (C := max A B)
      (hasDerivAt_sliceCoeff hδ hf n) (fun t => ?_) fun t => ⟨?_, ?_⟩
    · refine (hasDerivAt_sliceCoeff hδ hd n t).congr_deriv ?_
      rw [← sub_eq_zero, ← sliceCoeff_cylinderLaplace hf hfp]
      have e : cylinderLaplace f = fun _ => (0 : ℂ) := funext fun p => by
        rw [show f = fun q => Complex.ofRealCLM (u q) from rfl,
          cylinderLaplace_clm_comp _ hu.1, h, map_zero]
      simp [sliceCoeff, coeff, e]
    · exact (norm_sliceCoeff_le hA n t).trans ((hexp (fun s => (norm_nonneg _).trans
        (hA (s, 0))) t).trans (le_max_left _ _))
    · exact (norm_sliceCoeff_le hB n t).trans ((hexp (fun s => (norm_nonneg _).trans
        (hB (s, 0))) t).trans (le_max_right _ _))
  funext p
  have hsl := contDiff_slice hf p.1
  have hcz : coeff (fun x => f (p.1, x)) = fun _ => 0 := funext fun n => hz n p.1
  have e := tsum_character_smul_coeff (hfp p.1) hsl.continuous
    (by simp [hcz, summable_zero]) p.2
  simp only [hcz, smul_zero, tsum_zero] at e
  simpa [f] using e.symm

end GaugeAnalysis.WebIndexValue

end

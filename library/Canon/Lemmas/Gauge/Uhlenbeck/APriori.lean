/-
The a priori estimate for Coulomb forms with small fourth powers which are pure gauge near the
sides of the cube.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.TorusEnergy
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The a priori estimate in Coulomb gauge

On a loop along which a form is `u⋆ du` with `u` unitary the integral of the form is quadratically
small.  The straight loops in the slab therefore control the mean of a form which is pure gauge
there, so that Poincaré's inequality bounds its whole norm `L²₁` by the derivatives.

## Main results

* `Gauge.Uhlenbeck.norm_integral_le_of_loop`: the integral of a pure gauge form along a loop.
* `Gauge.Uhlenbeck.exists_energy_le_pdEnergy`: Poincaré's inequality without the mean.
* `Gauge.Uhlenbeck.exists_apriori`: the derivatives and the fourth powers of a Coulomb form are
  bounded by its curvature.
-/

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹]

/-- A unitary element has norm at most one. -/
theorem norm_le_one_of_mem_unitary {u : 𝔹} (hu : u ∈ unitary 𝔹) : ‖u‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial 𝔹 with h | h
  · simp [Subsingleton.elim u 0]
  · exact (CStarRing.norm_of_mem_unitary hu).le

/-- If `w' = w f` for a loop `w` at `1` in the unit ball, then the integral of `f` over the loop is
bounded by the integral of its square. -/
theorem norm_integral_le_of_loop {w f : ℝ → 𝔹} (hf : Continuous f)
    (hw : ∀ t, HasDerivAt w (w t * f t) t) (hb : ∀ t, ‖w t‖ ≤ 1) (h0 : w 0 = 1) (h1 : w 1 = 1) :
    ‖∫ t in (0 : ℝ)..1, f t‖ ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hw t).continuousAt
  set L : ℝ := ∫ t in (0 : ℝ)..1, ‖f t‖ with hL
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖w t - 1‖ ≤ L := by
    intro t ht
    rw [← h0, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hw s)
      ((hwc.mul hf).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s _ => ?_)
      (hf.norm.intervalIntegrable _ _)).trans ?_
    · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb s))
    · exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun s => norm_nonneg _) (hf.norm.intervalIntegrable _ _)
  have hzero : ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, (1 - w t) * f t := by
    simp only [sub_mul, one_mul]
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      ((hwc.fun_mul hf).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (fun s _ => hw s)
        ((hwc.mul hf).intervalIntegrable _ _), h0, h1, sub_self, sub_zero]
  have hL2 : L * L ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (((hf.norm.const_mul (2 * L)).intervalIntegrable _ _))
      (((hf.norm.fun_pow 2).fun_add continuous_const).intervalIntegrable _ _)
      fun t _ => (show 2 * L * ‖f t‖ ≤ ‖f t‖ ^ 2 + L ^ 2 by nlinarith [sq_nonneg (‖f t‖ - L)])
    rw [intervalIntegral.integral_const_mul, ← hL, intervalIntegral.integral_add
      ((hf.norm.fun_pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)] at h
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h
    linarith
  refine le_trans ?_ hL2
  rw [hzero]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun t ht => ?_)
    ((hf.norm.const_mul L).intervalIntegrable _ _)).trans
      (le_of_eq (intervalIntegral.integral_const_mul _ _))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_sub_rev]
  exact hsub t (Set.Ioc_subset_Icc_self ht)

/-- The upper corner of the part of the cube with `k`-th coordinate at most `1/8`. -/
def corner (k : Fin 4) : Fin 4 → ℝ :=
  Function.update 1 k (1 / 8)

/-- The part of the cube with a small `k`-th coordinate lies in the cube. -/
theorem Icc_corner_subset_cube (k : Fin 4) : Set.Icc 0 (corner k) ⊆ cube := by
  refine Set.Icc_subset_Icc le_rfl fun j => ?_
  rcases eq_or_ne j k with rfl | h
  · norm_num [corner]
  · simp [corner, Function.update_of_ne h]

/-- The part of the cube with a small `k`-th coordinate has volume `1/8`. -/
theorem volume_real_Icc_corner (k : Fin 4) :
    (volume : Measure (Fin 4 → ℝ)).real (Set.Icc 0 (corner k)) = 1 / 8 := by
  rw [measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_prod,
    Finset.prod_eq_single k (fun j _ hj => by simp [corner, Function.update_of_ne hj]) (by simp)]
  norm_num [corner]

/-- An integral over a box is the integral of the integrals along the segments in one
coordinate. -/
theorem setIntegral_Icc_eq_integral_lines {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin 4 → ℝ) → V} (hf : Continuous f) (i : Fin 4) {b : Fin 4 → ℝ} (hb : b i = 1) :
    ∫ x in Set.Icc 0 b, f x =
      ∫ y in Set.Icc 0 (i.removeNth b), ∫ t in (0 : ℝ)..1,
        f (i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i with he
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm e
  have hpre : e.symm ⁻¹' Set.Icc 0 b = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (i.removeNth b) := by
    ext ⟨t, y⟩
    simp [he, Fin.forall_iff_succAbove i, hb, Fin.removeNth, Pi.le_def]
  have hFc : Continuous fun p : ℝ × (Fin 3 → ℝ) => f (i.insertNth p.1 p.2) :=
    hf.comp (Continuous.finInsertNth i continuous_fst continuous_snd)
  have hint : Integrable (Function.uncurry fun (t : ℝ) (y : Fin 3 → ℝ) => f (i.insertNth t y))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc 0 (i.removeNth b)))) := by
    rw [Measure.prod_restrict]
    exact hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc ∫ x in Set.Icc 0 b, f x
      = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 (i.removeNth b), f (e.symm p) := by
        rw [← hpre]
        exact (hmp.setIntegral_preimage_emb e.symm.measurableEmbedding f _).symm
    _ = ∫ y in Set.Icc 0 (i.removeNth b), ∫ t in Set.Icc (0 : ℝ) 1, f (i.insertNth t y) := by
        rw [← integral_integral_swap hint, Measure.volume_eq_prod,
          setIntegral_prod (fun p : ℝ × (Fin 3 → ℝ) => f (e.symm p))
            (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
        rfl
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        show (∫ t in Set.Icc (0 : ℝ) 1, f (i.insertNth t y)) = ∫ t in (0 : ℝ)..1, _
        rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
        refine integral_congr_ae (ae_of_all _ fun t => congrArg f ?_)
        refine Fin.insertNth_eq_iff.2 ⟨by simp, funext fun j => ?_⟩
        simp [Fin.removeNth]

/-- The integral of a form which is pure gauge on the slab, over a part of the cube in the slab,
is bounded by the energy. -/
theorem norm_setIntegral_le_energy {a : Fin 4 → (Fin 4 → ℝ) → 𝔹}
    (ha : ∀ i, SmoothPeriodic (a i)) {u : (Fin 4 → ℝ) → 𝔹} (hu : SmoothPeriodic u)
    (hU : ∀ x, u x ∈ unitary 𝔹) (hslab : ∀ x ∈ slab, ∀ i, a i x = star (u x) * pd i u x)
    {i k : Fin 4} (hik : i ≠ k) :
    ‖∫ x in Set.Icc 0 (corner k), a i x‖ ≤ energy (a i) := by
  have hac : Continuous fun x => ‖a i x‖ ^ 2 := (ha i).continuous.norm.pow 2
  refine le_trans ?_ (setIntegral_le_cube hac (fun _ => sq_nonneg _) (Icc_corner_subset_cube k))
  have hbi : corner k i = 1 := by simp [corner, Function.update_of_ne hik]
  rw [setIntegral_Icc_eq_integral_lines (ha i).continuous i hbi,
    setIntegral_Icc_eq_integral_lines hac i hbi]
  have hline : Continuous fun p : (Fin 3 → ℝ) × ℝ =>
      (i.insertNth (0 : ℝ) p.1 : Fin 4 → ℝ) + p.2 • (Pi.single i (1 : ℝ) : Fin 4 → ℝ) :=
    (by exact Continuous.finInsertNth i continuous_const continuous_fst :
      Continuous fun p : (Fin 3 → ℝ) × ℝ => (i.insertNth (0 : ℝ) p.1 : Fin 4 → ℝ)).fun_add
      (continuous_snd.fun_smul continuous_const)
  have hcont : Continuous fun y : Fin 3 → ℝ => ∫ t in (0 : ℝ)..1,
      ‖a i (i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ))‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => ‖a i (i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ))‖ ^ 2)
      (by exact hac.comp hline) 0 1
  refine norm_integral_le_of_norm_le (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy => ?_)
  set z : Fin 4 → ℝ := i.insertNth (0 : ℝ) y with hz
  set γ : ℝ → Fin 4 → ℝ := fun t => z + t • Pi.single i (1 : ℝ) with hγ
  have hmem : ∀ t, γ t ∈ slab := fun t => by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hik.symm
    refine ⟨i.succAbove l, ?_⟩
    have h1 : γ t (i.succAbove l) = y l := by
      simp [hγ, hz]
    rw [h1]
    exact ⟨hy.1 l, (hy.2 l).trans_eq (by simp [Fin.removeNth, corner])⟩
  have hγd : ∀ t, HasDerivAt γ (Pi.single i (1 : ℝ)) t := fun t => by
    simpa [hγ] using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Fin 4 → ℝ)).const_add z
  refine norm_integral_le_of_loop (w := fun t => star (u z) * u (γ t))
    ((ha i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    (fun t => ?_) (fun t => norm_le_one_of_mem_unitary (mul_mem (Unitary.star_mem (hU _)) (hU _)))
    ?_ ?_
  · have h : HasDerivAt (fun s => u (γ s)) (pd i u (γ t)) t :=
      (hu.differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)
    convert h.const_mul (star (u z)) using 1
    rw [show z + t • Pi.single i (1 : ℝ) = γ t from rfl, hslab (γ t) (hmem t) i, mul_assoc,
      ← mul_assoc (u (γ t)), Unitary.mul_star_self_of_mem (hU _), one_mul]
  · simp [hγ, Unitary.star_mul_self_of_mem (hU z)]
  · have h : u (γ 1) = u z := by
      rw [show γ 1 = z + fun j => ((Pi.single i (1 : ℤ) : Fin 4 → ℤ) j : ℝ) by
        ext j; simp [hγ, Pi.single_apply, apply_ite ((↑) : ℤ → ℝ)], hu.2]
    show star (u z) * u (γ 1) = 1
    rw [h, Unitary.star_mul_self_of_mem (hU z)]

variable (𝔹) in
/-- **Poincaré's inequality for small forms which are pure gauge on the slab.** -/
theorem exists_energy_le_pdEnergy [FiniteDimensional ℂ 𝔹] :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
      (∃ u, SmoothPeriodic u ∧ (∀ x, u x ∈ unitary 𝔹) ∧
        ∀ x ∈ slab, ∀ i, a i x = star (u x) * pd i u x) →
      ∀ i, quartic (a i) ≤ η → energy (a i) ≤ C * pdEnergy 1 (a i) := by
  obtain ⟨C, hC, hPoincare⟩ := exists_energy_sub_mean_le 𝔹
  refine ⟨(1 / 512) ^ 2, 516 * C, by norm_num, by positivity, fun a ha ⟨u, hu, hU, hs⟩ i hq => ?_⟩
  obtain ⟨k, hk⟩ := exists_ne i
  set m : 𝔹 := ∫ x in cube, a i x with hm
  set E : ℝ := energy (a i) with hE
  set d : (Fin 4 → ℝ) → 𝔹 := fun x => a i x - m with hd
  set X : ℝ := ∫ x in cube, ‖d x‖ with hX
  have hdc : Continuous d := (ha i).continuous.sub continuous_const
  have hG : energy d ≤ C * pdEnergy 1 (a i) := hPoincare (a i) (ha i)
  have hX2 : X ^ 2 ≤ energy d := sq_integral_norm_le_energy hdc
  have hX0 : 0 ≤ X := integral_nonneg fun _ => norm_nonneg _
  have hE0 : 0 ≤ E := energy_nonneg _
  have hsmall : E ≤ 1 / 512 :=
    (pow_le_pow_iff_left₀ hE0 (by norm_num) two_ne_zero).1
      ((sq_energy_le_quartic (ha i).continuous).trans hq)
  have hM : ‖m‖ ≤ 8 * E + 8 * X := by
    have h1 := norm_setIntegral_le_energy ha hu hU hs hk.symm
    have h2 : ‖∫ x in Set.Icc 0 (corner k), d x‖ ≤ X :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_le_cube hdc.norm (fun _ => norm_nonneg _) (Icc_corner_subset_cube k))
    have hIcc : ∀ {g : (Fin 4 → ℝ) → 𝔹}, Continuous g → IntegrableOn g (Set.Icc 0 (corner k)) :=
      fun hg => hg.continuousOn.integrableOn_compact isCompact_Icc
    have h3 : (1 / 8 : ℝ) • m = (∫ x in Set.Icc 0 (corner k), a i x) -
        ∫ x in Set.Icc 0 (corner k), d x := by
      rw [hd, ← integral_sub (hIcc (ha i).continuous)
        (hIcc ((ha i).continuous.fun_sub continuous_const))]
      simp [volume_real_Icc_corner]
    have h4 : ‖(1 / 8 : ℝ) • m‖ ≤ E + X := h3 ▸ (norm_sub_le _ _).trans (add_le_add h1 h2)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
    linarith
  have hEle : E ≤ 2 * (energy d + ‖m‖ ^ 2) := by
    refine le_trans (le_of_eq ?_) ((energy_add_le hdc continuous_const).trans_eq
      (by rw [energy_const m]))
    simp [hE, hd]
  have hM2 : ‖m‖ ^ 2 ≤ 128 * E ^ 2 + 128 * energy d := by
    have h := pow_le_pow_left₀ (norm_nonneg m) hM 2
    nlinarith [sq_nonneg (E - X)]
  nlinarith [mul_le_mul_of_nonneg_left hsmall hE0]

/-- The exterior derivative is controlled by the curvature and the fourth powers. -/
theorem energy_pd_sub_pd_le {a : Fin 4 → (Fin 4 → ℝ) → 𝔹} (ha : ∀ i, SmoothPeriodic (a i))
    (i j : Fin 4) :
    energy (fun x => pd i (a j) x - pd j (a i) x) ≤
      2 * energy (curv a i j) + 4 * (quartic (a i) + quartic (a j)) := by
  have hi := (ha i).continuous
  have hj := (ha j).continuous
  have hij := ((ha j).pd i).continuous
  have hji := ((ha i).pd j).continuous
  have h1 : Continuous (curv a i j) := (hij.sub hji).add ((hi.mul hj).sub (hj.mul hi))
  have h := setIntegral_mono (μ := volume) (s := cube)
    (f := fun x => ‖pd i (a j) x - pd j (a i) x‖ ^ 2)
    (g := fun x => 2 * ‖curv a i j x‖ ^ 2 + 4 * (‖a i x‖ ^ 4 + ‖a j x‖ ^ 4))
    (integrableOn_cube ((hij.sub hji).norm.pow 2))
    (integrableOn_cube (((h1.norm.pow 2).const_mul 2).add
      (((hi.norm.pow 4).add (hj.norm.pow 4)).const_mul 4))) fun x => by
      have e : pd i (a j) x - pd j (a i) x =
          curv a i j x - (a i x * a j x - a j x * a i x) := by
        rw [curv, add_sub_cancel_right]
      have hn : ‖pd i (a j) x - pd j (a i) x‖ ≤
          ‖curv a i j x‖ + 2 * (‖a i x‖ * ‖a j x‖) := by
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
        linarith [norm_mul_le (a i x) (a j x), norm_mul_le (a j x) (a i x),
          mul_comm ‖a i x‖ ‖a j x‖]
      have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (‖curv a i j x‖ - 2 * (‖a i x‖ * ‖a j x‖)),
        sq_nonneg (‖a i x‖ ^ 2 - ‖a j x‖ ^ 2)]
  rwa [integral_add (integrableOn_cube ((h1.norm.fun_pow 2).const_mul 2))
    (integrableOn_cube (((hi.norm.fun_pow 4).fun_add (hj.norm.fun_pow 4)).const_mul 4)),
    integral_const_mul, integral_const_mul, integral_add (integrableOn_cube (hi.norm.fun_pow 4))
    (integrableOn_cube (hj.norm.fun_pow 4))] at h

variable (𝔹) in
/-- **The a priori estimate**: a Coulomb form with small fourth powers which is pure gauge on the
slab has derivatives and fourth powers bounded by its curvature. -/
theorem exists_apriori [FiniteDimensional ℂ 𝔹] :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ a : Fin 4 → (Fin 4 → ℝ) → 𝔹, (∀ i, SmoothPeriodic (a i)) →
      (∀ x, div a x = 0) →
      (∃ u, SmoothPeriodic u ∧ (∀ x, u x ∈ unitary 𝔹) ∧
        ∀ x ∈ slab, ∀ i, a i x = star (u x) * pd i u x) →
      ∑ i, quartic (a i) ≤ η →
      ∑ i, pdEnergy 1 (a i) ≤ C * ∑ i, ∑ j, energy (curv a i j) ∧
      ∑ i, quartic (a i) ≤ C * (∑ i, ∑ j, energy (curv a i j)) ^ 2 := by
  obtain ⟨η₀, C₀, hη₀, hC₀, hmean⟩ := exists_energy_le_pdEnergy 𝔹
  obtain ⟨C₁, hC₁, hcd⟩ := exists_pdEnergy_le_curl_div 𝔹
  obtain ⟨Cq, hCq, hgns⟩ := exists_quartic_le 𝔹
  set K : ℝ := Cq * (C₀ + 1) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min η₀ (1 / (K * (64 * C₁) ^ 2)), 4 * C₁ + K * (4 * C₁) ^ 2, lt_min hη₀ (by positivity),
    by positivity, fun a ha hdiv hg hQ => ?_⟩
  set P : ℝ := ∑ i, pdEnergy 1 (a i) with hP
  set Q : ℝ := ∑ i, quartic (a i) with hQdef
  set F : ℝ := ∑ i, ∑ j, energy (curv a i j) with hF
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => pdEnergy_nonneg _ _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => quartic_nonneg _
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => energy_nonneg _
  have hQP : Q ≤ K * P ^ 2 := by
    calc Q ≤ ∑ i, K * pdEnergy 1 (a i) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hE := hmean a ha hg i (((Finset.single_le_sum (f := fun i => quartic (a i))
            (fun i _ => quartic_nonneg _) (Finset.mem_univ i)).trans hQ).trans (min_le_left _ _))
          have hs : sobolev 1 (a i) ≤ (C₀ + 1) * pdEnergy 1 (a i) := by
            rw [sobolev_one, add_mul, one_mul]
            exact add_le_add hE le_rfl
          refine (hgns (a i) (ha i)).trans ?_
          rw [hK, mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sobolev_nonneg _ _) hs 2) hCq.le
      _ ≤ K * P ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => pdEnergy_nonneg _ _) hKpos.le
  have hQsmall : 64 * C₁ * Q ≤ P := by
    refine (pow_le_pow_iff_left₀ (by positivity) hP0 two_ne_zero).1 ?_
    have hb := (le_div_iff₀ (show (0 : ℝ) < K * (64 * C₁) ^ 2 by positivity)).1
      (hQ.trans (min_le_right _ _))
    calc (64 * C₁ * Q) ^ 2 = Q * (64 * C₁) ^ 2 * Q := by ring
      _ ≤ Q * (64 * C₁) ^ 2 * (K * P ^ 2) := by gcongr
      _ = Q * (K * (64 * C₁) ^ 2) * P ^ 2 := by ring
      _ ≤ 1 * P ^ 2 := by gcongr
      _ = P ^ 2 := one_mul _
  have hPF : P ≤ C₁ * (2 * F + 32 * Q) := by
    refine (hcd a ha).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    have hz : energy (div a) = 0 := by simp [energy, hdiv]
    rw [hz, add_zero]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      energy_pd_sub_pd_le ha i j).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul, hF, hQdef]
    push_cast
    ring
  have hfinal : P ≤ 4 * C₁ * F := by linarith
  constructor
  · exact hfinal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hF0)
  · refine hQP.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0 hfinal 2) hKpos.le).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)

end Gauge.Uhlenbeck

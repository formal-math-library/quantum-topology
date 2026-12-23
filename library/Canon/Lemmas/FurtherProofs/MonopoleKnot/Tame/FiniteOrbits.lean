/-
Gauge invariant integrals of cosines that vanish on finite sets of gauge classes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineAlgebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveCombinations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveInvariance

/-!
# Functions that vanish on finite sets of gauge classes

The waves of pairs in different gauge classes are linearly independent.  So the distance of the wave
of a pair from the span of the waves of finitely many pairs vanishes exactly on the gauge classes of
these pairs.  It is an integral of products of two waves, for any number of pairs.

## Main result

* `FurtherProofs.MonopoleKnot.exists_orbitFunctions_of_finite`: for a sequence of finite sets.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Positive multiples of the functions of a sequence are the values at the points `2⁻ⁿ` of a smooth
function of one more variable. -/
private theorem exists_contDiff_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℕ → E → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n)) {K : Set E}
    (hK : IsCompact K) : ∃ F : ℝ × E → ℝ × ℝ, ContDiff ℝ ∞ F ∧ (∃ C, ∀ x, ‖F x‖ ≤ C) ∧
      ∀ n : ℕ, ∃ w : ℝ, 0 < w ∧ ∀ q ∈ K, F ((1 / 2) ^ n, q) = (w, w * f n q) := by
  obtain ⟨R, hR, hKR⟩ : ∃ R > 0, Icc (0 : ℝ) 1 ×ˢ K ⊆ Metric.closedBall 0 R :=
    (isCompact_Icc.prod hK).isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : ℝ × E) := ⟨R, R + 1, hR, by simp⟩
  have h2 (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity
  let b (n : ℕ) : ContDiffBump ((1 / 2 : ℝ) ^ n) :=
    ⟨(1 / 2) ^ n / 4, (1 / 2) ^ n / 2, by positivity, by linarith [h2 n]⟩
  have hb (i n : ℕ) (hin : i ≠ n) : b i ((1 / 2) ^ n) = 0 := by
    refine (b i).zero_of_le_dist ?_
    rw [Real.dist_eq]
    show (1 / 2 : ℝ) ^ i / 2 ≤ _
    rcases hin.lt_or_gt with h | h
    · have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ (i + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      rw [pow_succ] at h3
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have h3 : (1 / 2 : ℝ) ^ i ≤ (1 / 2) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      rw [pow_succ] at h3
      exact le_trans (by linarith [h2 i]) (le_abs_self _)
  let g (n : ℕ) (x : ℝ × E) : ℝ × ℝ := (b n x.1 * χ x) • (1, f n x.2)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (((b n).contDiff.comp contDiff_fst).mul χ.contDiff).smul
    (contDiff_const.prodMk ((hf n).comp contDiff_snd))
  have hgc {x : ℝ × E} (hx : x ∉ tsupport χ) (n : ℕ) : g n x = 0 := by
    simp [g, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨w, hw, hW⟩ := exists_weights_contDiff_tsum hg fun n =>
    HasCompactSupport.intro χ.hasCompactSupport fun x hx => hgc hx n
  refine ⟨_, hW, hW.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro χ.hasCompactSupport fun x hx => by simp [hgc hx]),
    fun n => ⟨w n, hw n, fun q hq => (tsum_eq_single n fun i hi => ?_).trans ?_⟩⟩
  · simp only [g, hb i n hi, zero_mul, zero_smul, smul_zero]
  · have h3 : χ ((1 / 2) ^ n, q) = 1 := χ.one_of_mem_closedBall (hKR ⟨⟨(h2 n).le,
      pow_le_one₀ (by norm_num) (by norm_num)⟩, hq⟩)
    have h4 : b n ((1 / 2) ^ n) = 1 := (b n).one_of_mem_closedBall
      (Metric.mem_closedBall_self (b n).rIn_pos.le)
    simp only [g, h3, h4, mul_one, one_mul, Prod.smul_mk, smul_eq_mul]

/-- Matrices have generalised inverses. -/
private theorem exists_mul_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) :
    ∃ C, G * C * G = G := by
  set T := Matrix.toLin' G
  obtain ⟨g₀, h0⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  exact (congrArg T (LinearMap.congr_fun hg (T.rangeRestrict x))).trans
    (congrArg Subtype.val (LinearMap.congr_fun h0 (T.rangeRestrict x)))

section Span

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Integral operators that project to the span of finitely many functions on a compact set. -/
private theorem exists_projection {ι : Type*} [Fintype ι] {k : ι → E → ℝ}
    (hk : ∀ i, Continuous (k i)) {K : Set E} (hK : IsCompact K) (hK' : K ⊆ closure (interior K)) :
    ∃ C : ι → ι → ℝ, ∀ l, ∀ q ∈ K,
      ∑ i, (∑ j, C i j * ∫ p in K, k j p * k l p ∂μ) * k i q = k l q := by
  classical
  obtain ⟨C, hC⟩ := exists_mul_mul_eq fun j l => ∫ p in K, k j p * k l p ∂μ
  set G : Matrix ι ι ℝ := fun j l => ∫ p in K, k j p * k l p ∂μ
  refine ⟨C, fun l q hq => ?_⟩
  have h1 : G * (C * G - 1) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hC, sub_self]
  set f : E → ℝ := fun q => ∑ i, (C * G - 1) i l * k i q with hf
  have hfc : Continuous f := continuous_finsetSum _ fun i _ => (hk i).const_mul _
  have hi {g : E → ℝ} (hg : Continuous g) : IntegrableOn g K μ :=
    hg.continuousOn.integrableOn_compact hK
  have h2 (i : ι) : ∫ p in K, k i p * f p ∂μ = 0 := by
    have h3 : (G * (C * G - 1)) i l = 0 := by rw [h1]; rfl
    rw [← h3, Matrix.mul_apply]
    simp only [hf, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (G i j), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  have h3 : ∫ p in K, f p * f p ∂μ = 0 := by
    have h4 (p : E) : f p * f p = ∑ i, (C * G - 1) i l * (k i p * f p) := by
      simp only [← mul_assoc, ← Finset.sum_mul, hf]
    simp only [h4]
    rw [integral_finsetSum _ fun j _ => hi (by fun_prop)]
    simp [integral_const_mul, h2]
  have h4 := Measure.eqOn_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun q => mul_self_nonneg _) (hi (hfc.mul hfc))).1 h3)
      (hfc.mul hfc).continuousOn continuousOn_const hK'
  have h5 := mul_self_eq_zero.1 (h4 hq)
  simp only [hf, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply] at h5
  simpa [Matrix.one_apply, sub_eq_zero] using h5

end Span

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- **Functions that vanish on finite sets of gauge classes only**: for a sequence of finite sets of
pairs `r n i` there are functions with a parameter `s` which vanish for `s = 2⁻ⁿ` exactly on the
gauge classes of the pairs `r n i`. -/
theorem exists_orbitFunctions_of_finite {ι : ℕ → Type*} [∀ n, Finite (ι n)]
    {r : ∀ n, ι n → MonopoleFloer.Field Y} (hr : ∀ n i, IsSmoothField (r n i)) :
    ∃ H : ℝ → MonopoleFloer.Field Y → ℝ, IsCosineFamily e H ∧
      (∀ s, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H s (gaugeField he u g x) = H s x) ∧
      ∀ x, IsSmoothField x → (∀ s, 0 ≤ H s x) ∧ ∀ n : ℕ,
        H ((1 / 2) ^ n) x = 0 ↔ ∃ i, ∃ g ∈ gaugeGroup Y, x = gaugeField he u g (r n i) := by
  have (n : ℕ) := Fintype.ofFinite (ι n)
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → MonopoleFloer.Field Y → ℝ, f = P.wave he u V := ⟨_, rfl⟩
  have h1 : IsCosineFamily e f := hf ▸ P.isCosineFamily_wave he hu V
  have hfc {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : ContDiff ℝ ∞ fun q => f q x :=
    h1.contDiff he contDiff_id (isSmoothFamily_const hx)
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h3 : K ⊆ closure (interior K) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc, closure_Ioo zero_ne_one,
      closure_Ioo Real.two_pi_pos.ne]
  choose C hC using fun n => exists_projection (μ := volume) (k := fun i q => f q (r n i))
    (fun i => (hfc (hr n i)).continuous) hK h3
  obtain ⟨F, hF, ⟨B, hB⟩, hFr⟩ := exists_contDiff_eq (E := (ℝ × ℝ) × ℝ × ℝ)
    (f := fun n q => ∑ i, (∑ j, C n i j * f q.2 (r n j)) * f q.1 (r n i)) (fun n =>
      .sum fun i _ => (ContDiff.sum fun j _ => contDiff_const.mul ((hfc (hr n j)).comp
        contDiff_snd)).mul ((hfc (hr n i)).comp contDiff_fst)) (hK.prod hK)
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ × ℝ → MonopoleFloer.Field Y → ℝ, D = fun p x =>
    (F (p.1, p.2, p.2)).1 * f p.2 x + ∫ q in K, -(F (p.1, p.2, q)).2 * f q x := ⟨_, rfl⟩
  have h2 : IsCosineFamily e D := by
    have h4 : IsCosineFamily e fun (p : ℝ × ℝ × ℝ) _ => (F (p.1, p.2, p.2)).1 :=
      .of_contDiff (by fun_prop) fun p => (norm_fst_le _).trans (hB _)
    have h5 : IsCosineFamily e fun (p : (ℝ × ℝ × ℝ) × ℝ × ℝ) _ => -(F (p.1.1, p.1.2, p.2)).2 :=
      .of_contDiff (by fun_prop) fun p => (abs_neg _).trans_le ((norm_snd_le _).trans (hB _))
    exact hD ▸ (h4.mul he (h1.comp_left contDiff_snd)).add he
      ((h5.mul he (h1.comp_left contDiff_snd)).setIntegral he volume hK)
  refine ⟨fun s x => ∫ q in K, D (s, q) x * D (s, q) x, (h2.mul he h2).setIntegral he volume hK,
    fun s g hg x hx => ?_, fun x hx => ⟨fun s => integral_nonneg fun q => mul_self_nonneg _,
      fun n => ?_⟩⟩
  · simp only [hD, hf, P.wave_gaugeField he hu V hg _ hx]
  obtain ⟨w, hw, hFw⟩ := hFr n
  have h4 {q : ℝ × ℝ} (hq : q ∈ K) : D ((1 / 2) ^ n, q) x = w * (f q x -
      ∑ i, (∑ j, C n i j * ∫ p in K, f p (r n j) * f p x) * f q (r n i)) := by
    have h5 : ∫ p in K, -(F ((1 / 2) ^ n, q, p)).2 * f p x = ∫ p in K, ∑ i, ∑ j,
        -(w * (C n i j * f q (r n i))) * (f p (r n j) * f p x) := by
      refine setIntegral_congr_fun hK.measurableSet fun p hp => ?_
      rw [hFw (q, p) ⟨hq, hp⟩]
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h6 (i j : ι n) : IntegrableOn (fun p => -(w * (C n i j * f q (r n i))) *
        (f p (r n j) * f p x)) K := (continuous_const.mul ((hfc (hr n j)).continuous.mul
          (hfc hx).continuous)).continuousOn.integrableOn_compact hK
    simp only [hD, h5, hFw (q, q) ⟨hq, hq⟩]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h6 i j]
    simp only [integral_finsetSum _ fun j _ => h6 _ j, integral_const_mul]
    rw [sub_eq_add_neg, mul_add]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have h5 : ContDiff ℝ ∞ fun q => D ((1 / 2) ^ n, q) x * D ((1 / 2) ^ n, q) x :=
    (h2.mul he h2).contDiff he (s := fun q => ((1 / 2) ^ n, q)) (by fun_prop)
      (isSmoothFamily_const hx)
  refine ⟨fun h => ?_, ?_⟩
  · have h6 := Measure.eqOn_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun q => mul_self_nonneg _) (h5.continuous.continuousOn.integrableOn_compact
        hK)).1 h) h5.continuous.continuousOn continuousOn_const h3
    set a : ι n → ℝ := fun i => ∑ j, C n i j * ∫ p in K, f p (r n j) * f p x
    set X : Option (ι n) → MonopoleFloer.Field Y := fun o => o.elim x (r n)
    set m : Option (ι n) → ℝ := fun o => o.elim 1 fun i => -a i
    obtain ⟨o, ho, h7⟩ := P.exists_eq_gaugeField_of_sum_wave_eq_zero he hu V (x := X) (m := m)
      (j := none) (Option.forall.2 ⟨hx, hr n⟩) (fun s hs t => by
        have h8 : Function.Periodic (fun t => ∑ o, m o * P.wave he u V (s, t) (X o)) (2 * π) :=
          fun t => by simp only [PhaseAtlas.wave, ← add_assoc, Real.cos_add_two_pi]
        obtain ⟨t', ht', h9⟩ := h8.exists_mem_Ico₀ Real.two_pi_pos t
        have h10 : (s, t') ∈ K := ⟨hs, Ico_subset_Icc_self ht'⟩
        have h11 := (mul_eq_zero.1 ((h4 h10).symm.trans (mul_self_eq_zero.1 (h6 h10)))).resolve_left
          hw.ne'
        exact h9.trans (by simpa [m, X, a, hf, sub_eq_add_neg] using h11)) one_pos
    rcases o with _ | i
    · exact absurd ho (not_lt.2 zero_le_one)
    · exact ⟨i, h7⟩
  · rintro ⟨l, g, hg, rfl⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
    rw [h4 hq]
    have h6 (q) : f q (gaugeField he u g (r n l)) = f q (r n l) := by
      rw [hf, P.wave_gaugeField he hu V hg _ (hr n l)]
    simp only [h6, hC n l q hq, sub_self, mul_zero]

end FurtherProofs.MonopoleKnot

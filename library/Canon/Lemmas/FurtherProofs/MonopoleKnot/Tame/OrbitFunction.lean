/-
Gauge invariant integrals of cosines that vanish on given gauge classes only.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineAlgebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveInvariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveOrbits
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functions that vanish on given gauge classes

The waves of a phase atlas separate the gauge classes.  So the integral of the squares of the
differences from their values at a pair vanishes exactly on the gauge class of this pair.  Multiples
of such functions for a sequence of pairs are the values of a smooth function of one parameter.

## Main results

* `FurtherProofs.MonopoleKnot.exists_orbitFunctions`: for a sequence of sets of gauge classes.
* `FurtherProofs.MonopoleKnot.exists_orbitFunction`: for one set.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Positive multiples of the functions of a sequence are the values at the points `2⁻ⁿ` of a smooth
function of one more variable. -/
private theorem exists_contDiff_eq {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) : ∃ F : ℝ × ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ F ∧
      (∃ C, ∀ x, ‖F x‖ ≤ C) ∧
      ∀ n : ℕ, ∃ w : ℝ, 0 < w ∧ ∀ q ∈ K, F ((1 / 2) ^ n, q) = (w, w * f n q) := by
  obtain ⟨R, hR, hKR⟩ : ∃ R > 0, Icc (0 : ℝ) 1 ×ˢ K ⊆ Metric.closedBall 0 R :=
    (isCompact_Icc.prod hK).isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : ℝ × ℝ × ℝ) := ⟨R, R + 1, hR, by simp⟩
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
  let g (n : ℕ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ := (b n x.1 * χ x) • (1, f n x.2)
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := (((b n).contDiff.comp contDiff_fst).mul χ.contDiff).smul
    (contDiff_const.prodMk ((hf n).comp contDiff_snd))
  have hgc {x : ℝ × ℝ × ℝ} (hx : x ∉ tsupport χ) (n : ℕ) : g n x = 0 := by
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

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

/-- Functions that vanish on one gauge class only. -/
private theorem exists_function {r : ℕ → MonopoleFloer.Field Y} (hr : ∀ n, IsSmoothField (r n)) :
    ∃ H : ℝ → MonopoleFloer.Field Y → ℝ, IsCosineFamily e H ∧
      (∀ s, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H s (gaugeField he u g x) = H s x) ∧
      ∀ x, IsSmoothField x → (∀ s, 0 ≤ H s x) ∧
        ∀ n : ℕ, H ((1 / 2) ^ n) x = 0 ↔ ∃ g ∈ gaugeGroup Y, x = gaugeField he u g (r n) := by
  obtain ⟨P⟩ := nonempty_phaseAtlas he
  obtain ⟨V⟩ := nonempty_denseCurve Y P.Test
  obtain ⟨f, hf⟩ : ∃ f : ℝ × ℝ → MonopoleFloer.Field Y → ℝ, f = P.wave he u V := ⟨_, rfl⟩
  have h1 : IsCosineFamily e f := hf ▸ P.isCosineFamily_wave he hu V
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 (2 * π)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h3 : K ⊆ closure (interior K) := by
    rw [interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc, closure_Ioo zero_ne_one,
      closure_Ioo Real.two_pi_pos.ne]
  obtain ⟨F, hF, ⟨C, hC⟩, hFr⟩ := exists_contDiff_eq
    (fun n => h1.contDiff he contDiff_id (isSmoothFamily_const (hr n))) hK
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ × ℝ → MonopoleFloer.Field Y → ℝ,
    D = fun p x => (F p).1 * f p.2 x + -(F p).2 := ⟨_, rfl⟩
  have h2 : IsCosineFamily e D := hD ▸
    ((IsCosineFamily.of_contDiff hF.fst fun p => (norm_fst_le _).trans (hC p)).mul he
      (h1.comp_left contDiff_snd)).add he (.of_contDiff hF.snd.neg fun p =>
        (abs_neg _).trans_le ((norm_snd_le _).trans (hC p)))
  refine ⟨fun s x => ∫ q in K, D (s, q) x * D (s, q) x, (h2.mul he h2).setIntegral he volume hK,
    fun s g hg x hx => ?_, fun x hx => ⟨fun s => integral_nonneg fun q => mul_self_nonneg _,
      fun n => ?_⟩⟩
  · simp only [hD, hf, P.wave_gaugeField he hu V hg _ hx]
  obtain ⟨w, hw, hFw⟩ := hFr n
  have h4 : ContDiff ℝ ∞ fun q => D ((1 / 2) ^ n, q) x * D ((1 / 2) ^ n, q) x :=
    (h2.mul he h2).contDiff he (s := fun q => ((1 / 2) ^ n, q)) (by fun_prop)
      (isSmoothFamily_const hx)
  have h5 {q : ℝ × ℝ} (hq : q ∈ K) :
      D ((1 / 2) ^ n, q) x * D ((1 / 2) ^ n, q) x = 0 ↔ f q x = f q (r n) := by
    simp only [hD, hFw q hq]
    rw [mul_self_eq_zero, ← sub_eq_add_neg, ← mul_sub, mul_eq_zero, sub_eq_zero]
    exact or_iff_right hw.ne'
  refine ⟨fun h => ?_, ?_⟩
  · have h6 := Measure.eqOn_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun q => mul_self_nonneg _) (h4.continuous.continuousOn.integrableOn_compact
        hK)).1 h) h4.continuous.continuousOn continuousOn_const h3
    refine P.exists_eq_gaugeField_of_wave_eq he hu V (hr n) hx fun s hs t => ?_
    have h7 (x : MonopoleFloer.Field Y) :
        Function.Periodic (fun t => P.wave he u V (s, t) x) (2 * π) := fun t => by
      simp only [PhaseAtlas.wave, ← add_assoc, Real.cos_add_two_pi]
    obtain ⟨t', ht', h8⟩ := ((h7 x).sub (h7 (r n))).exists_mem_Ico₀ Real.two_pi_pos t
    have h9 : (s, t') ∈ K := ⟨hs, Ico_subset_Icc_self ht'⟩
    exact sub_eq_zero.1 (h8.trans (sub_eq_zero.2 (hf ▸ (h5 h9).1 (h6 h9))))
  · rintro ⟨g, hg, rfl⟩
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => (h5 hq).2 ?_
    rw [hf, P.wave_gaugeField he hu V hg _ (hr n)]

/-- **Functions that vanish on given gauge classes only**, for a sequence of sets of gauge classes:
there are functions with a parameter `s` which vanish for `s = 2⁻ⁿ` exactly on the gauge classes of
the pairs `r i n`. -/
theorem exists_orbitFunctions {ι : Type*} [Finite ι] {r : ι → ℕ → MonopoleFloer.Field Y}
    (hr : ∀ i n, IsSmoothField (r i n)) :
    ∃ H : ℝ → MonopoleFloer.Field Y → ℝ, IsCosineFamily e H ∧
      (∀ s, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H s (gaugeField he u g x) = H s x) ∧
      ∀ x, IsSmoothField x → (∀ s, 0 ≤ H s x) ∧ ∀ n : ℕ,
        H ((1 / 2) ^ n) x = 0 ↔ ∃ i, ∃ g ∈ gaugeGroup Y, x = gaugeField he u g (r i n) := by
  classical
  have := Fintype.ofFinite ι
  choose H hH hg h0 using fun i => exists_function he hu (hr i)
  refine ⟨fun s x => ∏ i, H i s x, ?_, fun s g hg' x hx => Finset.prod_congr rfl fun i _ =>
    hg i s g hg' x hx, fun x hx => ⟨fun s => Finset.prod_nonneg fun i _ => (h0 i x hx).1 s,
      fun n => ?_⟩⟩
  · induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using IsCosineFamily.const 1
    | insert i T hi ih => simpa only [Finset.prod_insert hi] using (hH i).mul he ih
  · simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, (h0 _ x hx).2]

/-- **Functions that vanish on given gauge classes only.** -/
theorem exists_orbitFunction (R : Finset (MonopoleFloer.Field Y)) (hR : ∀ x ∈ R, IsSmoothField x) :
    ∃ H : MonopoleFloer.Field Y → ℝ, IsCosineFamily e (fun _ : ℝ × ℝ => H) ∧
      (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H (gaugeField he u g x) = H x) ∧
      ∀ x, IsSmoothField x → 0 ≤ H x ∧
        (H x = 0 ↔ ∃ r ∈ R, ∃ g ∈ gaugeGroup Y, x = gaugeField he u g r) := by
  obtain ⟨H, hH, hg, h0⟩ := exists_orbitFunctions he hu (r := fun (r : R) _ => r.1)
    fun r _ => hR r r.2
  exact ⟨_, hH.comp_left contDiff_const, hg _, fun x hx => ⟨(h0 x hx).1 _,
    ((h0 x hx).2 0).trans ⟨fun ⟨r, h⟩ => ⟨r, r.2, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩⟩⟩

end FurtherProofs.MonopoleKnot

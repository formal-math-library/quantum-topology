/-
Pullback of normalised quasiconformal maps by Möbius transformations.
-/
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.MeasurableRiemannMapping.Normalised
import Canon.Lemmas.MeasurableRiemannMapping.Sphere
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Pullback by a Möbius transformation

If `e` is a normalised map whose coefficient `ν` vanishes near `∞`, then for a Möbius
transformation `g` some Möbius `M` makes `M ∘ e ∘ g` a normalised map, with coefficient
`ν (g z) conj (g' z) / g' z`: at the pole of `g` it is holomorphic, being so near it.

## Main definitions

* `Kleinian.Deformation.beltramiPullback`: the coefficient pulled back.

## Main results

* `Kleinian.Deformation.exists_isNormalised_pullback`: the pulled-back map.
-/

noncomputable section

open Complex Filter Function Hyperbolic Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann

namespace Kleinian.Deformation

/-- The Beltrami coefficient pulled back by a Möbius transformation; at the pole it is `0`. -/
def beltramiPullback (g : SL(2, ℂ)) (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  μ (moebiusMap g z) * (conj (moebiusDeriv g z) / moebiusDeriv g z)

/-- Pulling back does not increase a bound. -/
theorem norm_beltramiPullback_le {g : SL(2, ℂ)} {μ : ℂ → ℂ} {k : ℝ} (z : ℂ) (h₀ : 0 ≤ k)
    (h : ‖μ (moebiusMap g z)‖ ≤ k) : ‖beltramiPullback g μ z‖ ≤ k := by
  rw [beltramiPullback, norm_mul, norm_div, norm_conj]
  rcases eq_or_ne (moebiusDeriv g z) 0 with h0 | h0
  · simp [h0, h₀]
  · rwa [div_self (norm_ne_zero_iff.2 h0), mul_one]

/-- The pulled-back coefficient vanishes at the pole. -/
theorem beltramiPullback_pole {g : SL(2, ℂ)} {μ : ℂ → ℂ} {z : ℂ}
    (h : g 1 0 * z + g 1 1 = 0) : beltramiPullback g μ z = 0 := by
  simp [beltramiPullback, moebiusDeriv, h]

/-- The map of a transformation is differentiable off the pole. -/
theorem differentiableAt_moebiusMap {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    DifferentiableAt ℂ (moebiusMap g) z :=
  (hasDerivAt_moebiusMap h).differentiableAt

/-- The map of a transformation is continuously differentiable off the pole. -/
theorem contDiffAt_moebiusMap {g : SL(2, ℂ)} {z : ℂ} (h : g 1 0 * z + g 1 1 ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (moebiusMap g) z := by
  unfold moebiusMap
  exact (by fun_prop : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w => g 0 0 * w + g 0 1) z).mul
    ((by fun_prop : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w => g 1 0 * w + g 1 1) z).inv h)

/-- A neighbourhood of `∞` on which a coefficient of bounded support vanishes. -/
theorem insert_infty_mem_nhds (R : ℝ) :
    (insert ∞ ((↑) '' {w : ℂ | R < ‖w‖}) : Set (OnePoint ℂ)) ∈ 𝓝 ∞ := by
  have hset : (insert ∞ ((↑) '' {w : ℂ | R < ‖w‖}) : Set (OnePoint ℂ)) =
      ((↑) '' closedBall (0 : ℂ) R)ᶜ := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe w => simp [OnePoint.coe_injective.mem_set_image]
  rw [hset]
  exact (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).mem_nhds
    OnePoint.infty_notMem_image_coe

/-- **The pulled-back map.** -/
theorem exists_isNormalised_pullback {k : ℝ} {e : ℂ ≃ₜ ℂ} (h₀ : 0 ≤ k) (he : IsNormalised k e)
    (hes : ContDiff ℝ (↑(⊤ : ℕ∞)) e)
    {ν : ℂ → ℂ} (hν : ∀ z, wirtingerBar e z = ν z * wirtinger e z) (hνk : ∀ z, ‖ν z‖ ≤ k)
    {R : ℝ} (hR : ∀ z, R < ‖z‖ → ν z = 0) (g : SL(2, ℂ)) :
    ∃ (e' : ℂ ≃ₜ ℂ) (M : SL(2, ℂ)), IsNormalised k e' ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) e' ∧
      (∀ p, e'.onePointCongr p =
        moebiusAtInfinity M (e.onePointCongr (moebiusAtInfinity g p))) ∧
      ∀ z, wirtingerBar e' z = beltramiPullback g ν z * wirtinger e' z := by
  set G := (moebiusHomeomorph g).trans e.onePointCongr
  obtain ⟨M, hM0, hM1, hMinf⟩ := exists_moebiusAtInfinity_three
    (p := G ((0 : ℂ) : OnePoint ℂ)) (q := G ((1 : ℂ) : OnePoint ℂ)) (r := G ∞)
    (G.injective.ne (by simp)) (G.injective.ne (OnePoint.coe_ne_infty _))
    (G.injective.ne (OnePoint.coe_ne_infty _))
  obtain ⟨e', he'⟩ := exists_onePointCongr_eq (G.trans (moebiusHomeomorph M)) hMinf
  have hez : ∀ z : ℂ, ((e' z : ℂ) : OnePoint ℂ) =
      moebiusAtInfinity M (e.onePointCongr (moebiusAtInfinity g (z : OnePoint ℂ))) := fun z => by
    rw [← onePointCongr_coe, he']
    rfl
  have hfin : ∀ {z : ℂ}, g 1 0 * z + g 1 1 ≠ 0 → ContDiffAt ℝ (↑(⊤ : ℕ∞)) e' z ∧
      wirtinger e' z ≠ 0 ∧ wirtingerBar e' z = beltramiPullback g ν z * wirtinger e' z := by
    intro z hz
    have heq : ∀ {u : ℂ}, g 1 0 * u + g 1 1 ≠ 0 →
        M 1 0 * e (moebiusMap g u) + M 1 1 ≠ 0 ∧ e' u = moebiusMap M (e (moebiusMap g u)) := by
      intro u hu
      have h := hez u
      rw [moebiusAtInfinity_coe_of_ne hu, onePointCongr_coe] at h
      have hd := denom_ne_zero_of_ne_infty (h ▸ OnePoint.coe_ne_infty (e' u))
      rw [moebiusAtInfinity_coe_of_ne hd] at h
      exact ⟨hd, OnePoint.coe_injective h⟩
    have hev : (e' : ℂ → ℂ) =ᶠ[𝓝 z] moebiusMap M ∘ (e : ℂ → ℂ) ∘ moebiusMap g := by
      have hc : ContinuousAt (fun u => g 1 0 * u + g 1 1) z := by fun_prop
      filter_upwards [hc.eventually_ne hz] with u hu using (heq hu).2
    have hMd := (heq hz).1
    have hcd := (contDiffAt_moebiusMap hMd).comp z
      (hes.contDiffAt.comp z (contDiffAt_moebiusMap hz))
    have hed : DifferentiableAt ℝ e (moebiusMap g z) := he.contDiff.differentiable one_ne_zero _
    have hgz := (differentiableAt_moebiusMap hz).restrictScalars ℝ
    have hMz := (differentiableAt_moebiusMap hMd).restrictScalars ℝ
    have h1 := wirtinger_comp (f := moebiusMap M) (g := (e : ℂ → ℂ) ∘ moebiusMap g) hMz
      (hed.comp z hgz)
    have h2 := wirtinger_comp (f := (e : ℂ → ℂ)) hed hgz
    have hgw := wirtinger_of_differentiableAt (differentiableAt_moebiusMap hz)
    have hMw := wirtinger_of_differentiableAt (differentiableAt_moebiusMap hMd)
    simp only [comp_apply, hMw, h2, hgw, (hasDerivAt_moebiusMap hz).deriv,
      (hasDerivAt_moebiusMap hMd).deriv, hν, map_zero, mul_zero, zero_mul, add_zero,
      zero_add] at h1
    obtain ⟨hd, hdb⟩ := wirtinger_congr hev
    rw [h1.1] at hd
    rw [h1.2] at hdb
    refine ⟨hcd.congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [hd]
      exact mul_ne_zero (moebiusDeriv_ne_zero hMd)
        (mul_ne_zero (he.wirtinger_ne_zero _) (moebiusDeriv_ne_zero hz))
    · have := moebiusDeriv_ne_zero hz
      rw [hd, hdb, beltramiPullback]
      field_simp
  have hpole : ∀ {a : ℂ}, g 1 0 * a + g 1 1 = 0 → ContDiffAt ℝ (↑(⊤ : ℕ∞)) e' a ∧
      wirtinger e' a ≠ 0 ∧ wirtingerBar e' a = beltramiPullback g ν a * wirtinger e' a := by
    intro a ha
    have hc0 : g 1 0 ≠ 0 := fun h0 => by
      have hdet := det_entries g
      rw [h0, zero_mul, zero_add] at ha
      simp [h0, ha] at hdet
    have hev : ∀ᶠ u in 𝓝[≠] a, DifferentiableAt ℂ e' u := by
      have hgc : ContinuousAt (fun u : ℂ => moebiusAtInfinity g (u : OnePoint ℂ)) a :=
        ((moebiusHomeomorph g).continuous.comp OnePoint.continuous_coe).continuousAt
      have hga : moebiusAtInfinity g (a : OnePoint ℂ) = ∞ := by
        rw [moebiusAtInfinity_coe, if_pos ha]
      have hU : insert ∞ ((↑) '' {w : ℂ | R < ‖w‖}) ∈ 𝓝 (moebiusAtInfinity g (a : OnePoint ℂ)) :=
        hga ▸ insert_infty_mem_nhds R
      filter_upwards [(hgc.eventually_mem hU).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with u hu hne
      have hd : g 1 0 * u + g 1 1 ≠ 0 := fun h0 =>
        hne (mul_left_cancel₀ hc0 (add_right_cancel (h0.trans ha.symm)))
      rw [moebiusAtInfinity_coe_of_ne hd] at hu
      have hbig : R < ‖moebiusMap g u‖ := by
        obtain ⟨w, hw, he⟩ := hu.resolve_left (OnePoint.coe_ne_infty _)
        rw [← OnePoint.coe_injective he]
        exact hw
      obtain ⟨hcd, -, hb⟩ := hfin hd
      refine differentiableAt_of_wirtingerBar_eq_zero (hcd.differentiableAt (by simp)) ?_
      rw [hb, beltramiPullback, hR _ hbig, zero_mul, zero_mul]
    have han : AnalyticAt ℂ e' a :=
      Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hev
        e'.continuous.continuousAt
    obtain ⟨U, hUa, hUo, haU⟩ := _root_.eventually_nhds_iff.1 han.eventually_analyticAt
    have hw := wirtinger_of_differentiableAt han.differentiableAt
    refine ⟨han.contDiffAt.restrict_scalars ℝ, ?_, ?_⟩
    · rw [hw.1]
      exact deriv_ne_zero_of_injOn hUo
        (fun u hu => (hUa u hu).differentiableAt.differentiableWithinAt) e'.injective.injOn haU
    · rw [hw.2, beltramiPullback_pole ha, zero_mul]
  have hall : ∀ z, ContDiffAt ℝ (↑(⊤ : ℕ∞)) e' z ∧
      wirtinger e' z ≠ 0 ∧ wirtingerBar e' z = beltramiPullback g ν z * wirtinger e' z :=
    fun z => (em (g 1 0 * z + g 1 1 = 0)).elim hpole hfin
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) e' := contDiff_iff_contDiffAt.2 fun z => (hall z).1
  refine ⟨e', M, ⟨hsm.of_le (by simp), fun z => ?_,
    fun z => (hall z).2.1, OnePoint.coe_injective ((hez 0).trans hM0),
    OnePoint.coe_injective ((hez 1).trans hM1)⟩, hsm, fun p => ?_, fun z => (hall z).2.2⟩
  · rw [(hall z).2.2, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_beltramiPullback_le z h₀ (hνk _)) (norm_nonneg _)
  · rw [he']
    rfl

end Kleinian.Deformation

/-
Limits of transformations which leave almost aligned coefficients invariant.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Limit transformations pull the limit differential back to a multiple

Holomorphic `φ n` tend to `F` on a connected open set `O` and are nearly aligned there with
measurable coefficients `μ n` of modulus at most one: the loss `‖φ n‖ - Re (μ n φ n)` has integral
tending to zero near each point.  If transformations `g n` leaving `μ n` invariant tend to `M`,
then `F (M z) M'(z)²` is a constant multiple of `F z` near each point of `O` that `M` maps into
`O`.

## Main results

* `Kleinian.Gluing.tendsto_mul_of_loss_tendsto_zero`: no loss means alignment.
* `Kleinian.Gluing.exists_pullback_eventually_eq_mul`: the limit identity.
-/

open Filter Topology MeasureTheory Set Metric Complex Kleinian.Deformation
open scoped ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- If the loss tends to zero then the product with the coefficient tends to the modulus. -/
theorem tendsto_mul_of_loss_tendsto_zero {m a : ℕ → ℂ} {A : ℂ} (hm : ∀ k, ‖m k‖ ≤ 1)
    (ha : Tendsto a atTop (𝓝 A))
    (hloss : Tendsto (fun k => ‖a k‖ - (m k * a k).re) atTop (𝓝 0)) :
    Tendsto (fun k => m k * a k) atTop (𝓝 (‖A‖ : ℂ)) := by
  have hb : Tendsto (fun k => √(2 * ‖a k‖ * (‖a k‖ - (m k * a k).re))) atTop (𝓝 0) := by
    simpa using ((ha.norm.const_mul 2).mul hloss).sqrt
  have h := squeeze_zero_norm (a := fun k => √(2 * ‖a k‖ * (‖a k‖ - (m k * a k).re)))
    (f := fun k => m k * a k - (‖a k‖ : ℂ)) (fun k => ?_) hb
  · simpa using h.add ((continuous_ofReal.tendsto _).comp ha.norm)
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖m k * a k‖ ^ 2 ≤ ‖a k‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm k)
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_real,
      norm_norm, conj_ofReal, re_mul_ofReal]
    linarith

/-- A sequence of integrals tending to zero has a subsequence along which the integrands tend to
zero almost everywhere. -/
theorem ae_tendsto_zero_of_lintegral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ k, AEMeasurable (f k) ν) (h0 : ∀ k, ∀ᵐ z ∂ν, 0 ≤ f k z)
    (hsum : ∑' k, ∫⁻ z, ENNReal.ofReal (f k z) ∂ν ≠ ∞) :
    ∀ᵐ z ∂ν, Tendsto (fun k => f k z) atTop (𝓝 0) := by
  rw [← lintegral_tsum fun k => (hf k).ennreal_ofReal] at hsum
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k => (hf k).ennreal_ofReal) hsum,
    ae_all_iff.2 h0] with z hz hz0
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne)
  simpa [Function.comp_def, ENNReal.toReal_ofReal (hz0 _)] using h

/-- Off the pole a map is measurable. -/
theorem measurable_moebiusMap (g : SL(2, ℂ)) : Measurable (moebiusMap g) := by
  unfold moebiusMap
  fun_prop

/-- Near the transformation `M` and a point `x` off its pole, in `O` and with image in `O'`,
denominators are bounded away from zero and infinity and the images stay in `O'`. -/
theorem exists_nhds_mapsTo {M : SL(2, ℂ)} {x : ℂ} {O O' : Set ℂ} (hO : IsOpen O)
    (hO' : IsOpen O') (hu : M 1 0 * x + M 1 1 ≠ 0) (hx : x ∈ O) (hMx : moebiusMap M x ∈ O') :
    ∃ W ∈ 𝓝 M, ∃ ρ > 0, ∀ g ∈ W, ∀ z ∈ ball x ρ, g 1 0 * z + g 1 1 ≠ 0 ∧
      ‖g 1 0 * z + g 1 1‖ < ‖M 1 0 * x + M 1 1‖ + 1 ∧ moebiusMap g z ∈ O' ∧ z ∈ O := by
  have hentry : ∀ i j, Continuous fun p : SL(2, ℂ) × ℂ => p.1 i j := fun i j =>
    (continuous_induced_dom.comp continuous_fst).matrix_elem i j
  have hden : ContinuousAt (fun p : SL(2, ℂ) × ℂ => p.1 1 0 * p.2 + p.1 1 1) (M, x) :=
    (((hentry 1 0).mul continuous_snd).add (hentry 1 1)).continuousAt
  have hmap : ContinuousAt (fun p : SL(2, ℂ) × ℂ => moebiusMap p.1 p.2) (M, x) :=
    (((hentry 0 0).mul continuous_snd).add (hentry 0 1)).continuousAt.div hden hu
  have hev : ∀ᶠ p : SL(2, ℂ) × ℂ in 𝓝 (M, x), p.1 1 0 * p.2 + p.1 1 1 ≠ 0 ∧
      ‖p.1 1 0 * p.2 + p.1 1 1‖ < ‖M 1 0 * x + M 1 1‖ + 1 ∧
      moebiusMap p.1 p.2 ∈ O' ∧ p.2 ∈ O :=
    (hden.eventually_ne hu).and
      ((hden.norm.eventually_lt continuousAt_const (lt_add_one _)).and
        ((hmap.eventually_mem (hO'.mem_nhds hMx)).and
          (continuousAt_snd.eventually_mem (hO.mem_nhds hx))))
  obtain ⟨W, hW, V, hV, hsub⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨W, hW, ρ, hρ, fun g hg z hz => hsub (mk_mem_prod hg (hρV hz))⟩

/-- Where the map is defined, injective and of denominator at most `K`, a function composed with
it integrates to at most `K ^ 4` times its integral over a set containing the images. -/
theorem lintegral_comp_moebiusMap_le {g : SL(2, ℂ)} {S B : Set ℂ} {K : ℝ} (hK : 0 < K)
    (hS : MeasurableSet S)
    (hden : ∀ z ∈ S, g 1 0 * z + g 1 1 ≠ 0 ∧ ‖g 1 0 * z + g 1 1‖ < K)
    (hmaps : MapsTo (moebiusMap g) S B) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z in S, h (moebiusMap g z) ≤ ENNReal.ofReal (K ^ 4) * ∫⁻ z in B, h z := by
  have hinj : InjOn (moebiusMap g) S := by
    intro z hz w hw hzw
    rw [moebiusMap, moebiusMap, div_eq_div_iff (hden z hz).1 (hden w hw).1] at hzw
    linear_combination hzw - (z - w) * det_entries g
  have key := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun z hz =>
      ((hasDerivAt_moebiusMap (hden z hz).1).complexToReal_fderiv).hasFDerivWithinAt) hinj h
  calc ∫⁻ z in S, h (moebiusMap g z)
      ≤ ∫⁻ z in S, ENNReal.ofReal (K ^ 4) *
          (ENNReal.ofReal |((moebiusDeriv g z) • (1 : ℂ →L[ℝ] ℂ)).det| *
            h (moebiusMap g z)) := by
        refine setLIntegral_mono' hS fun z hz => ?_
        have hdet : ((moebiusDeriv g z) • (1 : ℂ →L[ℝ] ℂ)).det = normSq (moebiusDeriv g z) := by
          rw [← Algebra.norm_complex_apply, Algebra.norm_apply, ContinuousLinearMap.det]
          congr 1
        rw [hdet, abs_of_nonneg (normSq_nonneg _), ← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.ofReal_mul (by positivity),
          ENNReal.one_le_ofReal, moebiusDeriv, normSq_eq_norm_sq, norm_inv, norm_pow, inv_pow,
          ← pow_mul, ← div_eq_mul_inv, one_le_div (pow_pos (norm_pos_iff.2 (hden z hz).1) _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hden z hz).2.le _
    _ = ENNReal.ofReal (K ^ 4) * ∫⁻ z in moebiusMap g '' S, h z := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, key]
    _ ≤ ENNReal.ofReal (K ^ 4) * ∫⁻ z in B, h z := by
        gcongr
        exact hmaps.image_subset

variable {φ μ : ℕ → ℂ → ℂ} {g : ℕ → SL(2, ℂ)} {M : SL(2, ℂ)} {O : Set ℂ} {F : ℂ → ℂ} {p : ℂ}

/-- **Limit transformations pull the limit differential back to a multiple.**  The `φ n` converge
continuously to `F` on the connected open set `O`, are eventually holomorphic near each point with
loss tending to zero, and the `g n` leave the coefficients invariant and tend to `M`. -/
theorem exists_pullback_eventually_eq_mul (hO : IsOpen O) (hOc : IsPreconnected O)
    (hF : DifferentiableOn ℂ F O)
    (hconv : ∀ z ∈ O, ∀ w : ℕ → ℂ, Tendsto w atTop (𝓝 z) →
      Tendsto (fun n => φ n (w n)) atTop (𝓝 (F z)))
    (hloss : ∀ z ∈ O, ∃ ρ > 0, (∀ᶠ n in atTop, DifferentiableOn ℂ (φ n) (ball z ρ)) ∧
      Tendsto (fun n => ∫⁻ w in ball z ρ, ENNReal.ofReal (‖φ n w‖ - (μ n w * φ n w).re))
        atTop (𝓝 0))
    (hμm : ∀ n, Measurable (μ n)) (hμ : ∀ n z, ‖μ n z‖ ≤ 1)
    (hinv : ∀ n, μ n =ᵐ[volume] beltramiPullback (g n) (μ n)) (hg : Tendsto g atTop (𝓝 M))
    (hp : p ∈ O) (hpole : M 1 0 * p + M 1 1 ≠ 0) (hMp : moebiusMap M p ∈ O) :
    ∃ t : ℂ, ∀ᶠ z in 𝓝 p, F (moebiusMap M z) * moebiusDeriv M z ^ 2 = t * F z := by
  obtain ⟨ρ₁, hρ₁, hhol₁, hloss₁⟩ := hloss p hp
  obtain ⟨ρ₂, hρ₂, hhol₂, hloss₂⟩ := hloss _ hMp
  obtain ⟨W, hW, ρ, hρ, hgeom⟩ := exists_nhds_mapsTo (hO.inter isOpen_ball)
    (hO.inter isOpen_ball) hpole ⟨hp, mem_ball_self hρ₁⟩ ⟨hMp, mem_ball_self hρ₂⟩
  set K := ‖M 1 0 * p + M 1 1‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set S := ball p ρ with hS
  have hSO : S ⊆ O := fun z hz => (hgeom M (mem_of_mem_nhds hW) z hz).2.2.2.1
  have hFS : AnalyticOnNhd ℂ F O := hF.analyticOnNhd hO
  rcases em (∀ y ∈ S, F y = 0) with hzero | hne
  · refine ⟨0, ?_⟩
    have h0 := hFS.eqOn_zero_of_preconnected_of_eventuallyEq_zero hOc hp
      (Filter.eventually_of_mem (ball_mem_nhds p hρ) hzero)
    filter_upwards [ball_mem_nhds p hρ] with z hz
    rw [h0 (hgeom M (mem_of_mem_nhds hW) z hz).2.2.1.1]
    simp
  push Not at hne
  obtain ⟨y, hyS, hFy⟩ := hne
  -- a subsequence with summable losses near `p` and near its image
  let e : ℕ → ℂ → ℝ := fun n z => ‖φ n z‖ - (μ n z * φ n z).re
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hg.eventually hW).and (hhol₁.and hhol₂))
  obtain ⟨ms, hms, hsmall⟩ := extraction_forall_of_eventually' fun k : ℕ =>
    eventually_atTop.1 ((hloss₁.add hloss₂).eventually
      (ge_mem_nhds (show (0 : ℝ≥0∞) + 0 < 2⁻¹ ^ k by
        rw [add_zero]; exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) k)))
  let σ : ℕ → ℕ := fun k => ms (k + k₀)
  have hσ : ∀ k, k₀ ≤ σ k := fun k => (Nat.le_add_left k₀ k).trans (hms.id_le _)
  have hσtop : Tendsto σ atTop atTop := hms.tendsto_atTop.comp (tendsto_add_atTop_nat k₀)
  have he0 : ∀ n z, 0 ≤ e n z := fun n z => sub_nonneg.2 <| (re_le_norm _).trans <| by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hμ _ _)
  have hsum : ∑' k, ((∫⁻ z in ball p ρ₁, ENNReal.ofReal (e (σ k) z)) +
      ∫⁻ z in ball (moebiusMap M p) ρ₂, ENNReal.ofReal (e (σ k) z)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (hsmall (k + k₀)).trans
      (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right k k₀)))
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  rw [ENNReal.tsum_add, ENNReal.add_ne_top] at hsum
  have hgS : ∀ k, ∀ z ∈ S, _ := fun k z hz => hgeom (g (σ k)) (hk₀ _ (hσ k)).1 z hz
  have hmapS : ∀ k, MapsTo (moebiusMap (g (σ k))) S (ball (moebiusMap M p) ρ₂) := fun k z hz =>
    (hgS k z hz).2.2.1.2
  have hSρ₁ : S ⊆ ball p ρ₁ := fun z hz => (hgeom M (mem_of_mem_nhds hW) z hz).2.2.2.2
  have hgc : ∀ k, ContinuousOn (moebiusMap (g (σ k))) S := fun k z hz =>
    (hasDerivAt_moebiusMap (hgS k z hz).1).continuousAt.continuousWithinAt
  have h1 : ∀ᵐ z ∂volume.restrict S, Tendsto (fun k => e (σ k) z) atTop (𝓝 0) :=
    ae_restrict_of_ae_restrict_of_subset hSρ₁ <| ae_tendsto_zero_of_lintegral_le
      (fun k => ((hk₀ _ (hσ k)).2.1.continuousOn.aemeasurable measurableSet_ball).norm.sub
        (measurable_re.comp_aemeasurable ((hμm _).aemeasurable.mul
          ((hk₀ _ (hσ k)).2.1.continuousOn.aemeasurable measurableSet_ball))))
      (fun k => .of_forall (he0 _)) hsum.1
  have h2 : ∀ᵐ z ∂volume.restrict S,
      Tendsto (fun k => e (σ k) (moebiusMap (g (σ k)) z)) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_lintegral_le (fun k => ?_) (fun k => .of_forall fun z => he0 _ _) ?_
    · have hcomp := ((hk₀ _ (hσ k)).2.2.continuousOn.comp (hgc k) (hmapS k)).aemeasurable
        (μ := volume) measurableSet_ball
      exact hcomp.norm.sub (measurable_re.comp_aemeasurable
        ((((hμm (σ k)).comp (measurable_moebiusMap _)).aemeasurable).mul hcomp))
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum.2) (le_trans
        (ENNReal.tsum_le_tsum fun k => lintegral_comp_moebiusMap_le hK0 measurableSet_ball
          (fun z hz => ⟨(hgS k z hz).1, (hgS k z hz).2.1⟩) (hmapS k)
          fun z => ENNReal.ofReal (e (σ k) z)) (le_of_eq ENNReal.tsum_mul_left))
  -- the limit differential is pulled back to a real multiple of itself
  set q : ℂ → ℂ := fun z => F (moebiusMap M z) * moebiusDeriv M z ^ 2 with hq
  have hreal : ∀ᵐ z ∂volume.restrict S, F z ≠ 0 → (q z / F z).im = 0 := by
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.2 fun n => hinv n)] with z hz1 hz2 hzS hzinv hFz
    have hMden := (hgeom M (mem_of_mem_nhds hW) z hzS).1
    have hMz : moebiusMap M z ∈ O := (hgeom M (mem_of_mem_nhds hW) z hzS).2.2.1.1
    have hent : ∀ i j, Tendsto (fun n => g n i j) atTop (𝓝 (M i j)) := fun i j =>
      ((show Continuous fun h : SL(2, ℂ) => h i j from
        continuous_induced_dom.matrix_elem i j).tendsto M).comp hg
    have hu : Tendsto (fun n => g n 1 0 * z + g n 1 1) atTop (𝓝 (M 1 0 * z + M 1 1)) :=
      ((hent 1 0).mul_const z).add (hent 1 1)
    have hw : Tendsto (fun n => moebiusMap (g n) z) atTop (𝓝 (moebiusMap M z)) :=
      (((hent 0 0).mul_const z).add (hent 0 1)).div hu hMden
    have hD : Tendsto (fun k => moebiusDeriv (g (σ k)) z) atTop (𝓝 (moebiusDeriv M z)) :=
      (((hu.pow 2).inv₀ (pow_ne_zero 2 hMden)).comp hσtop)
    have hφz : Tendsto (fun k => φ (σ k) z) atTop (𝓝 (F z)) :=
      (hconv z (hSO hzS) _ tendsto_const_nhds).comp hσtop
    have hφw : Tendsto (fun k => φ (σ k) (moebiusMap (g (σ k)) z)) atTop
        (𝓝 (F (moebiusMap M z))) := (hconv _ hMz _ hw).comp hσtop
    have hA := tendsto_mul_of_loss_tendsto_zero (fun k => hμ (σ k) z) hφz hz1
    have hB := tendsto_mul_of_loss_tendsto_zero (fun k => hμ (σ k) (moebiusMap (g (σ k)) z))
      hφw hz2
    have hid := tendsto_nhds_unique (hA.mul hφw)
      (((hB.mul ((continuous_conj.tendsto _).comp hD |>.div hD (moebiusDeriv_ne_zero hMden))).mul
        hφz).congr fun k => by
          conv_rhs => rw [hzinv (σ k), beltramiPullback]
          simp only [Pi.div_apply, Function.comp_apply]
          ring)
    have hFn : (‖F z‖ : ℂ) ≠ 0 := by simpa using hFz
    have hD0 := moebiusDeriv_ne_zero hMden
    have hval : q z / F z =
        ((‖F (moebiusMap M z)‖ * ‖moebiusDeriv M z‖ ^ 2 / ‖F z‖ : ℝ) : ℂ) := by
      rw [div_eq_iff hFz]
      simp only [hq]
      push_cast
      rw [← conj_mul' (moebiusDeriv M z), div_mul_eq_mul_div, eq_div_iff hFn]
      field_simp at hid
      linear_combination moebiusDeriv M z * hid
    rw [hval, ofReal_im]
  -- so it is a constant multiple
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 (((hFS y (hSO hyS)).continuousAt.eventually_ne
    hFy).and (isOpen_ball.mem_nhds hyS))
  have hqd : DifferentiableOn ℂ q S := fun z hz => by
    obtain ⟨hden, -, hmem, -⟩ := hgeom M (mem_of_mem_nhds hW) z hz
    have hd : DifferentiableAt ℂ (moebiusDeriv M) z :=
      (((differentiableAt_id.const_mul (M 1 0)).add_const (M 1 1)).pow 2).inv (pow_ne_zero 2 hden)
    exact (((hF.differentiableAt (hO.mem_nhds hmem.1)).comp z
      (hasDerivAt_moebiusMap hden).differentiableAt).mul (hd.pow 2)).differentiableWithinAt
  have hQd : DifferentiableOn ℂ (fun z => q z / F z) (ball y δ) :=
    (hqd.mono fun z hz => (hδS hz).2).div (hF.mono fun z hz => hSO (hδS hz).2)
      fun z hz => (hδS hz).1
  have him : EqOn (fun z => (q z / F z).im) 0 (ball y δ) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_of_ae_restrict_of_subset (fun z hz => (hδS hz).2) hreal).mp
        ((ae_restrict_mem measurableSet_ball).mono fun z hz h => h (hδS hz).1))
      isOpen_ball (continuous_im.comp_continuousOn hQd.continuousOn) continuousOn_const
  obtain ⟨t, ht⟩ : ∃ t, ∀ z ∈ ball y δ, q z / F z = t := by
    refine ((hQd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball y δ).isPreconnected).resolve_right fun hopen => ?_
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (hopen _ subset_rfl isOpen_ball) _
      (mem_image_of_mem _ (mem_ball_self hδ))
    obtain ⟨z, hz, hzeq⟩ := hεsub (show q y / F y + (ε / 2 : ℝ) * I ∈ ball (q y / F y) ε by
      simp [abs_of_pos hε, hε])
    have h := congrArg Complex.im hzeq
    have h1 : (q z / F z).im = 0 := him hz
    have h2 : (q y / F y).im = 0 := him (mem_ball_self hδ)
    simp [h1, h2] at h
    linarith
  refine ⟨t, Filter.eventually_of_mem (ball_mem_nhds p hρ) ?_⟩
  exact (hqd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    ((hF.mono hSO).const_mul t |>.analyticOnNhd isOpen_ball) (convex_ball p ρ).isPreconnected
    hyS (Filter.eventually_of_mem (ball_mem_nhds y hδ) fun z hz => by
      show q z = t * F z
      rw [← ht z hz, div_mul_cancel₀ _ (hδS hz).1])

end Kleinian.Gluing

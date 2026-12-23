/-
The turns of the circles of the windings against a field vertical in the dual bands.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WindingField
import Canon.Lemmas.FloerAnalysis.ISO.BandField
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns

/-!
# The turns of the windings

Let a field have no zeros on the closed dual bands and on thin strips about the upper circles, and
be the unit field of the height in the dual bands.  Then the angle of the velocity against it
changes along every circle of every winding by at most a constant times one more than the change
of the parameter, whatever the number of turns and the small translate.  For inside a dual band
the twisted circle and the translate both make positive progress in height, so their velocities
over the field are both off the negative real axis; elsewhere they are equal.  And the velocities
of flat translates are uniformly near those of the circles themselves.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_log_growth`: a logarithm of a closed loop grows linearly.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_turnLog`: the turns of the windings.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open FloerAnalysis.TransverseField (IsContinuousField component)
open PoleDegree

/-- A closed loop without zeros has a continuous logarithm whose angle grows at most linearly. -/
theorem exists_log_growth {f : ℝ → ℂ} (hf : Continuous f) (h0 : ∀ θ, f θ ≠ 0)
    (hp : Periodic f (2 * π)) : ∃ (l : ℝ → ℂ) (K : ℝ), Continuous l ∧
      (∀ θ, Complex.exp (l θ) = f θ) ∧ ∀ s t, |(l t).im - (l s).im| ≤ K * (|t - s| + 1) := by
  obtain ⟨n, l, hl, he, hn⟩ := SpinClass.exists_winds hf h0 hp
  set q : ℝ → ℝ := fun θ => (l θ).im - n * θ
  have hq : Periodic q (2 * π) := fun x => by
    have h1 := congrArg Complex.im (log_sub_eq (ℓ := fun θ => l (θ + 2 * π))
      (hl.comp (continuous_add_const _)) hl (fun θ => by rw [he, he, hp]) x)
    have h2 := congrArg Complex.im hn
    simp only [zero_add, Complex.sub_im] at h1
    simp at h2
    simp only [q]
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π))
    ((Complex.continuous_im.comp hl).sub (continuous_const.mul continuous_id)).continuousOn
  have hb : ∀ x, |q x| ≤ M := fun x => by
    obtain ⟨y, hy, e⟩ := hq.exists_mem_Ico₀ Real.two_pi_pos x
    rw [e]
    exact hM y (Ico_subset_Icc_self hy)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  refine ⟨l, |(n : ℝ)| + 2 * M, hl, he, fun s t => ?_⟩
  have e : (l t).im - (l s).im = n * (t - s) + (q t - q s) := by simp only [q]; ring
  rw [e]
  calc |(n : ℝ) * (t - s) + (q t - q s)| ≤ |(n : ℝ)| * |t - s| + (|q t| + |q s|) := by
        rw [← abs_mul]; exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ (|(n : ℝ)| + 2 * M) * (|t - s| + 1) := by
        nlinarith [hb t, hb s, abs_nonneg (n : ℝ), abs_nonneg (t - s)]

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The velocity in band coordinates over a field is continuous in the point and the direction. -/
theorem continuousAt_bandDeriv_div {G : ℝ × ℝ → X} (hG : IsBand G) {Y : X → ℂ}
    (hY : IsContinuousField Y) {z : (ℝ × ℝ) × ℝ} (h0 : Y (G z.1) ≠ 0) :
    ContinuousAt (fun w : (ℝ × ℝ) × ℝ => bandDeriv G w.1 (1, w.2) / Y (G w.1)) z := by
  set φ := chartAt ℂ (G z.1)
  have hφ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (G z.1)
  set O : Set (ℝ × ℝ) := G ⁻¹' φ.source
  have hO : IsOpen O := φ.open_source.preimage hG.contMDiff.continuous
  have hz : z.1 ∈ O := mem_chart_source ℂ _
  have hF : ContDiffOn ℝ ∞ (fun x => φ (G x)) O := fun x hx =>
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (G z.1)) hx).comp x
      (hG.contMDiff x)).contDiffAt.contDiffWithinAt
  have hD : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => fderiv ℝ (fun x => φ (G x)) w.1 (1, w.2)) z :=
    (((hF.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hz)).comp
      continuousAt_fst).clm_apply (continuousAt_const.prodMk continuousAt_snd)
  have hC : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => component Y φ (G w.1)) z :=
    ((hY φ hφ).continuousAt (φ.open_source.mem_nhds hz)).comp_of_eq
      (hG.contMDiff.continuous.continuousAt.comp continuousAt_fst) rfl
  refine (hD.div hC (mul_ne_zero (ChartChange.deriv_ne_zero hφ hφ hz hz) h0)).congr ?_
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hO.mem_nhds hz)] with w hw
  show fderiv ℝ (fun x => φ (G x)) w.1 (1, w.2) / _ = _
  rw [(hG.hasFDerivAt_chartAt hφ hw).fderiv, smul_apply, smul_eq_mul]
  unfold component
  exact mul_div_mul_left _ _
    (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hφ (mem_chart_source ℂ _) hw)

namespace WindFrame

variable {d k : ℕ} (F : WindFrame X d k)

omit [RiemannSurface X] in
/-- The twist by no turns is the identity. -/
theorem twist_zero (i : Fin k) (x : X) : F.twist 0 i x = x := by
  by_cases hx : ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.dual i q = x
  · obtain ⟨q, hq, rfl⟩ := hx
    rw [F.twist_dual 0 i hq]
    simp [turnShift]
  · exact bandShift_of_notMem _ fun q hq e => hx ⟨q, hq, e⟩

omit [RiemannSurface X] in
/-- Without turns the band of a wound circle is that of the upper circle. -/
theorem windBand_zero_of_mem {A : Finset (Fin k)} {i : Fin k} (hi : i ∈ A) :
    F.windBand A 0 (F.idx i) = F.band (F.idx i) := by
  rw [F.windBand_of_mem 0 hi]
  exact funext fun p => F.twist_zero i _

variable {Y : X → ℂ} (hY : IsContinuousField Y)
  (hYd : ∀ i (p : ℝ × ℝ), |p.2| ≤ 39 / 40 → Y (F.dual i p) = bandDeriv (F.dual i) p (0, 1))
include hY hYd

omit [RiemannSurface X] hY in
/-- On a dual band the field has no zeros. -/
theorem field_dual_ne_zero (i : Fin k) {p : ℝ × ℝ} (hp : |p.2| ≤ 39 / 40) : Y (F.dual i p) ≠ 0 :=
  fun e => by
    rw [hYd i p hp] at e
    simpa using congrArg Prod.snd ((F.isBand_dual i).bandDeriv_injective
      (hp.trans_lt (by norm_num)) (e.trans (map_zero _).symm))

omit [RiemannSurface X] hY in
/-- A vector going up over the field is off the negative real axis. -/
theorem bandDeriv_div_mem_slitPlane (i : Fin k) {p : ℝ × ℝ} (hp : |p.2| ≤ 39 / 40) {a b : ℝ}
    (hb : 0 < b) : bandDeriv (F.dual i) p (a, b) / Y (F.dual i p) ∈ Complex.slitPlane := by
  have h0 := F.field_dual_ne_zero hYd i hp
  have hpos := F.dual_pos i p (hp.trans_lt (by norm_num))
  rw [hYd i p hp] at h0 ⊢
  set D := bandDeriv (F.dual i) p
  have e : D (a, b) = a • D (1, 0) + b • D (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; simp
  rw [e, add_div, Complex.real_smul, Complex.real_smul, mul_div_assoc, mul_div_assoc,
    div_self h0, mul_one, Complex.mem_slitPlane_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hb]
  · refine Or.inr ?_
    have hn : (0 : ℝ) < Complex.normSq (D (0, 1)) := Complex.normSq_pos.2 h0
    have him : (D (1, 0) / D (0, 1)).im < 0 := by
      rw [Complex.div_im, ← sub_div]
      refine div_neg_of_neg_of_pos ?_ hn
      simp only [signedArea] at hpos
      linarith
    simp [ha, him.ne]

variable {w : ℝ} (hw : 0 < w) (hYb : ∀ l (p : ℝ × ℝ), |p.2| ≤ w → Y (F.band l p) ≠ 0)

omit [RiemannSurface X] hY in
include hYb in
/-- The field has no zeros on thin strips about the circles without turns. -/
theorem field_windBand_ne_zero (A : Finset (Fin k)) (j : Fin d) {p : ℝ × ℝ}
    (hp : |p.2| ≤ min w (1 / 2)) :
    Y (F.windBand A 0 j p) ≠ 0 := by
  have hp1 : |p.2| ≤ w := hp.trans (min_le_left _ _)
  by_cases hj : ∃ i, F.idx i = j
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i ∈ A
    · rw [F.windBand_zero_of_mem hi]; exact hYb _ p hp1
    · rw [F.windBand_of_notMem 0 hi]
      refine F.field_dual_ne_zero hYd i ?_
      have h := abs_le.1 (hp.trans (min_le_right w (1 / 2)))
      exact abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
  · rw [F.windBand_of_notMem_range A 0 (fun ⟨i, hi⟩ => hj ⟨i, hi⟩)]
    exact hYb _ p hp1

include hw hYb in
/-- The turns of the flat translates without winding. -/
theorem exists_turnLog_zero (A : Finset (Fin k)) (j : Fin d) :
    ∃ K : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : Fin d → ℝ → ℝ, IsFlatTranslate δ h →
      ∃ l : ℝ → ℂ, Continuous l ∧ (∀ θ, Complex.exp (l θ) =
        bandDeriv (F.windBand A 0 j) (θ, h j θ) (1, deriv (h j) θ) /
          Y (F.windBand A 0 j (θ, h j θ))) ∧
        ∀ s t, |(l t).im - (l s).im| ≤ K * (|t - s| + 1) := by
  set G := F.windBand A 0 j
  have hG : IsBand G := F.isBand_windBand A 0 j
  obtain ⟨f, hf'⟩ : ∃ f : (ℝ × ℝ) × ℝ → ℂ, ∀ z, f z = bandDeriv G z.1 (1, z.2) / Y (G z.1) :=
    ⟨_, fun _ => rfl⟩
  have hne : ∀ z : (ℝ × ℝ) × ℝ, |z.1.2| ≤ min w (1 / 2) → f z ≠ 0 := fun z hz => by
    rw [hf']
    exact div_ne_zero (fun e => by
      simpa using congrArg Prod.fst (hG.bandDeriv_injective
        ((hz.trans (min_le_right _ _)).trans_lt (by norm_num)) (e.trans (map_zero _).symm)))
      (F.field_windBand_ne_zero hYd hYb A j hz)
  have hc : ∀ z : (ℝ × ℝ) × ℝ, |z.1.2| ≤ min w (1 / 2) → ContinuousAt f z := fun z hz =>
    (continuousAt_bandDeriv_div hG hY (F.field_windBand_ne_zero hYd hYb A j hz)).congr
      (Eventually.of_forall fun z => (hf' z).symm)
  have hper : ∀ θ y v : ℝ, f ((θ + 2 * π, y), v) = f ((θ, y), v) := fun θ y v => by
    rw [hf', hf']
    rw [← show θ + ((1 : ℤ) : ℝ) * (2 * π) = θ + 2 * π by simp, hG.bandDeriv_periodic_int,
      hG.periodic_int]
  have hw0 : 0 < min w (1 / 2) := lt_min hw (by norm_num)
  set f₀ : ℝ → ℂ := fun θ => f ((θ, 0), 0)
  have hf₀ : ∀ θ, f₀ θ ≠ 0 := fun θ => hne _ (by simpa using hw0.le)
  have hf₀c : Continuous f₀ := continuous_iff_continuousAt.2 fun θ =>
    (hc ((θ, 0), 0) (by simpa using hw0.le)).comp_of_eq
      (by fun_prop : ContinuousAt (fun θ : ℝ => (((θ, 0), 0) : (ℝ × ℝ) × ℝ)) θ) rfl
  obtain ⟨l, K, hl, hle, hlK⟩ := exists_log_growth hf₀c hf₀ fun θ => hper θ 0 0
  have hev : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), ∀ θ ∈ Icc 0 (2 * π),
      |q.1| < min w (1 / 2) ∧ 0 < (f ((θ, q.1), q.2) / f₀ θ).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hsw : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (((z.2, z.1.1), z.1.2) : (ℝ × ℝ) × ℝ))
        ((0, 0), θ) := by fun_prop
    have hf1 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f ((z.2, z.1.1), z.1.2)) ((0, 0), θ) :=
      ContinuousAt.comp_of_eq (hc ((θ, 0), 0) (by simpa using hw0.le)) hsw rfl
    have hf2 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f₀ z.2) ((0, 0), θ) :=
      hf₀c.continuousAt.comp_of_eq continuousAt_snd rfl
    have h1 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => f ((z.2, z.1.1), z.1.2) / f₀ z.2)
        ((0, 0), θ) := hf1.div hf2 (hf₀ θ)
    have h2 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => |z.1.1|) ((0, 0), θ) := by fun_prop
    filter_upwards [h2.preimage_mem_nhds (Iio_mem_nhds (show
        |((((0 : ℝ), (0 : ℝ)), θ) : (ℝ × ℝ) × ℝ).1.1| < min w (1 / 2) by
        simpa using hw0)),
      (Complex.continuous_re.continuousAt.comp h1).preimage_mem_nhds
        (Ioi_mem_nhds (show (0 : ℝ) < (f ((θ, 0), 0) / f₀ θ).re by
          simp [f₀, div_self (hf₀ θ)]))] with z a b
    exact ⟨a, b⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨K + π, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ h hf
  obtain ⟨hsm, hhp, hb⟩ := hf j
  have hd : Periodic (deriv (h j)) (2 * π) := fun x => by
    rw [← deriv_comp_add_const, show (fun y => h j (y + 2 * π)) = h j from funext hhp]
  have hnear : ∀ θ, |h j θ| < min w (1 / 2) ∧
      0 < (f ((θ, h j θ), deriv (h j) θ) / f₀ θ).re := fun θ => by
    obtain ⟨m, hm⟩ := exists_add_mem_Ico θ
    set y := θ + m * (2 * π)
    obtain ⟨h1, h2⟩ := hball (show dist (h j y, deriv (h j) y) ((0, 0) : ℝ × ℝ) < η by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt ((hb y).1.trans_lt hδ.2) ((hb y).2.trans_lt hδ.2)) y (Ico_subset_Icc_self hm)
    rw [show h j y = h j θ from hhp.int_mul m θ] at h1 h2
    rw [show deriv (h j) y = deriv (h j) θ from hd.int_mul m θ] at h2
    refine ⟨h1, ?_⟩
    have e : ∀ a v, f ((y, a), v) = f ((θ, a), v) := fun a v => by
      simp only [hf', y, hG.bandDeriv_periodic_int, hG.periodic_int]
    rwa [e, show f₀ y = f₀ θ from e 0 0] at h2
  set r : ℝ → ℂ := fun θ => f ((θ, h j θ), deriv (h j) θ) / f₀ θ
  have hrc : Continuous r := continuous_iff_continuousAt.2 fun θ =>
    ((hc ((θ, h j θ), deriv (h j) θ) (hnear θ).1.le).comp_of_eq
      (((continuousAt_id.prodMk hsm.continuous.continuousAt).prodMk
        (hsm.continuous_deriv (by simp)).continuousAt)) rfl).div hf₀c.continuousAt (hf₀ θ)
  have hslit : ∀ θ, r θ ∈ Complex.slitPlane := fun θ => Or.inl (hnear θ).2
  refine ⟨fun θ => l θ + Complex.log (r θ), hl.add (continuous_iff_continuousAt.2 fun θ =>
      hrc.continuousAt.clog (hslit θ)), fun θ => ?_, fun s t => ?_⟩
  · rw [Complex.exp_add, hle, Complex.exp_log (Complex.slitPlane_ne_zero (hslit θ)),
      mul_div_cancel₀ _ (hf₀ θ), hf']
  · have hs := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hnear s).2))
    have ht := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hnear t).2))
    have hst := abs_le.1 (hlK s t)
    simp only [Complex.add_im, Complex.log_im]
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (t - s), Real.pi_pos]

omit hY in
/-- A curve that goes up in a dual band is off the negative real axis against the field. -/
theorem velocity_div_mem_slitPlane {c : Circle → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ)) (i : Fin k)
    {σ ρ : ℝ → ℝ} {t : ℝ} (ht : |t| ≤ 39 / 40)
    (harc : ∀ᶠ u in 𝓝 t, c (Circle.exp (ρ u)) = F.dual i (σ u, u))
    (hσ : DifferentiableAt ℝ σ t) (hρ : DifferentiableAt ℝ ρ t) (hρ' : 0 < deriv ρ t) :
    velocity c (Circle.exp (ρ t)) / Y (c (Circle.exp (ρ t))) ∈ Complex.slitPlane := by
  set p : ℝ × ℝ := (σ t, t)
  have hcp : c (Circle.exp (ρ t)) = F.dual i p := harc.self_of_nhds
  have h₁ : HasDerivAt (fun u => chartAt ℂ (F.dual i p) (c (Circle.exp (ρ u))))
      (deriv ρ t • velocity c (Circle.exp (ρ t))) t := by
    have := CurveFamily.hasDerivAt_velocity hc (ρ t)
    rw [hcp] at this
    exact this.scomp t hρ.hasDerivAt
  have h₂ : HasDerivAt (fun u => chartAt ℂ (F.dual i p) (F.dual i (σ u, u)))
      (bandDeriv (F.dual i) p (deriv σ t, 1)) t :=
    ((F.isBand_dual i).hasFDerivAt_bandDeriv p).comp_hasDerivAt_of_eq t
      (hσ.hasDerivAt.prodMk (hasDerivAt_id t)) rfl
  have he : deriv ρ t • velocity c (Circle.exp (ρ t)) = bandDeriv (F.dual i) p (deriv σ t, 1) :=
    h₁.unique <| h₂.congr_of_eventuallyEq <| harc.mono fun u hu => congrArg _ hu
  have hv : velocity c (Circle.exp (ρ t)) =
      bandDeriv (F.dual i) p ((deriv ρ t)⁻¹ * deriv σ t, (deriv ρ t)⁻¹) := by
    have e : (((deriv ρ t)⁻¹ * deriv σ t, (deriv ρ t)⁻¹) : ℝ × ℝ) =
        (deriv ρ t)⁻¹ • (deriv σ t, (1 : ℝ)) := by simp
    rw [e, map_smul, ← he, smul_smul, inv_mul_cancel₀ hρ'.ne', one_smul]
  rw [hcp, hv]
  exact F.bandDeriv_div_mem_slitPlane hYd i ht (inv_pos.2 hρ')

include hw hYb in
/-- **The turns of the windings.** -/
theorem exists_turnLog : ∃ K : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (n : ℤ) (h : Fin d → ℝ → ℝ),
    IsFlatTranslate δ h → F.IsWinding n h → ∀ A j, ∃ l : ℝ → ℂ, Continuous l ∧
      (∀ θ, Complex.exp (l θ) =
        velocity (F.family A n h j) (Circle.exp θ) / Y (F.family A n h j (Circle.exp θ))) ∧
      ∀ s t, |(l t).im - (l s).im| ≤ K * (|t - s| + 1) := by
  have := F.isOfType.compactSpace
  choose K₀ hK₀ using fun A j => F.exists_turnLog_zero hY hYd hw hYb A j
  set K := ∑ q : Finset (Fin k) × Fin d, |K₀ q.1 q.2|
  refine ⟨K + 4 * π, ?_⟩
  filter_upwards [eventually_all.2 fun q : Finset (Fin k) × Fin d => hK₀ q.1 q.2,
    eventually_all.2 fun i => F.eventually_translate_bounds i one_pos] with δ hlog htr n h hf hW A j
  have hh := hW.isSmallTranslate
  obtain ⟨l₀, hl₀, hl₀e, hl₀K⟩ := hlog (A, j) h hf
  have hcf : ∀ m, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => F.family A m h j (Circle.exp φ) :=
    fun m => (F.isCurveFamily_family A m hh.contDiff hh.periodic hh.abs_lt).contMDiff j
  have hv₀ : ∀ θ, velocity (F.family A 0 h j) (Circle.exp θ) / Y (F.family A 0 h j (Circle.exp θ))
      = Complex.exp (l₀ θ) := fun θ => by
    rw [hl₀e, F.family_exp A 0 (hh.periodic j), (F.isBand_windBand A 0 j).velocity_eq (hcf 0)
      ((hasDerivAt_id θ).prodMk ((hh.contDiff j).differentiable (by simp) θ).hasDerivAt)
      (Eventually.of_forall fun φ => F.family_exp A 0 (hh.periodic j) φ)]
    rfl
  have hKle : K₀ A j ≤ K :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun q : Finset (Fin k) × Fin d =>
      |K₀ q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (A, j)))
  by_cases hj : ∀ i ∈ A, F.idx i ≠ j
  · have e : F.family A n h j = F.family A 0 h j := by
      rw [family, family]
      congr 1
      by_cases hj' : j ∈ range F.idx
      · obtain ⟨i, rfl⟩ := hj'
        rw [F.windBand_of_notMem n fun hi => hj i hi rfl,
          F.windBand_of_notMem 0 fun hi => hj i hi rfl]
      · rw [F.windBand_of_notMem_range A n hj', F.windBand_of_notMem_range A 0 hj']
    refine ⟨l₀, hl₀, fun θ => by rw [e, hv₀], fun s t => (hl₀K s t).trans ?_⟩
    nlinarith [abs_nonneg (t - s), Real.pi_pos]
  push Not at hj
  obtain ⟨i, hi, rfl⟩ := hj
  obtain ⟨⟨ρ, hρ⟩, -, hrad⟩ :=
    htr i h (hh.contDiff _) (hh.periodic _) (fun r => ((hf _).2.2 r).1) fun r => ((hf _).2.2 r).2
  set P : ℝ → X := fun θ => F.band (F.idx i) (θ, h (F.idx i) θ)
  have hPc : Continuous P := (F.isBand_band _).contMDiff.continuous.comp
    (continuous_id.prodMk (hh.contDiff _).continuous)
  set f : ℤ → ℝ → ℂ := fun m θ =>
    velocity (F.family A m h (F.idx i)) (Circle.exp θ) /
      Y (F.family A m h (F.idx i) (Circle.exp θ))
  have hfam : ∀ m θ, F.family A m h (F.idx i) (Circle.exp θ) = F.twist m i (P θ) := fun m θ => by
    rw [F.family_exp A m (hh.periodic _), F.windBand_of_mem m hi]
    rfl
  set U : Set X := F.dual i '' (univ ×ˢ Ioo (-(39 / 40) : ℝ) (39 / 40))
  have hU : IsOpen U := (Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
    (isOpen_univ.prod isOpen_Ioo) fun p hp =>
      ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hslit : ∀ m, ∀ θ ∈ P ⁻¹' U, f m θ ∈ Complex.slitPlane := by
    rintro m θ ⟨q, ⟨-, hq⟩, hqe⟩
    have hq' : |q.2| < 39 / 40 := abs_lt.2 hq
    obtain ⟨hρc, hρ', hρe⟩ := hρ q.2 hq'
    obtain ⟨l, hl⟩ := hrad q hq' ⟨Circle.exp θ, (Manifold.circleDescent_exp
      ((F.isBand_band _).periodic_graph (hh.periodic _)) θ).trans hqe.symm⟩
    have hθ : Circle.exp θ = Circle.exp (ρ q.2) := by
      obtain ⟨-, a, ha⟩ := (F.isBand_band (F.idx i)).injective (θ, h (F.idx i) θ)
        (ρ q.2, h (F.idx i) (ρ q.2)) (hh.abs_lt _ _) (hh.abs_lt _ _) (by
          show P θ = _
          rw [← hqe, show q = (F.translateRadius h i q.2 + l * (2 * π), q.2) from
            Prod.ext hl rfl, (F.isBand_dual i).periodic_int, ← hρe])
      exact Circle.exp_eq_exp.2 ⟨a, by simp only at ha; linarith⟩
    simp only [f, hθ]
    refine F.velocity_div_mem_slitPlane hYd (hcf m) i hq'.le (σ := F.windAngle m h i) ?_ ?_
      (hρc.differentiableAt (by simp)) hρ'
    · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hq'] with u hu
      rw [hfam]
      show F.twist m i (F.band _ _) = _
      rw [(hρ u hu).2.2,
        F.twist_dual m i (q := (F.translateRadius h i u, u)) (lt_trans hu (by norm_num))]
      rfl
    · exact (((hh.contDiffOn_radius i).contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [hq.1], hq.2⟩)).differentiableAt (by simp)).add
          (((contDiff_const.mul (contDiff_turns m)).differentiable (by simp)) _)
  have hout : ∀ θ, P θ ∉ F.dual i '' {p | |p.2| ≤ 19 / 20} → ∀ᶠ φ in 𝓝 θ, f n φ = f 0 φ := by
    intro θ hθ
    have hev := ((hPc.continuousAt (x := θ)).preimage_mem_nhds
      ((F.isClosed_dual_middle i (19 / 20)).isOpen_compl.mem_nhds hθ))
    filter_upwards [eventually_eventually_nhds.2 hev] with φ hφ
    have e : ∀ᶠ u in 𝓝 φ, F.family A n h (F.idx i) (Circle.exp u) =
        F.family A 0 h (F.idx i) (Circle.exp u) := hφ.mono fun u hu => by
      rw [hfam, hfam, F.twist_zero, F.twist_eq_self n i fun q hq he =>
        hu ⟨q, (show |q.2| ≤ 19 / 20 from hq.le), he⟩]
    simp only [f, e.self_of_nhds]
    congr 1
    have h₁ := CurveFamily.hasDerivAt_velocity (hcf n) φ
    rw [e.self_of_nhds] at h₁
    exact h₁.unique ((CurveFamily.hasDerivAt_velocity (hcf 0) φ).congr_of_eventuallyEq
      (e.mono fun u hu => congrArg _ hu))
  classical
  set c : ℝ → ℂ := fun θ =>
    if P θ ∈ U then Complex.log (f n θ) - Complex.log (f 0 θ) else 0
  have hf0 : ∀ m θ, f m θ ∈ Complex.slitPlane → f m θ ≠ 0 := fun m θ => Complex.slitPlane_ne_zero
  have hYne : ∀ m θ, Y (F.family A m h (F.idx i) (Circle.exp θ)) ≠ 0 := fun m θ => by
    by_cases hθ : P θ ∈ U
    · exact fun e => hf0 m θ (hslit m θ hθ) (by simp only [f, e, div_zero])
    · rw [hfam, F.twist_eq_self m i fun q hq he => hθ ⟨q, ⟨trivial, abs_lt.1
        (hq.trans (by norm_num))⟩, he⟩]
      have h0 := Complex.exp_ne_zero (l₀ θ)
      rw [← hv₀ θ, hfam, F.twist_zero] at h0
      exact fun e => h0 (by rw [e, div_zero])
  have hfc : ∀ m, Continuous (f m) := fun m =>
    SpinPairing.continuous_velocity_div (hcf m) (O := {p | Y p ≠ 0})
      (fun φ hφ => (hY φ hφ).mono inter_subset_left) (fun _ h => h) (hYne m)
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun θ => by
    by_cases hθ : P θ ∈ U
    · refine ((((hfc n).continuousAt).clog (hslit n θ hθ)).sub
        ((hfc 0).continuousAt.clog (hslit 0 θ hθ))).congr ?_
      filter_upwards [hPc.continuousAt.preimage_mem_nhds (hU.mem_nhds hθ)] with φ hφ
      exact (if_pos hφ).symm
    · refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
      filter_upwards [hout θ fun ⟨q, hq, he⟩ => hθ ⟨q, ⟨trivial, abs_lt.1
        ((show |q.2| ≤ 19 / 20 from hq).trans_lt (by norm_num))⟩, he⟩] with φ hφ
      simp [c, hφ]
  refine ⟨fun θ => l₀ θ + c θ, hl₀.add hcc, fun θ => ?_, fun s t => ?_⟩
  · rw [Complex.exp_add, ← hv₀ θ]
    by_cases hθ : P θ ∈ U
    · simp only [c, if_pos hθ]
      rw [Complex.exp_sub, Complex.exp_log (hf0 n θ (hslit n θ hθ)),
        Complex.exp_log (hf0 0 θ (hslit 0 θ hθ))]
      exact mul_div_cancel₀ _ (hf0 0 θ (hslit 0 θ hθ))
    · simp only [c, if_neg hθ, Complex.exp_zero, mul_one]
      exact ((hout θ fun ⟨q, hq, he⟩ => hθ ⟨q, ⟨trivial, abs_lt.1
        ((show |q.2| ≤ 19 / 20 from hq).trans_lt (by norm_num))⟩, he⟩).self_of_nhds).symm
  · have hcb : ∀ θ, |(c θ).im| ≤ 2 * π := fun θ => by
      simp only [c]
      split_ifs
      · rw [Complex.sub_im, Complex.log_im, Complex.log_im]
        exact (abs_sub _ _).trans (by
          linarith [Complex.abs_arg_le_pi (f n θ), Complex.abs_arg_le_pi (f 0 θ)])
      · simp [Real.pi_pos.le]
    have h1 := abs_le.1 (hl₀K s t)
    have h2 := abs_le.1 (hcb s)
    have h3 := abs_le.1 (hcb t)
    simp only [Complex.add_im]
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg (t - s), Real.pi_pos]

end WindFrame

end FloerTheory.TorsionNonvanishing

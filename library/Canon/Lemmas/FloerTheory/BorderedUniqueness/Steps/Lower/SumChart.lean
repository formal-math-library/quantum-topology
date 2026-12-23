/-
The strip between a circle and the circle it is slid over, read in annular coordinates.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSum
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The chart of a band sum

The band of `s`, the band path and the band of `j` together are one map of a part of an annulus
of the plane: the radius less five is the height, from below zero to above one, and the angle is
that of `s` less `u₀`, and that of `j` turned round.  It is injective and a local diffeomorphism,
so the band sum is read in the plane.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.sumChart`, `sumDomain`: the chart and its domain.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.sumChart_smooth`, `injOn_sumChart`: it is a chart.
* `FloerTheory.BorderedUniqueness.Lower.sumChart_band`: its meetings with the middle of the bands.
-/

open Set Function Filter Topology Manifold FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **Polar coordinates near a point of the plane**: any affine change of the angle and the
radius has smooth local branches with injective differential; on the slit plane the angle is
the principal one. -/
theorem exists_polarLift {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (a b : ℝ) {σ σ' : ℝ} (hσ : σ ≠ 0)
    (hσ' : σ' ≠ 0) :
    ∃ A : ℂ → ℝ × ℝ, ContDiffAt ℝ ∞ A z₀ ∧ A z₀ = (a + σ * z₀.arg, b + σ' * ‖z₀‖) ∧
      Injective (fderiv ℝ A z₀) ∧
      (∀ᶠ z in 𝓝 z₀, ∃ t : ℝ, Circle.exp t = Circle.exp z.arg ∧
        A z = (a + σ * t, b + σ' * ‖z‖)) ∧
      (z₀ ∈ Complex.slitPlane → ∀ z, A z = (a + σ * z.arg, b + σ' * ‖z‖)) := by
  classical
  set α : ℂ → ℝ := if z₀ ∈ Complex.slitPlane then Complex.arg else
    fun z => Complex.arg (z * z₀⁻¹) + z₀.arg with hαdef
  have hunit : ∀ z : ℂ, z ≠ 0 → (‖z‖ : ℂ) * Complex.exp (α z * Complex.I) = z := fun z hz => by
    rw [hαdef]
    split_ifs with h
    · exact Complex.norm_mul_exp_arg_mul_I z
    · have e : ∀ w : ℂ, w ≠ 0 → Complex.exp (w.arg * Complex.I) = w / (‖w‖ : ℂ) := fun w hw =>
        (eq_div_iff (by simpa using hw)).2
          ((mul_comm _ _).trans (Complex.norm_mul_exp_arg_mul_I w))
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, e z₀ hz₀,
        e _ (mul_ne_zero hz (inv_ne_zero hz₀)), norm_mul, norm_inv]
      push_cast
      have : (‖z₀‖ : ℂ) ≠ 0 := by simpa using hz₀
      have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
      field_simp
  have hexp : ∀ z : ℂ, z ≠ 0 → Circle.exp (α z) = Circle.exp z.arg := fun z hz => Circle.ext <| by
    simp only [Circle.coe_exp]
    exact mul_left_cancel₀ (show (‖z‖ : ℂ) ≠ 0 by simpa using hz)
      ((hunit z hz).trans (Complex.norm_mul_exp_arg_mul_I z).symm)
  have hα0 : α z₀ = z₀.arg := by
    rw [hαdef]
    split_ifs <;> simp [mul_inv_cancel₀ hz₀]
  have hα : ContDiffAt ℝ ∞ α z₀ := by
    rw [hαdef]
    split_ifs with h
    · exact Manifold.contDiffAt_arg h
    · refine ((Manifold.contDiffAt_arg ?_).comp (g := Complex.arg) (f := fun z : ℂ => z * z₀⁻¹) z₀
        (contDiff_id.mul contDiff_const).contDiffAt).add contDiffAt_const
      rw [mul_inv_cancel₀ hz₀]
      exact Complex.one_mem_slitPlane
  set A : ℂ → ℝ × ℝ := fun z => (a + σ * α z, b + σ' * ‖z‖)
  have hA : ContDiffAt ℝ ∞ A z₀ :=
    (contDiffAt_const.add (contDiffAt_const.mul hα)).prodMk
      (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_norm ℝ hz₀)))
  set q : ℝ × ℝ → ℂ := fun p =>
    (((p.2 - b) / σ' : ℝ) : ℂ) * Complex.exp (((p.1 - a) / σ : ℝ) * Complex.I)
  have hq : ContDiff ℝ ∞ q :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const _)).mul
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)).mul
        contDiff_const).cexp
  have hne : ∀ᶠ z in 𝓝 z₀, z ≠ 0 := isOpen_ne.mem_nhds hz₀
  have hinv : q ∘ A =ᶠ[𝓝 z₀] id := hne.mono fun z hz => by
    simp only [q, A, comp_apply, id, add_sub_cancel_left, mul_div_cancel_left₀ _ hσ,
      mul_div_cancel_left₀ _ hσ']
    exact hunit z hz
  have hd : (fderiv ℝ q (A z₀)).comp (fderiv ℝ A z₀) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp z₀ (hq.differentiable (by simp) _) (hA.differentiableAt (by simp)),
      hinv.fderiv_eq, fderiv_id]
  refine ⟨A, hA, by simp only [A, hα0], fun u v huv => ?_,
    hne.mono fun z hz => ⟨α z, hexp z hz, rfl⟩, fun h z => by simp [A, hαdef, h]⟩
  have h2 := fun w => DFunLike.congr_fun hd w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rw [← h2 u, ← h2 v, huv]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- A local diffeomorphism after smooth coordinates with injective differential is smooth with
injective differential. -/
theorem smoothAt_of_coordinates {F : ℂ → S} {Φ : ℝ × ℝ → S} {A : ℂ → ℝ × ℝ} {z₀ : ℂ}
    (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Φ (A z₀)) (hA : ContDiffAt ℝ ∞ A z₀)
    (hAd : Injective (fderiv ℝ A z₀)) (hF : F =ᶠ[𝓝 z₀] Φ ∘ A) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z₀ ∧ Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z₀) := by
  refine ⟨(hΦ.contMDiffAt.comp z₀ hA.contMDiffAt).congr_of_eventuallyEq hF, ?_⟩
  rw [hF.mfderiv_eq, mfderiv_comp z₀ (hΦ.contMDiffAt.mdifferentiableAt (by simp))
    (hA.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  exact (hΦ.bijective_mfderiv (by simp)).1.comp hAd

variable (G : n → ℝ × ℝ → S) (ψ : ℝ × ℝ → S) (s j : n) (u₀ w₀ δ : ℝ)

/-- The band of `s`, the path and the band of `j` in annular coordinates. -/
def sumChart (z : ℂ) : S :=
  if ‖z‖ - 5 ≤ δ then G s (u₀ + z.arg, ‖z‖ - 5)
  else if 1 - δ ≤ ‖z‖ - 5 then G j (w₀ - z.arg, 6 - ‖z‖) else ψ (z.arg, ‖z‖ - 5)

/-- The domain of the chart: two rings and a sector between them. -/
def sumDomain : Set ℂ :=
  {z | |‖z‖ - 5| < δ} ∪ {z | |‖z‖ - 6| < δ} ∪
    {z | z ∈ Complex.slitPlane ∧ |z.arg| < δ ∧ ‖z‖ ∈ Ioo 5 6}

variable {G ψ s j u₀ w₀ δ} {K B : Set S} {z : ℂ}

/-- The domain is open. -/
theorem isOpen_sumDomain : IsOpen (sumDomain δ) := by
  refine ((isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const).union
    (isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const)).union ?_
  have h : IsOpen (Complex.slitPlane ∩ (fun z : ℂ => (|z.arg|, ‖z‖)) ⁻¹' (Iio δ ×ˢ Ioo 5 6)) :=
    (continuousOn_of_forall_continuousAt fun z hz =>
      ((Complex.continuousAt_arg hz).abs).prodMk continuous_norm.continuousAt).isOpen_inter_preimage
      Complex.isOpen_slitPlane (isOpen_Iio.prod isOpen_Ioo)
  simpa [Set.preimage, Set.inter_def] using h

section

variable (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
include hψ

/-- The points of the domain are not zero, and off the two rings they lie in the sector. -/
theorem sumDomain_cases (hz : z ∈ sumDomain δ) :
    z ≠ 0 ∧ |‖z‖ - 5| ≤ δ ∨ z ≠ 0 ∧ δ < ‖z‖ - 5 ∧ |6 - ‖z‖| ≤ δ ∨
      z ≠ 0 ∧ δ < ‖z‖ - 5 ∧ ‖z‖ - 5 < 1 - δ ∧ |z.arg| < δ := by
  have h3 := hψ.lt
  simp only [sumDomain, mem_union, mem_ofPred_eq] at hz
  have h0 : z ≠ 0 := by
    rintro rfl
    rcases hz with (h | h) | ⟨h, -⟩
    · simp at h; linarith
    · simp at h; linarith
    · exact Complex.slitPlane_ne_zero h rfl
  rcases le_or_gt (‖z‖ - 5) δ with h1 | h1
  · refine .inl ⟨h0, abs_le.2 ⟨?_, h1⟩⟩
    rcases hz with (h | h) | ⟨-, -, h⟩
    · exact (abs_lt.1 h).1.le
    · linarith [(abs_lt.1 h).1, hψ.pos]
    · linarith [h.1, hψ.pos]
  rcases le_or_gt (1 - δ) (‖z‖ - 5) with h2 | h2
  · refine .inr (.inl ⟨h0, h1, abs_le.2 ⟨?_, by linarith⟩⟩)
    rcases hz with (h | h) | ⟨-, -, h⟩
    · linarith [(abs_lt.1 h).2]
    · linarith [(abs_lt.1 h).2]
    · linarith [h.2, hψ.pos]
  · refine .inr (.inr ⟨h0, h1, h2, ?_⟩)
    rcases hz with (h | h) | ⟨-, h, -⟩
    · linarith [(abs_lt.1 h).2]
    · linarith [(abs_lt.1 h).1]
    · exact h

omit hψ [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The chart near the inner ring. -/
theorem sumChart_inner (h : ‖z‖ - 5 ≤ δ) :
    sumChart G ψ s j u₀ w₀ δ z = G s (u₀ + z.arg, ‖z‖ - 5) :=
  if_pos h

/-- The chart near the outer ring. -/
theorem sumChart_outer (h : |6 - ‖z‖| ≤ δ) :
    sumChart G ψ s j u₀ w₀ δ z = G j (w₀ - z.arg, 6 - ‖z‖) := by
  have := hψ.lt
  rw [sumChart, if_neg (by linarith [(abs_le.1 h).2]), if_pos (by linarith [(abs_le.1 h).2])]

/-- The chart on the sector is the path. -/
theorem sumChart_path (hx : |z.arg| ≤ δ) (hy : ‖z‖ - 5 ∈ Icc (0 : ℝ) 1) :
    sumChart G ψ s j u₀ w₀ δ z = ψ (z.arg, ‖z‖ - 5) := by
  unfold sumChart
  split_ifs with h1 h2
  · exact (hψ.apply_start _ _ hx (abs_le.2 ⟨by linarith [hy.1, hψ.pos], h1⟩)).symm
  · have := hψ.apply_end z.arg (6 - ‖z‖) hx (abs_le.2 ⟨by linarith [hy.2, hψ.pos], by linarith⟩)
    rw [show (1 : ℝ) - (6 - ‖z‖) = ‖z‖ - 5 by ring] at this
    exact this.symm
  · rfl

variable (hG : IsBandFamily K G)
include hG

/-- **The chart is smooth with injective differential.** -/
theorem sumChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sumChart G ψ s j u₀ w₀ δ) (sumDomain δ) ∧
      ∀ z ∈ sumDomain δ,
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumChart G ψ s j u₀ w₀ δ) z) := by
  have h3 := hψ.lt
  suffices key : ∀ z ∈ sumDomain δ,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (sumChart G ψ s j u₀ w₀ δ) z ∧
        Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumChart G ψ s j u₀ w₀ δ) z) from
    ⟨fun z hz => (key z hz).1.contMDiffWithinAt, fun z hz => (key z hz).2⟩
  intro z₀ hz₀
  have hper : ∀ (k : n) (y : ℝ) {t t' : ℝ}, Circle.exp t = Circle.exp t' →
      G k (t, y) = G k (t', y) := fun k y _ _ h =>
    Manifold.eq_of_circleExp_eq (γ := fun u => G k (u, y)) (fun u => (hG.isBand k).periodic u y) h
  have hz0 : z₀ ≠ 0 := by
    rcases sumDomain_cases hψ hz₀ with h | h | h <;> exact h.1
  simp only [sumDomain, mem_union, mem_ofPred_eq] at hz₀
  rcases hz₀ with (h | h) | ⟨hs, hx, hy⟩
  · obtain ⟨A, hA, hA0, hAd, hev, -⟩ :=
      exists_polarLift hz0 u₀ (-5) one_ne_zero one_ne_zero (σ := 1) (σ' := 1)
    refine smoothAt_of_coordinates ((hG.isBand s).isLocalDiffeomorphAt _ ?_) hA hAd ?_
    · rw [hA0]
      show |-5 + 1 * ‖z₀‖| < 1
      rw [one_mul, neg_add_eq_sub]
      linarith
    · filter_upwards [hev, (isOpen_lt ((continuous_norm.sub continuous_const).abs)
        continuous_const).mem_nhds h] with z ⟨t, ht, hAz⟩ hz
      rw [comp_apply, hAz, sumChart_inner (abs_lt.1 hz).2.le, one_mul, one_mul, neg_add_eq_sub]
      exact hper s _ (by rw [Circle.exp_add, Circle.exp_add, ht])
  · obtain ⟨A, hA, hA0, hAd, hev, -⟩ :=
      exists_polarLift hz0 w₀ 6 (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)
        (σ := -1) (σ' := -1)
    refine smoothAt_of_coordinates ((hG.isBand j).isLocalDiffeomorphAt _ ?_) hA hAd ?_
    · rw [hA0]
      show |6 + -1 * ‖z₀‖| < 1
      rw [neg_one_mul, ← sub_eq_add_neg, abs_sub_comm]
      linarith
    · filter_upwards [hev, (isOpen_lt ((continuous_norm.sub continuous_const).abs)
        continuous_const).mem_nhds h] with z ⟨t, ht, hAz⟩ hz
      rw [comp_apply, hAz, sumChart_outer hψ (by rw [abs_sub_comm]; exact hz.le), neg_one_mul,
        neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg]
      exact hper j _ (by rw [Circle.exp_sub, Circle.exp_sub, ht])
  · obtain ⟨A, hA, hA0, hAd, -, hev⟩ :=
      exists_polarLift hz0 0 (-5) one_ne_zero one_ne_zero (σ := 1) (σ' := 1)
    obtain ⟨U, hU, hbox, -, -, hloc⟩ := hψ.chart
    refine smoothAt_of_coordinates (hloc _ (hbox ?_)) hA hAd ?_
    · rw [hA0]
      simp only [zero_add, one_mul, neg_add_eq_sub]
      exact ⟨abs_le.1 hx.le, by linarith [hy.1], by linarith [hy.2]⟩
    · have hnhds : Complex.slitPlane ∩ (fun z : ℂ => (|z.arg|, ‖z‖)) ⁻¹' (Iio δ ×ˢ Ioo 5 6)
          ∈ 𝓝 z₀ :=
        ((continuousOn_of_forall_continuousAt fun z hz => ((Complex.continuousAt_arg hz).abs).prodMk
          continuous_norm.continuousAt).isOpen_inter_preimage Complex.isOpen_slitPlane
          (isOpen_Iio.prod isOpen_Ioo)).mem_nhds ⟨hs, hx, hy⟩
      filter_upwards [hnhds] with z hz
      obtain ⟨-, hzx, hzy⟩ := hz
      rw [comp_apply, hev hs, zero_add, one_mul, one_mul, neg_add_eq_sub]
      exact sumChart_path hψ (le_of_lt hzx) ⟨by linarith [hzy.1], by linarith [hzy.2]⟩

/-- **Meetings with the middle of a band**: only in the two rings, at the same place. -/
theorem sumChart_band (hz : z ∈ sumDomain δ) {k : n} {p : ℝ × ℝ} (hp : |p.2| ≤ δ)
    (h : sumChart G ψ s j u₀ w₀ δ z = G k p) :
    (k = s ∧ ‖z‖ - 5 = p.2 ∧ Circle.exp p.1 = Circle.exp (u₀ + z.arg)) ∨
      k = j ∧ 6 - ‖z‖ = p.2 ∧ Circle.exp p.1 = Circle.exp (w₀ - z.arg) := by
  have h3 := hψ.lt
  have hp1 : |p.2| < 1 := by linarith
  have hexp : ∀ {l : n} {q : ℝ × ℝ}, |q.2| < 1 → G l q = G k p →
      k = l ∧ q.2 = p.2 ∧ Circle.exp p.1 = Circle.exp q.1 := fun {l q} hq e => by
    obtain rfl := hG.eq_of_apply_eq l k q p hq hp1 e
    obtain ⟨h2, m, hm⟩ := (hG.isBand l).injective q p hq hp1 e
    exact ⟨rfl, h2, (Circle.exp_eq_exp.2 ⟨m, by linarith⟩).symm⟩
  rcases sumDomain_cases hψ hz with ⟨-, h1⟩ | ⟨-, -, h2⟩ | ⟨-, h1, h2, hx⟩
  · rw [sumChart_inner (abs_le.1 h1).2] at h
    exact .inl (hexp (show |‖z‖ - 5| < 1 by linarith) h)
  · rw [sumChart_outer hψ h2] at h
    exact .inr (hexp (show |6 - ‖z‖| < 1 by linarith) h)
  · rw [sumChart_path hψ hx.le ⟨by linarith [hψ.pos], by linarith [hψ.pos]⟩] at h
    exact absurd h (hψ.apply_between _ _ hx.le h1 h2 k p hp)

omit hG hψ [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Two points of the plane with the same norm and angle modulo periods are equal. -/
theorem eq_of_norm_arg {z z' : ℂ} (hn : ‖z‖ = ‖z'‖)
    (ha : Circle.exp z.arg = Circle.exp z'.arg) : z = z' := by
  rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', hn]
  simpa [Circle.coe_exp] using congrArg (fun u : Circle => (‖z'‖ : ℂ) * (u : ℂ)) ha

/-- **The chart is injective.** -/
theorem injOn_sumChart : InjOn (sumChart G ψ s j u₀ w₀ δ) (sumDomain δ) := by
  intro z hz z' hz' h
  have h3 := hψ.lt
  have key : ∀ {a b : ℂ}, a ∈ sumDomain δ → b ∈ sumDomain δ →
      sumChart G ψ s j u₀ w₀ δ a = sumChart G ψ s j u₀ w₀ δ b →
      (|‖b‖ - 5| ≤ δ ∨ |6 - ‖b‖| ≤ δ) → a = b := by
    intro a b ha hb hab hcase
    rcases hcase with h1 | h2
    · rw [sumChart_inner (z := b) (abs_le.1 h1).2] at hab
      rcases sumChart_band hψ hG ha h1 hab with ⟨-, hn, he⟩ | ⟨hk, -⟩
      · simp only [Circle.exp_add] at he
        exact eq_of_norm_arg (by simp only at hn; linarith) (mul_left_cancel he).symm
      · exact absurd hk hψ.ne
    · rw [sumChart_outer hψ (z := b) h2] at hab
      rcases sumChart_band hψ hG ha h2 hab with ⟨hk, -⟩ | ⟨-, hn, he⟩
      · exact absurd hk.symm hψ.ne
      · simp only [Circle.exp_sub] at he
        exact eq_of_norm_arg (by simp only at hn; linarith) (div_right_injective he).symm
  rcases sumDomain_cases hψ hz' with ⟨-, h1⟩ | ⟨-, -, h2⟩ | ⟨-, h1', h2', hx'⟩
  · exact key hz hz' h (.inl h1)
  · exact key hz hz' h (.inr h2)
  rcases sumDomain_cases hψ hz with ⟨-, h1⟩ | ⟨-, -, h2⟩ | ⟨-, h1, h2, hx⟩
  · exact (key hz' hz h.symm (.inl h1)).symm
  · exact (key hz' hz h.symm (.inr h2)).symm
  rw [sumChart_path hψ hx.le ⟨by linarith [hψ.pos], by linarith [hψ.pos]⟩,
    sumChart_path hψ hx'.le ⟨by linarith [hψ.pos], by linarith [hψ.pos]⟩] at h
  obtain ⟨U, -, hbox, -, hinj, -⟩ := hψ.chart
  have e := hinj (hbox ⟨abs_le.1 hx.le, by linarith [hψ.pos], by linarith [hψ.pos]⟩)
    (hbox ⟨abs_le.1 hx'.le, by linarith [hψ.pos], by linarith [hψ.pos]⟩) h
  exact eq_of_norm_arg (by linarith [congrArg Prod.snd e])
    (congrArg Circle.exp (congrArg Prod.fst e))

/-- The chart misses what the bands and the path avoid. -/
theorem sumChart_notMem (hψK : Disjoint (pathRect ψ δ 1) K) (hz : z ∈ sumDomain δ) :
    sumChart G ψ s j u₀ w₀ δ z ∉ K := by
  have h3 := hψ.lt
  rcases sumDomain_cases hψ hz with ⟨-, h1⟩ | ⟨-, -, h2⟩ | ⟨-, h1, h2, hx⟩
  · rw [sumChart_inner (abs_le.1 h1).2]
    exact hG.notMem s _ (show |‖z‖ - 5| < 1 by linarith)
  · rw [sumChart_outer hψ h2]
    exact hG.notMem j _ (show |6 - ‖z‖| < 1 by linarith)
  · rw [sumChart_path hψ hx.le ⟨by linarith [hψ.pos], by linarith [hψ.pos]⟩]
    exact disjoint_left.1 hψK
      ⟨_, ⟨abs_le.1 hx.le, by linarith [hψ.pos], by linarith [hψ.pos]⟩, rfl⟩

end

end FloerTheory.BorderedUniqueness.Lower

end

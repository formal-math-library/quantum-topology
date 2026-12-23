/-
Functions on a manifold which are changed in a chart.
-/
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Functions changed in a chart

A function on a manifold is replaced by another one in a ball of a chart. Where the two functions
are mixed they have the same signs, so the zeros of the new function are regular if those of the old
ones are.

## Main definitions

* `chartMix ψ b f h`: the function `h`, replaced by the function `f` of the chart `ψ` where the
  cut-off `b` is `1`.

## Main results

* `exists_pos_smul_mfderiv`: functions with the same signs near a common regular zero have
  positively proportional differentials there.
* `contMDiff_chartMix`, `mfderiv_chartMix_ne_zero`: the new function is smooth, with regular zeros.
-/

open Set Filter Metric Kuperberg
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {ψ : OpenPartialHomeomorph M E} {f f' : M → ℝ} {p : M} {y : E}

/-- **Functions with the same signs near a common regular zero** have positively proportional
differentials there. -/
theorem exists_pos_smul_mfderiv (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p)
    (hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f' p)
    (hs : ∀ᶠ q in 𝓝 p, SignType.sign (f' q) = SignType.sign (f q)) (hp : f p = 0)
    (hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p ≠ 0) (hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f' p ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f' p = r • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p := by
  classical
  let f'' : M → ℝ := fun q => if SignType.sign (f' q) = SignType.sign (f q) then f' q else f q
  have h1 : f'' =ᶠ[𝓝 p] f' := hs.mono fun q hq => if_pos hq
  have h2 : ∀ q, SignType.sign (f'' q) = SignType.sign (f q) := fun q => by
    by_cases hq : SignType.sign (f' q) = SignType.sign (f q)
    · rw [show f'' q = f' q from if_pos hq, hq]
    · rw [show f'' q = f q from if_neg hq]
  have hle : ∀ q, f q ≤ 0 ↔ f'' q ≤ 0 := fun q => by
    rw [← sign_nonpos_iff, ← h2, sign_nonpos_iff]
  have hge : ∀ q, 0 ≤ f q ↔ 0 ≤ f'' q := fun q => by
    rw [← sign_nonneg_iff, ← h2, sign_nonneg_iff]
  exact exists_pos_smul_of_hasMFDerivAt (E := E) (f' := f'') hf.hasMFDerivAt
    (hf'.hasMFDerivAt.congr_of_eventuallyEq h1) (Set.ext hle) (Set.ext hge) hp hd hd'

/-- The differential of a function in a chart. -/
theorem fderiv_comp_chart_symm [IsManifold 𝓘(ℝ, E) ∞ M]
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hy : y ∈ ψ.target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (ψ.symm y)) (v : E) :
    fderiv ℝ (fun z => f (ψ.symm z)) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (ψ.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm y v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp y hf h1
  rw [← mfderiv_eq_fderiv]
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h2

/-- A function is critical on the manifold where it is so in the chart. -/
theorem mfderiv_eq_zero_of_chart [IsManifold 𝓘(ℝ, E) ∞ M]
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hy : y ∈ ψ.target)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (ψ.symm y))
    (h0 : fderiv ℝ (fun z => f (ψ.symm z)) y = 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (ψ.symm y) = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (ψ.symm y) :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds (ψ.map_target hy))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm y :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h3 : f =ᶠ[𝓝 (ψ.symm y)] (fun z => f (ψ.symm z)) ∘ ψ := by
    filter_upwards [ψ.open_source.mem_nhds (ψ.map_target hy)] with q hq
    rw [Function.comp_apply, ψ.left_inv hq]
  have h4 : HasFDerivAt (fun z => f (ψ.symm z)) (0 : E →L[ℝ] ℝ) (ψ (ψ.symm y)) := by
    rw [ψ.right_inv hy, ← h0]
    exact (hf.comp y h2).differentiableAt.hasFDerivAt
  exact ((h4.hasMFDerivAt.comp (ψ.symm y) h1.hasMFDerivAt).congr_of_eventuallyEq h3).mfderiv.trans
    (ContinuousLinearMap.zero_comp _)

variable {K : Set E} {b u : E → ℝ} {h : M → ℝ}

open Classical in
/-- The function `h`, replaced by the function `u` of the chart `ψ` where the cut-off `b` is `1`. -/
def chartMix (ψ : OpenPartialHomeomorph M E) (b u : E → ℝ) (h : M → ℝ) (p : M) : ℝ :=
  if p ∈ ψ.source then b (ψ p) * u (ψ p) + (1 - b (ψ p)) * h p else h p

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- The values in the chart. -/
theorem chartMix_symm (hy : y ∈ ψ.target) :
    chartMix ψ b u h (ψ.symm y) = b y * u y + (1 - b y) * h (ψ.symm y) := by
  rw [chartMix, if_pos (ψ.map_target hy), ψ.right_inv hy]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- The values off the support of the cut-off. -/
theorem chartMix_of_notMem (hb : ∀ y ∉ K, b y = 0) (hp : p ∉ ψ.symm '' K) :
    chartMix ψ b u h p = h p := by
  rw [chartMix]
  split_ifs with h1
  · rw [hb _ fun h2 => hp ⟨_, h2, ψ.left_inv h1⟩]
    ring
  · rfl

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- The sign does not depend on the cut-off where the two functions have the same sign. -/
theorem sign_chartMix (hy : y ∈ ψ.target) (h0 : 0 ≤ b y) (h1 : b y ≤ 1)
    (hs : b y = 1 ∨ SignType.sign (h (ψ.symm y)) = SignType.sign (u y)) :
    SignType.sign (chartMix ψ b u h (ψ.symm y)) = SignType.sign (u y) := by
  rw [chartMix_symm hy]
  rcases hs with hs | hs
  · rw [hs, one_mul, sub_self, zero_mul, add_zero]
  · rcases lt_trichotomy (u y) 0 with h2 | h2 | h2
    · have h3 : h (ψ.symm y) < 0 := by rwa [← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff]
      rw [sign_neg h2, sign_eq_neg_one_iff]
      rcases h0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_neg_of_pos_of_neg h4 h2, mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 h3).le]
    · have h3 : h (ψ.symm y) = 0 := by rwa [← sign_eq_zero_iff, hs, sign_eq_zero_iff]
      rw [h2, h3, mul_zero, mul_zero, add_zero]
    · have h3 : 0 < h (ψ.symm y) := by rwa [← sign_eq_one_iff, hs, sign_eq_one_iff]
      rw [sign_pos h2, sign_eq_one_iff]
      rcases h0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 h1) h3.le]

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- The new function is continuous. -/
theorem continuous_chartMix [T2Space M] (hK : IsCompact K) (hKψ : K ⊆ ψ.target) (hb : Continuous b)
    (hbK : ∀ y ∉ K, b y = 0) (hu : Continuous u) (hh : Continuous h) :
    Continuous (chartMix ψ b u h) := continuous_iff_continuousAt.2 fun p => by
  by_cases hp : p ∈ ψ.source
  · have h1 := ψ.continuousAt hp
    have h2 : ContinuousAt (fun q => b (ψ q)) p := hb.continuousAt.comp h1
    refine ((h2.mul (hu.continuousAt.comp h1)).add ((continuousAt_const (y := (1 : ℝ)).sub h2).mul
      hh.continuousAt)).congr ?_
    filter_upwards [ψ.open_source.mem_nhds hp] with q hq
    exact (if_pos hq).symm
  · have hc : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKψ)).isClosed
    refine hh.continuousAt.congr ?_
    filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨y, hy, e⟩ => hp (e ▸ ψ.map_target (hKψ hy))]
      with q hq
    exact (chartMix_of_notMem hbK hq).symm

/-- **The new function is smooth.** -/
theorem contMDiff_chartMix [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hK : IsCompact K) (hKψ : K ⊆ ψ.target) (hb : ContDiff ℝ ∞ b) (hbK : ∀ y ∉ K, b y = 0)
    (hu : ContDiff ℝ ∞ u) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (chartMix ψ b u h) := fun p => by
  by_cases hp : p ∈ ψ.source
  · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ p :=
      (contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hp)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q => b (ψ q)) p :=
      hb.contMDiff.contMDiffAt.comp p h1
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q => u (ψ q)) p :=
      hu.contMDiff.contMDiffAt.comp p h1
    refine ((h2.smul h3).add ((contMDiffAt_const (c := (1 : ℝ)).sub h2).smul
      hh.contMDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hp] with q hq
    exact if_pos hq
  · have hc : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKψ)).isClosed
    refine hh.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨y, hy, e⟩ => hp (e ▸ ψ.map_target (hKψ hy))]
      with q hq
    exact chartMix_of_notMem hbK hq

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The zeros of the new function are regular**, if the two functions have the same signs where
they are mixed. -/
theorem mfderiv_chartMix_ne_zero [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hK : IsCompact K) (hKψ : K ⊆ ψ.target) (hb : ContDiff ℝ ∞ b) (hbK : ∀ y ∉ K, b y = 0)
    (hb1 : ∀ y, 0 ≤ b y ∧ b y ≤ 1) (hu : ContDiff ℝ ∞ u) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h)
    (hureg : ∀ y ∈ K, u y = 0 → fderiv ℝ u y ≠ 0)
    (hreg : ∀ p, h p = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hs : ∀ y ∈ K, (∀ᶠ z in 𝓝 y, b z = 1) ∨
      ∀ᶠ z in 𝓝 y, SignType.sign (h (ψ.symm z)) = SignType.sign (u z))
    (hp : chartMix ψ b u h p = 0) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (chartMix ψ b u h) p ≠ 0 := by
  intro h0
  by_cases hpK : p ∈ ψ.symm '' K
  · obtain ⟨y, hy, rfl⟩ := hpK
    have hyψ := hKψ hy
    have hc := (contMDiff_chartMix hψ hK hKψ hb hbK hu hh).mdifferentiableAt (x := ψ.symm y)
      (by simp)
    have hU : fderiv ℝ (fun z => chartMix ψ b u h (ψ.symm z)) y = 0 :=
      ContinuousLinearMap.ext fun v => by
        rw [fderiv_comp_chart_symm hψ hyψ hc, h0]
        rfl
    have hUb : (fun z => chartMix ψ b u h (ψ.symm z)) =ᶠ[𝓝 y]
        fun z => b z * u z + (1 - b z) * h (ψ.symm z) := by
      filter_upwards [ψ.open_target.mem_nhds hyψ] with z hz
      exact chartMix_symm hz
    rw [hUb.fderiv_eq] at hU
    have hdu := hu.differentiable (by simp) y
    rcases hs y hy with hb' | hs
    · -- the new function is the function of the chart
      have h1 : (fun z => b z * u z + (1 - b z) * h (ψ.symm z)) =ᶠ[𝓝 y] u := hb'.mono fun z hz => by
        simp only [hz, one_mul, sub_self, zero_mul, add_zero]
      rw [h1.fderiv_eq] at hU
      exact hureg y hy ((h1.eq_of_nhds).symm.trans ((hUb.eq_of_nhds).symm.trans hp)) hU
    · -- the two functions have the same signs
      have hu0 : u y = 0 := by
        rw [← sign_eq_zero_iff, ← sign_chartMix hyψ (hb1 y).1 (hb1 y).2 (.inr hs.self_of_nhds), hp,
          sign_zero]
      have hh0 : h (ψ.symm y) = 0 := by
        rw [← sign_eq_zero_iff, hs.self_of_nhds, hu0, sign_zero]
      have hdh := hh.mdifferentiableAt (x := ψ.symm y) (by simp)
      have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm y :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
          (ψ.open_target.mem_nhds hyψ)).mdifferentiableAt (by simp)
      have hdv : DifferentiableAt ℝ (fun z => h (ψ.symm z)) y :=
        (hdh.comp y hψd).differentiableAt
      obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (M := E) hdu.mdifferentiableAt
        hdv.mdifferentiableAt hs hu0 (by rw [mfderiv_eq_fderiv]; exact hureg y hy hu0) fun h3 =>
          hreg _ hh0 (mfderiv_eq_zero_of_chart hψ hyψ hdh (mfderiv_eq_fderiv.symm.trans h3))
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at e
      have h1 := ((hb.differentiable (by simp) y).hasFDerivAt.mul hdu.hasFDerivAt).add
        (((hb.differentiable (by simp) y).hasFDerivAt.const_sub 1).mul hdv.hasFDerivAt)
      have h2 : (b y + (1 - b y) * r) • fderiv ℝ u y = 0 := by
        refine Eq.trans ?_ (h1.fderiv.symm.trans hU)
        rw [e, hu0, hh0, zero_smul, zero_smul, add_zero, add_zero, add_smul, mul_smul]
        rfl
      refine hureg y hy hu0 ((smul_eq_zero.1 h2).resolve_left ?_)
      have h3 := mul_nonneg (sub_nonneg.2 (hb1 y).2) hr.le
      rcases (hb1 y).1.eq_or_lt with h4 | h4
      · rw [← h4]
        simpa using hr.ne'
      · exact (add_pos_of_pos_of_nonneg h4 h3).ne'
  · have hc : IsClosed (ψ.symm '' K) :=
      (hK.image_of_continuousOn (ψ.continuousOn_symm.mono hKψ)).isClosed
    have h1 : chartMix ψ b u h =ᶠ[𝓝 p] h := by
      filter_upwards [hc.isOpen_compl.mem_nhds hpK] with q hq
      exact chartMix_of_notMem hbK hq
    rw [h1.mfderiv_eq] at h0
    exact hreg p (h1.eq_of_nhds ▸ hp) h0

end FurtherProofs.KuperbergFramed

end

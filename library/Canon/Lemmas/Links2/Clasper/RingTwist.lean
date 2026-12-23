/-
One full twist of the chart of a leaf about the circle of radius `2`.
-/
import Canon.Lemmas.Clasper.TwistedYLeaf

/-!
# A full twist of a leaf about the circle of radius `2`

In the half of the chart domain of a leaf away from the band, the map `Clasper.ringTwist`
multiplies, in each half plane bounded by the vertical axis, the displacement from the circle of
radius `2` by the multiplier `Clasper.twistMultiplier`, which makes one full turn. It fixes the
circle and turns the standard annulus once about it.

## Main results

* `Clasper.ringTwist_mem`, `Clasper.injOn_ringTwist`, `Clasper.contMDiffOn_ringTwist`,
  `Clasper.preservesAt_ringTwist`: it is an orientation-preserving smooth embedding of the chart
  domain of a leaf into itself; `Clasper.ringTwist_of_mem_stdStrip`: it fixes the box around the
  band.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The displacement of a point from the circle of radius `2`, in its half plane about the axis. -/
def ringDisplacement (p : ℝ × ℂ) : ℂ := ⟨‖p.2‖ - 2, p.1⟩

/-- The map that multiplies the displacements from the circle of radius `2` by the values of `m` at
the sines of the angles of the half planes. -/
def ringMul (m : ℝ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((m (planeDirection p.2).im * ringDisplacement p).im,
    ((2 + (m (planeDirection p.2).im * ringDisplacement p).re : ℝ) : ℂ) * planeDirection p.2)

theorem ringMul_of_eq_one {m : ℝ → ℂ} {p : ℝ × ℂ} (hp : p.2 ≠ 0)
    (hm : m (planeDirection p.2).im = 1) : ringMul m p = p := by
  rw [ringMul, hm, one_mul]
  refine Prod.ext rfl ?_
  show ((2 + (‖p.2‖ - 2) : ℝ) : ℂ) * planeDirection p.2 = p.2
  rw [add_sub_cancel, norm_mul_planeDirection hp]

theorem ringMul_ringMul (m n : ℝ → ℂ) {p : ℝ × ℂ} (hp : p.2 ≠ 0)
    (hpos : 0 < 2 + (m (planeDirection p.2).im * ringDisplacement p).re) :
    ringMul n (ringMul m p) = ringMul (fun s => n s * m s) p := by
  set e := planeDirection p.2 with he
  set z := m e.im * ringDisplacement p with hz
  have hdir : planeDirection (ringMul m p).2 = e := planeDirection_mul (norm_planeDirection hp) hpos
  have hnorm : ‖(ringMul m p).2‖ = 2 + z.re := by
    show ‖((2 + z.re : ℝ) : ℂ) * e‖ = _
    rw [norm_mul, he, norm_planeDirection hp, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  have hd : ringDisplacement (ringMul m p) = z := by
    rw [ringDisplacement, hnorm]
    exact Complex.ext (add_sub_cancel_left _ _) rfl
  show ((n _ * _).im, _) = _
  rw [hdir, hd, hz, ← mul_assoc]
  rfl

theorem contDiffAt_ringMul {m : ℝ → ℂ} (hm : ContDiff ℝ ∞ m) {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (ringMul m) p := by
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p := contDiffAt_snd.norm ℝ hp
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => planeDirection q.2) p := by
    have h : (fun q : ℝ × ℂ => planeDirection q.2) = fun q => (‖q.2‖⁻¹ : ℝ) • q.2 := by
      funext q
      rw [planeDirection, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    rw [h]
    exact (hn.inv (norm_ne_zero_iff.2 hp)).smul contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (planeDirection q.2).im) p :=
    Complex.imCLM.contDiff.contDiffAt.comp p he
  have hD : ContDiffAt ℝ ∞ ringDisplacement p := by
    have h : ringDisplacement = fun q => ((‖q.2‖ - 2 : ℝ) : ℂ) + ((q.1 : ℝ) : ℂ) * Complex.I := by
      funext q
      exact Complex.mk_eq_add_mul_I _ _
    rw [h]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p (hn.sub contDiffAt_const)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).mul contDiffAt_const)
  have hz : ContDiffAt ℝ ∞
      (fun q : ℝ × ℂ => m (planeDirection q.2).im * ringDisplacement q) p :=
    (hm.contDiffAt.comp p hi).mul hD
  exact (Complex.imCLM.contDiff.contDiffAt.comp p hz).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp p hz))).mul he)

/-- One full twist of the chart of a leaf about the circle of radius `2`: the multiplication by
`twistMultiplier` on the half away from the band, the identity on the other half. -/
def ringTwist (p : ℝ × ℂ) : ℝ × ℂ :=
  if p.2.re < 0 then ringMul twistMultiplier p else p

theorem ringTwist_of_re_nonneg {p : ℝ × ℂ} (h : 0 ≤ p.2.re) : ringTwist p = p :=
  if_neg (not_lt.2 h)

theorem ringTwist_of_norm_le {p : ℝ × ℂ} (hp : p.2 ≠ 0) (h : ‖p.2‖ ≤ 2 * |p.2.im|) :
    ringTwist p = p := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [ringTwist, if_pos hre]
    refine ringMul_of_eq_one hp (twistMultiplier_eq_one ?_)
    rw [planeDirection_im, abs_div, abs_norm, le_div_iff₀ (norm_pos_iff.2 hp)]
    linarith
  · exact ringTwist_of_re_nonneg hre

theorem ringTwist_of_mem_stdStrip {p : ℝ × ℂ} (h : p ∈ stdStrip) : ringTwist p = p :=
  ringTwist_of_re_nonneg h.2.1.le

/-- On the half away from the band the twist keeps the half planes and stays in the chart domain. -/
theorem ring_bounds {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : p.2.re < 0) :
    |(twistMultiplier (planeDirection p.2).im * ringDisplacement p).im| < 1 ∧
      2 / 5 < 2 + (twistMultiplier (planeDirection p.2).im * ringDisplacement p).re ∧
      2 + (twistMultiplier (planeDirection p.2).im * ringDisplacement p).re < 3 := by
  obtain ⟨hh, hr⟩ : |p.1| < 1 ∧ ‖p.2‖ < 3 := by
    rcases hp.1 with h | h
    · exact h
    · exact absurd h.2.1 (not_lt.2 hre.le)
  have hlo : 2 / 5 < ‖p.2‖ := hp.2
  set e := planeDirection p.2 with he
  have hre' : (ringDisplacement p).re = ‖p.2‖ - 2 := rfl
  have him' : (ringDisplacement p).im = p.1 := rfl
  obtain ⟨hl1, hl2⟩ := twistFactor_mem e.im
  rw [abs_lt] at hh
  rcases le_or_gt (1 / 4) |e.im| with hs' | hs'
  · rw [twistMultiplier_of_le_abs hs', Complex.im_ofReal_mul, Complex.re_ofReal_mul, hre', him',
      abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · set z := twistMultiplier e.im * ringDisplacement p with hz
    have hzn : ‖z‖ ≤ 2 / 5 := by
      rw [hz, norm_mul, norm_twistMultiplier, twistFactor_of_abs_le hs'.le]
      have h1 := Complex.norm_le_abs_re_add_abs_im (ringDisplacement p)
      have h2 : |(ringDisplacement p).re| ≤ 8 / 5 := by
        rw [hre', abs_le]
        constructor <;> linarith
      have h3 : |(ringDisplacement p).im| ≤ 1 := by
        rw [him', abs_le]
        constructor <;> linarith
      linarith
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hzn)
    exact ⟨((Complex.abs_im_le_norm z).trans hzn).trans_lt (by norm_num), by linarith, by linarith⟩

theorem ringTwist_mem {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    ringTwist p ∈ leafDomain ∧ ((ringTwist p).2.re < 0 ↔ p.2.re < 0) := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [ringTwist, if_pos hre]
    obtain ⟨h1, h2, h3⟩ := ring_bounds hp hre
    have hp0 := snd_ne_zero_of_mem_leafDomain hp
    have hn : ‖(ringMul twistMultiplier p).2‖ =
        2 + (twistMultiplier (planeDirection p.2).im * ringDisplacement p).re := by
      show ‖((_ : ℝ) : ℂ) * planeDirection p.2‖ = _
      rw [norm_mul, norm_planeDirection hp0, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    refine ⟨⟨Or.inl ⟨h1, hn.trans_lt h3⟩, h2.trans_eq hn.symm⟩, iff_of_true ?_ hre⟩
    show (((_ : ℝ) : ℂ) * planeDirection p.2).re < 0
    rw [Complex.re_ofReal_mul, planeDirection_re]
    exact mul_neg_of_pos_of_neg (by linarith) (div_neg_of_neg_of_pos hre (norm_pos_iff.2 hp0))
  · rw [ringTwist_of_re_nonneg hre]
    exact ⟨hp, Iff.rfl⟩

theorem ringMul_inv_ringTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : p.2.re < 0) :
    ringMul (fun s => (twistMultiplier s)⁻¹) (ringTwist p) = p := by
  have hp0 := snd_ne_zero_of_mem_leafDomain hp
  rw [ringTwist, if_pos hre, ringMul_ringMul _ _ hp0
    ((by norm_num : (0 : ℝ) < 2 / 5).trans (ring_bounds hp hre).2.1)]
  exact ringMul_of_eq_one hp0 (inv_mul_cancel₀ (twistMultiplier_ne_zero _))

theorem injOn_ringTwist : InjOn ringTwist leafDomain := by
  intro p hp q hq h
  have hiff : p.2.re < 0 ↔ q.2.re < 0 := by
    rw [← (ringTwist_mem hp).2, ← (ringTwist_mem hq).2, h]
  rcases lt_or_ge p.2.re 0 with hre | hre
  · rw [← ringMul_inv_ringTwist hp hre, ← ringMul_inv_ringTwist hq (hiff.1 hre), h]
  · rwa [ringTwist_of_re_nonneg hre,
      ringTwist_of_re_nonneg (not_lt.1 fun h' => not_lt.2 hre (hiff.2 h'))] at h

/-- Near a point of the chart domain outside the half away from the band the twist is the identity.
-/
theorem eventually_ringTwist_eq_self {p : ℝ × ℂ} (hp : p ∈ leafDomain) (hre : 0 ≤ p.2.re) :
    ringTwist =ᶠ[𝓝 p] id := by
  have hp0 := snd_ne_zero_of_mem_leafDomain hp
  rcases hre.lt_or_eq with h | h
  · filter_upwards [(isOpen_lt continuous_const (Complex.continuous_re.comp
        continuous_snd)).mem_nhds
      (show (0 : ℝ) < (Complex.re ∘ Prod.snd) p from h)] with q hq
    exact ringTwist_of_re_nonneg (le_of_lt hq)
  · have h2 : ‖p.2‖ < 2 * |p.2.im| := by
      have h3 := Complex.norm_le_abs_re_add_abs_im p.2
      rw [← h, abs_zero, zero_add] at h3
      have h4 := norm_pos_iff.2 hp0
      linarith
    have ho : IsOpen {q : ℝ × ℂ | ‖q.2‖ < 2 * |q.2.im| ∧ q.2 ≠ 0} :=
      IsOpen.and (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖) (g := fun q : ℝ × ℂ => 2 * |q.2.im|)
        (by fun_prop) (by fun_prop))
        (isOpen_ne_fun (f := fun q : ℝ × ℂ => q.2) (g := fun _ => (0 : ℂ)) (by fun_prop)
          continuous_const)
    filter_upwards [ho.mem_nhds ⟨h2, hp0⟩] with q hq
    exact ringTwist_of_norm_le hq.2 hq.1.le

theorem contDiffAt_ringTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) : ContDiffAt ℝ ∞ ringTwist p := by
  rcases lt_or_ge p.2.re 0 with hre | hre
  · refine (contDiffAt_ringMul contDiff_twistMultiplier
      (snd_ne_zero_of_mem_leafDomain hp)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (Complex.continuous_re.comp continuous_snd)
      continuous_const).mem_nhds (show (Complex.re ∘ Prod.snd) p < (0 : ℝ) from hre)] with q hq
    exact if_pos hq
  · exact contDiffAt_id.congr_of_eventuallyEq (eventually_ringTwist_eq_self hp hre)

theorem contMDiffOn_ringTwist : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ ringTwist leafDomain :=
  fun _ hp => (contDiffAt_ringTwist hp).contMDiffAt.contMDiffWithinAt

/-- The twist preserves the orientation: its Jacobian determinant is continuous and vanishes nowhere
on the chart domain, which is connected. -/
theorem preservesAt_ringTwist {p : ℝ × ℂ} (hp : p ∈ leafDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) ringTwist
      p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hone' {q : ℝ × ℂ} (hq : q ∈ leafDomain) (hre : 0 ≤ q.2.re) :
      (fderiv ℝ ringTwist q).det = 1 := by
    rw [(eventually_ringTwist_eq_self hq hre).fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]
  have hne : ∀ q ∈ leafDomain, (fderiv ℝ ringTwist q).det ≠ 0 := by
    intro q hq
    rcases lt_or_ge q.2.re 0 with hre | hre
    · have hinv : ContDiff ℝ ∞ fun s => (twistMultiplier s)⁻¹ :=
        contDiff_twistMultiplier.inv twistMultiplier_ne_zero
      have hg := ((contDiffAt_ringMul hinv (snd_ne_zero_of_mem_leafDomain
        (ringTwist_mem hq).1)).differentiableAt (by simp)).hasFDerivAt
      have hf := ((contDiffAt_ringTwist hq).differentiableAt (by simp)).hasFDerivAt
      have heq : (ringMul (fun s => (twistMultiplier s)⁻¹) ∘ ringTwist) =ᶠ[𝓝 q] id := by
        filter_upwards [isOpen_leafDomain.mem_nhds hq,
          (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).mem_nhds
            (show (Complex.re ∘ Prod.snd) q < (0 : ℝ) from hre)] with x hx hxre
        exact ringMul_inv_ringTwist hx hxre
      have h1 := ((hg.comp q hf).congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id q)
      intro h0
      have h2 := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => L.det) h1
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.coe_id, LinearMap.det_id] at h2
      rw [ContinuousLinearMap.det] at h0
      rw [h0, mul_zero] at h2
      exact zero_ne_one h2
    · rw [hone' hq hre]
      exact one_ne_zero
  have hcont : ContinuousOn (fun q => (fderiv ℝ ringTwist q).det) leafDomain :=
    (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := ℝ × ℂ)).comp_continuousOn
      ((contMDiffOn_iff_contDiffOn.1 contMDiffOn_ringTwist).continuousOn_fderiv_of_isOpen
        isOpen_leafDomain (by simp))
  have hone : ((0 : ℝ), (1 : ℂ)) ∈ leafDomain := by
    refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  by_contra hneg
  obtain ⟨q, hq, hq0⟩ := TorusY.isPreconnected_leafDomain.intermediate_value hp hone hcont
    ⟨not_lt.1 hneg, (hone' hone (by norm_num)).symm ▸ zero_le_one⟩
  exact hne q hq hq0

end Clasper

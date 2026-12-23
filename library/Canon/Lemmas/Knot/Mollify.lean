/-
Mollification of a path: smooth curves near a continuous base path.
-/
import Canon.Lemmas.Knot.NearPath
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Mollification of a path

The mollification `Knot.mollify φ q` of a continuous path `q : ℝ → F` by a bump function `φ` is
the average of `q` weighted by the normalised bump.  It is smooth, periodic when `q` is, close to
`q`, depends linearly on `q`, and moves in the directions of `q`: it is near `q` in the sense of
`Knot.IsNear`.  Hence every continuous base path has smooth curves near it, at every scale and
distance (`Knot.Link.exists_isNear`).

The last part of the file moves the base path: if a straight-line homotopy of base paths consists
of injective paths that advance in some direction on every short interval, the links near the
first path are isotopic to the links near the last one (`Knot.NearIso.of_segment`).
-/

open scoped Manifold ContDiff InnerProductSpace Convolution

open MeasureTheory

namespace Knot

section Uniform

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous periodic path is uniformly continuous. -/
theorem exists_forall_norm_sub_le_of_periodic {q : ℝ → E} (hq : Continuous q)
    (hper : Function.Periodic q (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ x y, |y - x| < η → ‖q y - q x‖ ≤ ε := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hu : UniformContinuousOn q (Set.Icc (-(2 * Real.pi)) (2 * (2 * Real.pi))) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hq.continuousOn
  obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min η (2 * Real.pi), lt_min hη hπ, fun x y hxy => ?_⟩
  set k := toIcoDiv hπ 0 x with hk
  have hx₀ : x - k • (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have := toIcoMod_mem_Ico hπ 0 x
    rw [zero_add, ← self_sub_toIcoDiv_zsmul] at this
    exact this
  have hxy' := abs_lt.1 (lt_of_lt_of_le hxy (min_le_right _ _))
  have e1 : q (x - k • (2 * Real.pi)) = q x := hper.sub_zsmul_eq k
  have e2 : q (y - k • (2 * Real.pi)) = q y := hper.sub_zsmul_eq k
  rw [← e1, ← e2, ← dist_eq_norm]
  refine (H _ ⟨by linarith [hx₀.1, hxy'.1], by linarith [hx₀.2, hxy'.2]⟩ _
    ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩ ?_).le
  rw [Real.dist_eq]
  have : y - k • (2 * Real.pi) - (x - k • (2 * Real.pi)) = y - x := by ring
  rw [this]
  exact lt_of_lt_of_le hxy (min_le_left _ _)

end Uniform

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- The mollification of the path `q` by the bump function `φ`: the average of `q` weighted by the
normalised bump, `x ↦ ∫ φ(t) q(x - t) dt`. -/
noncomputable def mollify (φ : ContDiffBump (0 : ℝ)) (q : ℝ → F) : ℝ → F :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] q

/-- The mollification as an integral. -/
theorem mollify_apply (φ : ContDiffBump (0 : ℝ)) (q : ℝ → F) (x : ℝ) :
    mollify φ q x = ∫ t, φ.normed volume t • q (x - t) := rfl

/-- The integrand of the mollification of a continuous path is integrable. -/
theorem integrable_mollify (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} (hq : Continuous q) (x : ℝ) :
    Integrable (fun t => φ.normed volume t • q (x - t)) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hq.locallyIntegrable x

/-- The mollification of a periodic path is periodic. -/
theorem periodic_mollify (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} {c : ℝ}
    (hq : Function.Periodic q c) : Function.Periodic (mollify φ q) c := by
  intro x
  simp only [mollify_apply]
  congr 1
  funext t
  have : x + c - t = x - t + c := by ring
  rw [this, hq]

/-- The mollification of a continuous path is smooth. -/
theorem contDiff_mollify (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} (hq : Continuous q) :
    ContDiff ℝ ∞ (mollify φ q) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed hq.locallyIntegrable

/-- Mollification is linear in the path: the mollification of a combination of two continuous
paths is the combination of their mollifications. -/
theorem mollify_segment (φ : ContDiffBump (0 : ℝ)) {q₀ q₁ : ℝ → F} (hq₀ : Continuous q₀)
    (hq₁ : Continuous q₁) (a : ℝ) (x : ℝ) :
    mollify φ (fun t => (1 - a) • q₀ t + a • q₁ t) x =
      (1 - a) • mollify φ q₀ x + a • mollify φ q₁ x := by
  simp only [mollify_apply]
  have h0 : Integrable (fun t => (1 - a) • φ.normed volume t • q₀ (x - t)) :=
    (integrable_mollify φ hq₀ x).smul (1 - a)
  have h1 : Integrable (fun t => a • φ.normed volume t • q₁ (x - t)) :=
    (integrable_mollify φ hq₁ x).smul a
  rw [← integral_smul, ← integral_smul, ← integral_add h0 h1]
  congr 1
  funext t
  simp only [smul_add, smul_comm (φ.normed volume t)]

variable [CompleteSpace F]

/-- The mollification of a continuous path is as close to the path as the path varies over the
support of the bump. -/
theorem norm_mollify_sub_le (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} (hq : Continuous q) {x ε : ℝ}
    (h : ∀ y, |y - x| < φ.rOut → ‖q y - q x‖ ≤ ε) : ‖mollify φ q x - q x‖ ≤ ε := by
  rw [← dist_eq_norm]
  refine ContDiffBump.dist_normed_convolution_le hq.aestronglyMeasurable (fun y hy => ?_)
  rw [dist_eq_norm]
  exact h y (by rwa [Metric.mem_ball, Real.dist_eq] at hy)

/-- **The mollification moves in the directions of the path.**  If the support of the bump is
shorter than `ρ`, the mollification of a continuous path `q` has, at every parameter `x`, a
velocity with positive component along every direction in which `q` advances at a positive rate
on `[x - ρ, x + ρ]`. -/
theorem dirNear_mollify (φ : ContDiffBump (0 : ℝ)) {q : ℝ → F} (hq : Continuous q) {ρ : ℝ}
    (hρ : φ.rOut < ρ) : DirNear q (mollify φ q) ρ := by
  intro x w m hm hmono
  have hdiff : Differentiable ℝ (mollify φ q) := (contDiff_mollify φ hq).differentiable (by simp)
  have hd : HasDerivAt (fun y => ⟪mollify φ q y, w⟫_ℝ) ⟪deriv (mollify φ q) x, w⟫_ℝ x := by
    have h1 := (hdiff x).hasDerivAt.inner ℝ (hasDerivAt_const x w)
    simpa using h1
  -- the `w`-coordinate of the mollification grows at rate at least `m` to the right of `x`
  have key : ∀ y, x < y → y < x + (ρ - φ.rOut) →
      m ≤ slope (fun y => ⟪mollify φ q y, w⟫_ℝ) x y := by
    intro y hxy hy
    have hint : ∀ z, ⟪mollify φ q z, w⟫_ℝ = ∫ t, φ.normed volume t * ⟪q (z - t), w⟫_ℝ := by
      intro z
      rw [mollify_apply, real_inner_comm, ← integral_inner (integrable_mollify φ hq z)]
      congr 1
      funext t
      rw [real_inner_smul_right, real_inner_comm]
    have hI : ∀ z, Integrable (fun t => φ.normed volume t * ⟪q (z - t), w⟫_ℝ) := by
      intro z
      have := (integrable_mollify φ hq z).inner_const (𝕜 := ℝ) w
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [real_inner_smul_left]
    have hle : m * (y - x) ≤ ⟪mollify φ q y, w⟫_ℝ - ⟪mollify φ q x, w⟫_ℝ := by
      rw [hint, hint, ← integral_sub (hI y) (hI x)]
      have h1 : ∫ t, φ.normed volume t * (m * (y - x)) = m * (y - x) := by
        rw [integral_mul_const, φ.integral_normed, one_mul]
      rw [← h1]
      refine integral_mono ((φ.integrable_normed).mul_const _) ((hI y).sub (hI x)) (fun t => ?_)
      show φ.normed volume t * (m * (y - x)) ≤
        φ.normed volume t * ⟪q (y - t), w⟫_ℝ - φ.normed volume t * ⟪q (x - t), w⟫_ℝ
      rw [← mul_sub, ← inner_sub_left]
      by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
        have := hmono (x - t) (y - t) (by linarith [ht.2]) (by linarith) (by linarith [ht.1])
        have e : y - t - (x - t) = y - x := by ring
        rw [e] at this
        exact mul_le_mul_of_nonneg_left this (φ.nonneg_normed t)
      · have h0 : φ.normed volume t = 0 := by
          rw [← Function.notMem_support, φ.support_normed_eq]
          exact ht
        rw [h0, zero_mul, zero_mul]
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)]
    exact hle
  have hlim : Filter.Tendsto (slope (fun y => ⟪mollify φ q y, w⟫_ℝ) x) (nhdsWithin x (Set.Ioi x))
      (nhds ⟪deriv (mollify φ q) x, w⟫_ℝ) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono x fun y (hy : x < y) => hy.ne')
  have hev : ∀ᶠ y in nhdsWithin x (Set.Ioi x), m ≤ slope (fun y => ⟪mollify φ q y, w⟫_ℝ) x y := by
    have hmem : Set.Ioo x (x + (ρ - φ.rOut)) ∈ nhdsWithin x (Set.Ioi x) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with y hy using key y hy.1 hy.2
  exact lt_of_lt_of_le hm (ge_of_tendsto hlim hev)

/-- The mollifications of a continuous family of closed curves by bumps with small support are
uniformly close to the family. -/
theorem exists_forall_norm_mollify_sub_le {p : Fin n → ℝ → F} (hc : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η →
      ∀ i x, ‖mollify φ (p i) x - p i x‖ ≤ ε := by
  have h := fun i => exists_forall_norm_sub_le_of_periodic (hc i) (hper i) hε
  choose η hη H using h
  obtain ⟨c, hc0, hcle⟩ := exists_pos_forall_le_of_finite η hη
  refine ⟨c, hc0, fun φ hφ i x => norm_mollify_sub_le φ (hc i) (fun y hy => H i x y ?_)⟩
  exact lt_of_lt_of_le hy (hφ.trans (hcle i))

/-- The mollification of a continuous family of closed curves by a bump with small support is near
the family. -/
theorem isNear_mollify (φ : ContDiffBump (0 : ℝ)) {p : Fin n → ℝ → F}
    (hc : ∀ i, Continuous (p i)) {ρ ε : ℝ} (hφ : φ.rOut < ρ)
    (hclose : ∀ i x, ‖mollify φ (p i) x - p i x‖ ≤ ε) :
    IsNear p ρ ε (fun i => mollify φ (p i)) :=
  ⟨hclose, fun i => dirNear_mollify φ (hc i) hφ⟩

/-- The combination of the mollifications of two continuous families is near the combination of
the families. -/
theorem isNear_mollify_segment (φ : ContDiffBump (0 : ℝ)) {p₀ p₁ : Fin n → ℝ → F}
    (hc₀ : ∀ i, Continuous (p₀ i)) (hc₁ : ∀ i, Continuous (p₁ i)) {ρ ε : ℝ} (hφ : φ.rOut < ρ)
    (h₀ : ∀ i x, ‖mollify φ (p₀ i) x - p₀ i x‖ ≤ ε)
    (h₁ : ∀ i x, ‖mollify φ (p₁ i) x - p₁ i x‖ ≤ ε) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsNear (fun i t => (1 - a) • p₀ i t + a • p₁ i t) ρ ε
      (fun i t => (1 - a) • mollify φ (p₀ i) t + a • mollify φ (p₁ i) t) := by
  obtain ⟨ha0, ha1⟩ := ha
  refine ⟨fun i t => ?_, fun i => ?_⟩
  · have e : (1 - a) • mollify φ (p₀ i) t + a • mollify φ (p₁ i) t -
        ((1 - a) • p₀ i t + a • p₁ i t) =
        (1 - a) • (mollify φ (p₀ i) t - p₀ i t) + a • (mollify φ (p₁ i) t - p₁ i t) := by
      module
    rw [e]
    calc ‖(1 - a) • (mollify φ (p₀ i) t - p₀ i t) + a • (mollify φ (p₁ i) t - p₁ i t)‖
        ≤ ‖(1 - a) • (mollify φ (p₀ i) t - p₀ i t)‖ + ‖a • (mollify φ (p₁ i) t - p₁ i t)‖ :=
          norm_add_le _ _
      _ = (1 - a) * ‖mollify φ (p₀ i) t - p₀ i t‖ + a * ‖mollify φ (p₁ i) t - p₁ i t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0,
            Real.norm_of_nonneg (sub_nonneg.2 ha1)]
      _ ≤ (1 - a) * ε + a * ε :=
          add_le_add (mul_le_mul_of_nonneg_left (h₀ i t) (sub_nonneg.2 ha1))
            (mul_le_mul_of_nonneg_left (h₁ i t) ha0)
      _ = ε := by ring
  · have hcont : Continuous fun t => (1 - a) • p₀ i t + a • p₁ i t :=
      ((hc₀ i).const_smul _).add ((hc₁ i).const_smul _)
    have e : (fun t => (1 - a) • mollify φ (p₀ i) t + a • mollify φ (p₁ i) t) =
        mollify φ (fun t => (1 - a) • p₀ i t + a • p₁ i t) :=
      funext fun t => (mollify_segment φ (hc₀ i) (hc₁ i) a t).symm
    show DirNear (fun t => (1 - a) • p₀ i t + a • p₁ i t)
      (fun t => (1 - a) • mollify φ (p₀ i) t + a • mollify φ (p₁ i) t) ρ
    rw [e]
    exact dirNear_mollify φ hcont hφ

/-- **Links near a base path.**  Let `p` be a continuous injective family of closed curves that
advances in some direction on every interval of a fixed length.  Then, at every positive scale and
distance, there is a link near `p`: a mollification of `p`. -/
theorem Link.exists_isNear {p : Fin n → ℝ → F} (hc : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ i, LocDir (p i) δ') {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ L : Link 𝓘(ℝ, F) F n, IsNear p ρ ε L := by
  obtain ⟨c, hc0, hfar⟩ := exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj) (half_pos hδ')
  have hρ₁ : 0 < min ρ (δ' / 4) := lt_min hρ (by linarith)
  have hε₁ : 0 < min ε (c / 3) := lt_min hε (by linarith)
  have hεc : min ε (c / 3) < c / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδρ : δ' / 2 + 2 * min ρ (δ' / 4) ≤ δ' := by
    have := min_le_right ρ (δ' / 4)
    linarith
  obtain ⟨η, hη, Hη⟩ := exists_forall_norm_mollify_sub_le hc hper hε₁
  have hr : 0 < min η (min ρ (δ' / 4) / 2) := lt_min hη (by linarith)
  let φ : ContDiffBump (0 : ℝ) := ⟨min η (min ρ (δ' / 4) / 2) / 2, min η (min ρ (δ' / 4) / 2),
    half_pos hr, half_lt_self hr⟩
  have hφρ : φ.rOut < min ρ (δ' / 4) := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₁)
  have hn := isNear_mollify φ hc hφρ (Hη φ (min_le_left _ _))
  obtain ⟨M, hM⟩ := Link.exists_of_isNear (half_pos hδ') hδρ (hfar ()) hloc hεc
    (fun i => contDiff_mollify φ (hc i)) (fun i => periodic_mollify φ (hper i)) hn
  have hM' : (M : Fin n → ℝ → F) = fun i => mollify φ (p i) := funext fun i => funext (hM i)
  refine ⟨M, ?_⟩
  rw [hM']
  exact hn.mono (min_le_left _ _) (min_le_left _ _)

/-- **Moving the base path.**  Let `p₀`, `p₁` be two continuous families of closed curves such
that every family `(1 - a) • p₀ + a • p₁`, `0 ≤ a ≤ 1`, of the straight-line homotopy between them
is injective and advances in some direction on every interval of a fixed length `δ'`.  If the
links near `p₀` are isotopic to `L`, so are the links near `p₁`: the mollifications of the
families of the homotopy are links, and form a straight-line isotopy. -/
theorem NearIso.of_segment {p₀ p₁ : Fin n → ℝ → F} (hc₀ : ∀ i, Continuous (p₀ i))
    (hc₁ : ∀ i, Continuous (p₁ i)) (hper₀ : ∀ i, Function.Periodic (p₀ i) (2 * Real.pi))
    (hper₁ : ∀ i, Function.Periodic (p₁ i) (2 * Real.pi)) {δ' : ℝ} (hδ' : 0 < δ')
    (hinj : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i j s t,
      (1 - a) • p₀ i s + a • p₁ i s = (1 - a) • p₀ j t + a • p₁ j t →
        i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hloc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ i, LocDir (fun t => (1 - a) • p₀ i t + a • p₁ i t) δ')
    {L : Link 𝓘(ℝ, F) F n} (h : NearIso p₀ L) : NearIso p₁ L := by
  -- uniform far separation along the homotopy
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Set.Icc (0 : ℝ) 1)
    (fun a i t => (1 - a.1) • p₀ i t + a.1 • p₁ i t)
    (fun i => by
      have h1 : Continuous fun x : Set.Icc (0 : ℝ) 1 × ℝ => (x.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub h1).smul ((hc₀ i).comp continuous_snd)).add
        (h1.smul ((hc₁ i).comp continuous_snd)))
    (fun a i t => by
      show (1 - a.1) • p₀ i (t + 2 * Real.pi) + a.1 • p₁ i (t + 2 * Real.pi) = _
      rw [hper₀ i t, hper₁ i t])
    (fun a i j s t => hinj a.1 a.2 i j s t) (half_pos hδ')
  have hfar' : ∀ a ∈ Set.Icc (0 : ℝ) 1,
      FarSep (fun i t => (1 - a) • p₀ i t + a • p₁ i t) (δ' / 2) c := fun a ha => hfar ⟨a, ha⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : (fun (i : Fin n) (t : ℝ) => (1 - (0 : ℝ)) • p₀ i t + (0 : ℝ) • p₁ i t) = p₀ := by
    funext i t
    simp
  have e1 : (fun (i : Fin n) (t : ℝ) => (1 - (1 : ℝ)) • p₀ i t + (1 : ℝ) • p₁ i t) = p₁ := by
    funext i t
    simp
  have hfar₀ : FarSep p₀ (δ' / 2) c := e0 ▸ hfar' 0 h0mem
  have hfar₁ : FarSep p₁ (δ' / 2) c := e1 ▸ hfar' 1 h1mem
  have hloc₀ : ∀ i, LocDir (p₀ i) δ' := fun i => by
    have := hloc 0 h0mem i
    simpa using this
  have hloc₁ : ∀ i, LocDir (p₁ i) δ' := fun i => by
    have := hloc 1 h1mem i
    simpa using this
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, H⟩ := h
  have hρ₁ : 0 < min ρ₀ (δ' / 4) := lt_min hρ₀ (by linarith)
  have hε₁ : 0 < min ε₀ (c / 3) := lt_min hε₀ (by linarith)
  refine ⟨min ρ₀ (δ' / 4), hρ₁, min ε₀ (c / 3), hε₁, fun L' hL' => ?_⟩
  have hεc : min ε₀ (c / 3) < c / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδρ : δ' / 2 + 2 * min ρ₀ (δ' / 4) ≤ δ' := by
    have := min_le_right ρ₀ (δ' / 4)
    linarith
  -- a bump that works for both ends
  obtain ⟨η₀, hη₀, Hη₀⟩ := exists_forall_norm_mollify_sub_le hc₀ hper₀ hε₁
  obtain ⟨η₁, hη₁, Hη₁⟩ := exists_forall_norm_mollify_sub_le hc₁ hper₁ hε₁
  have hr : 0 < min (min η₀ η₁) (min ρ₀ (δ' / 4) / 2) := lt_min (lt_min hη₀ hη₁) (by linarith)
  let φ : ContDiffBump (0 : ℝ) := ⟨min (min η₀ η₁) (min ρ₀ (δ' / 4) / 2) / 2,
    min (min η₀ η₁) (min ρ₀ (δ' / 4) / 2), half_pos hr, half_lt_self hr⟩
  have hφρ : φ.rOut < min ρ₀ (δ' / 4) :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₁)
  have hcl₀ := Hη₀ φ ((min_le_left _ _).trans (min_le_left _ _))
  have hcl₁ := Hη₁ φ ((min_le_left _ _).trans (min_le_right _ _))
  have hn₀ := isNear_mollify φ hc₀ hφρ hcl₀
  have hn₁ := isNear_mollify φ hc₁ hφρ hcl₁
  have hsm₀ : ∀ i, ContDiff ℝ ∞ (mollify φ (p₀ i)) := fun i => contDiff_mollify φ (hc₀ i)
  have hsm₁ : ∀ i, ContDiff ℝ ∞ (mollify φ (p₁ i)) := fun i => contDiff_mollify φ (hc₁ i)
  have hpm₀ : ∀ i, Function.Periodic (mollify φ (p₀ i)) (2 * Real.pi) := fun i =>
    periodic_mollify φ (hper₀ i)
  have hpm₁ : ∀ i, Function.Periodic (mollify φ (p₁ i)) (2 * Real.pi) := fun i =>
    periodic_mollify φ (hper₁ i)
  obtain ⟨M₀, hM₀⟩ := Link.exists_of_isNear (half_pos hδ') hδρ hfar₀ hloc₀ hεc hsm₀ hpm₀ hn₀
  obtain ⟨M₁, hM₁⟩ := Link.exists_of_isNear (half_pos hδ') hδρ hfar₁ hloc₁ hεc hsm₁ hpm₁ hn₁
  have hM₀' : (M₀ : Fin n → ℝ → F) = fun i => mollify φ (p₀ i) := funext fun i => funext (hM₀ i)
  have hM₁' : (M₁ : Fin n → ℝ → F) = fun i => mollify φ (p₁ i) := funext fun i => funext (hM₁ i)
  have hseg : ∀ a ∈ Set.Icc (0 : ℝ) 1, IsNear (fun i t => (1 - a) • p₀ i t + a • p₁ i t)
      (min ρ₀ (δ' / 4)) (min ε₀ (c / 3)) (fun i t => (1 - a) • M₀ i t + a • M₁ i t) := by
    intro a ha
    rw [hM₀', hM₁']
    exact isNear_mollify_segment φ hc₀ hc₁ hφρ hcl₀ hcl₁ ha
  have hd : ∀ (M : Link 𝓘(ℝ, F) F n) (i : Fin n), Differentiable ℝ (M i) := fun M i =>
    (M.contDiff i).differentiable (by simp)
  have h01 : M₀.IsotopicB M₁ := by
    refine Link.isotopic_of_segment M₀ M₁ (fun a ha i t => ?_) (fun a ha i j s t h => ?_)
    · have h := IsNear.deriv_ne_zero (by linarith) (hloc a ha) (hseg a ha) i t
      rwa [Link.deriv_segment] at h
    · refine IsNear.injective hδρ (hfar' a ha) (hloc a ha) hεc
        (fun i => ((hd M₀ i).const_smul _).add ((hd M₁ i).const_smul _)) (fun i t => ?_)
        (hseg a ha) i j s t h
      show (1 - a) • M₀ i (t + 2 * Real.pi) + a • M₁ i (t + 2 * Real.pi) = _
      rw [M₀.periodic i t, M₁.periodic i t]
      rfl
  have h0L : M₀.IsotopicB L := H M₀ (by
    rw [hM₀']
    exact hn₀.mono (min_le_left _ _) (min_le_left _ _))
  have hL'1 : L'.IsotopicB M₁ := Link.isotopic_of_isNear (half_pos hδ') hδρ hfar₁ hloc₁ hεc L' M₁
    hL' (by rw [hM₁']; exact hn₁)
  exact hL'1.trans (h01.symm.trans h0L)

end Knot

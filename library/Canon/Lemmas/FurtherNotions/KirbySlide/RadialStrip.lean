/-
Tubes whose parallels cross the spheres in the 1-handles radially.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.ThinTube

/-!
# Radial strips

A thin tube in the front boundary of 1-handles that is radial where its core crosses a page crosses
this page as a whole radially: so do all parallels of its core.

## Main definitions and results

* `FurtherNotions.RelativeHandlebody.Region.IsRadialStrip`: tubes that cross a sphere radially.
* `FurtherNotions.RelativeHandlebody.Region.IsRadialZone`: an interval of parameters in which all
  parallels of a tube cross a sphere radially.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isRadialZone`: all crossings of a thin tube
  lie in such intervals.
* `FurtherNotions.RelativeHandlebody.Region.IsRadialZone.squeeze`: squeezed tubes.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbySlide

/-- The part `|x| ≤ r` of the tube `T` is **radial** at the sphere of radius `c` round the foot
`φ false`: near every point at which it crosses the sphere it is a cone over a rectangle, in the
upper half of the ball for `σ = 1` and in the lower half for `σ = -1`. -/
def Region.IsRadialStrip (R : Region) (φ : AttachingMap) (c σ r : ℝ) (T : ℝ × ℝ × ℝ → R.Front) :
    Prop :=
  ∀ s x v, |x| ≤ r → ‖v‖ = c → φ false v ∈ R.trace {T (s, x, 0)} →
    ∃ (a κ : ℝ) (ρ : ℝ × ℝ → ℝ), κ ≠ 0 ∧ (∀ y, |y| ≤ r → |a + κ * y| < 1) ∧
      ContDiffAt ℝ ∞ ρ (s, 0) ∧ 0 < ρ (s, 0) ∧ v = ρ (s, 0) • !₂[a + κ * x, 0, σ] ∧
      ∀ᶠ q in 𝓝 (s, (0 : ℝ)), ∀ y, |y| ≤ r →
        φ false (ρ q • !₂[a + κ * y, -q.2, σ]) ∈ R.trace {T (q.1, y, q.2)}

/-- Between the parameters `s₁` and `s₂` the part `|x| ≤ r` of the tube `T` is a cone over a
rectangle, in the upper half of the ball round the foot `φ false` for `σ = 1` and in the lower half
for `σ = -1`, and all its parallels cross the sphere of radius `c`. -/
def Region.IsRadialZone (R : Region) (φ : AttachingMap) (c σ r : ℝ) (T : ℝ × ℝ × ℝ → R.Front)
    (s₁ s₂ : ℝ) : Prop :=
  ∃ (a κ : ℝ) (ρ : ℝ × ℝ → ℝ), κ ≠ 0 ∧ (∀ y, |y| ≤ r → |a + κ * y| < 1) ∧
    (∀ᶠ q in 𝓝ˢ (Icc s₁ s₂ ×ˢ {(0 : ℝ)}), ContDiffAt ℝ ∞ ρ q ∧ 0 < ρ q ∧ ∀ y, |y| ≤ r →
      ‖ρ q • (!₂[a + κ * y, -q.2, σ] : Space)‖ < 2 ∧
        φ false (ρ q • !₂[a + κ * y, -q.2, σ]) ∈ R.trace {T (q.1, y, q.2)}) ∧
    ∀ y, |y| ≤ r → (‖ρ (s₁, 0) • (!₂[a + κ * y, 0, σ] : Space)‖ - c) *
      (‖ρ (s₂, 0) • (!₂[a + κ * y, 0, σ] : Space)‖ - c) < 0

namespace Region.IsRadialZone

variable {R : Region} {φ : AttachingMap} {c σ r : ℝ} {T : ℝ × ℝ × ℝ → R.Front} {s₁ s₂ : ℝ}

/-- A zone in which a part of a tube is radial is one for every narrower part. -/
theorem mono {r' : ℝ} (h : R.IsRadialZone φ c σ r T s₁ s₂) (hr : r' ≤ r) :
    R.IsRadialZone φ c σ r' T s₁ s₂ := by
  obtain ⟨a, κ, ρ, hκ, ha, hev, hs⟩ := h
  exact ⟨a, κ, ρ, hκ, fun y hy => ha y (hy.trans hr),
    hev.mono fun q hq => ⟨hq.1, hq.2.1, fun y hy => hq.2.2 y (hy.trans hr)⟩,
    fun y hy => hs y (hy.trans hr)⟩

/-- A zone in which a tube is radial can be moved by any integer. -/
theorem add_intCast (h : R.IsRadialZone φ c σ r T s₁ s₂) (hT : IsTube (𝓡 3) T) (k : ℤ) :
    R.IsRadialZone φ c σ r T (s₁ + k) (s₂ + k) := by
  obtain ⟨a, κ, ρ, hκ, ha, hev, hs⟩ := h
  have hc : Continuous fun q : ℝ × ℝ => (q.1 - k, q.2) := by fun_prop
  have ht : Tendsto (fun q : ℝ × ℝ => (q.1 - k, q.2)) (𝓝ˢ (Icc (s₁ + k) (s₂ + k) ×ˢ {(0 : ℝ)}))
      (𝓝ˢ (Icc s₁ s₂ ×ˢ {(0 : ℝ)})) := hc.tendsto_nhdsSet fun q hq =>
    ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
  refine ⟨a, κ, fun q => ρ (q.1 - k, q.2), hκ, ha, ?_, fun y hy => ?_⟩
  · filter_upwards [ht.eventually hev] with q hq
    refine ⟨ContDiffAt.comp q hq.1 ((contDiff_fst.sub contDiff_const).prodMk
      contDiff_snd).contDiffAt, hq.2.1, fun y hy => ?_⟩
    have h1 := hq.2.2 y hy
    rwa [← hT.add_intCast (q.1 - k) y q.2 k, sub_add_cancel] at h1
  · simpa using hs y hy

/-- A squeezed tube is radial where it is squeezed. -/
theorem squeeze {ε : ℝ} {Q : ℝ × ℝ × ℝ → R.Front} (hQ : R.IsRadialZone φ c σ ε Q s₁ s₂)
    (hε : 0 < ε)
    (hT : ∀ s x t, |x| ≤ 4 / 5 → |t| ≤ 1 / 2 → T (s, x, t) = Q (s, KirbySlide.squeeze ε s * x, t))
    (hs : Icc s₁ s₂ ⊆ {s | Real.cos (2 * Real.pi * s) < 1 / 2}) :
    R.IsRadialZone φ c σ (4 / 5) T s₁ s₂ := by
  obtain ⟨a, κ, ρ, hκ, ha, hev, hsides⟩ := hQ
  have hle : ∀ y : ℝ, |y| ≤ 4 / 5 → |ε * y| ≤ ε := fun y hy => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg y]
  refine ⟨a, κ * ε, ρ, mul_ne_zero hκ hε.ne', fun y hy => ?_, ?_, fun y hy => ?_⟩
  · rw [mul_assoc]
    exact ha _ (hle y hy)
  · have h1 : IsOpen {q : ℝ × ℝ | Real.cos (2 * Real.pi * q.1) < 1 / 2 ∧ |q.2| < 1 / 2} :=
      (isOpen_lt (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
        continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [hev, h1.mem_nhdsSet.2 fun q hq => ⟨hs hq.1, by
      rw [show q.2 = 0 from hq.2]
      norm_num⟩] with q h2 h3
    refine ⟨h2.1, h2.2.1, fun y hy => ?_⟩
    rw [hT _ y _ hy h3.2.le, KirbySlide.squeeze, factor_of_ge h3.1.le, mul_assoc]
    exact h2.2.2 _ (hle y hy)
  · rw [mul_assoc]
    exact hsides _ (hle y hy)

end Region.IsRadialZone

/-- A tube is radial at a page if all its crossings lie in zones. -/
theorem Region.isRadialStrip_of_isRadialZone {R : Region} {c r : ℝ} {σ : AttachingMap → ℝ}
    {T : ℝ × ℝ × ℝ → R.Front} (hc : c ≤ 2)
    (h : ∀ s x, |x| ≤ r → T (s, x, 0) ∈ R.pages {c} → ∃ φ ∈ R.feet, ∃ s₁ s₂, s ∈ Ioo s₁ s₂ ∧
      R.IsRadialZone φ c (σ φ) r T s₁ s₂) {φ : AttachingMap} (hφ : φ ∈ R.feet) :
    R.IsRadialStrip φ c (σ φ) r T := by
  intro s x v hx hv hvT
  obtain ⟨ψ, hψ, s₁, s₂, hs, a, κ, ρ, hκ, ha, hev, -⟩ :=
    h s x hx (mem_pages_of_mem_trace hφ (e := false) hv hvT)
  have hev : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), _ :=
    (nhds_le_nhdsSet (mk_mem_prod (Ioo_subset_Icc_self hs) (mem_singleton (0 : ℝ)))) hev
  obtain ⟨h1, h2, h3⟩ := hev.self_of_nhds
  obtain ⟨rfl, h4⟩ := Region.eq_or_eq_invert hψ hφ (e := false)
    (mem_closedBall_zero_iff.2 (hv.trans_le hc)) (mem_closedBall_zero_iff.2 (h3 x hx).1.le) hvT
    (h3 x hx).2
  refine ⟨a, κ, ρ, hκ, ha, h1, h2, ?_, hev.mono fun q hq y hy => (hq.2.2 y hy).2⟩
  rw [h4, if_neg (by simp), neg_zero]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {Q : ℝ × ℝ × ℝ → V.region.Front} {c : ℝ}
  {σ : AttachingMap → ℝ} (hQ : IsTube (𝓡 3) Q) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
  (h : ∀ φ ∈ V.region.feet, ∀ s v, ‖v‖ = c → φ false v ∈ V.region.trace {Q (s, 0, 0)} →
    V.region.IsRadialTubeAt φ (σ φ) Q s v) {U : Set ℝ}
include hQ hc h

/-- The zone round one crossing. -/
theorem exists_isRadialZone_of_mem_pages {s₀ : ℝ} (hs₀ : Q (s₀, 0, 0) ∈ V.region.pages {c})
    (hU : U ∈ 𝓝 s₀) : ∃ φ ∈ V.region.feet, ∃ s₁ s₂, s₀ ∈ Ioo s₁ s₂ ∧ Icc s₁ s₂ ⊆ U ∧
      ∃ ε > 0, V.region.IsRadialZone φ c (σ φ) ε Q s₁ s₂ := by
  obtain ⟨ψ, hψ, w, hw, hwt⟩ := exists_mem_trace hc hs₀
  obtain ⟨a, κ, ρ, ha, hκ, hρ, hρ0, hwρ, hev⟩ := h ψ hψ s₀ w hw hwt
  have hπ : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (s₀, 0, 0)) (𝓝 (s₀, 0)) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)).tendsto (s₀, 0, 0)
  have hρc : ContinuousAt (fun z : ℝ × ℝ × ℝ => ρ (z.1, z.2.2)) (s₀, 0, 0) :=
    hρ.self_of_nhds.continuousAt.tendsto.comp hπ
  have hN : ContinuousAt (Region.conePoint ρ a κ (σ ψ)) (s₀, 0, 0) :=
    hρc.smul (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ =>
      (!₂[a + κ * z.2.1, -z.2.2, σ ψ] : Space)).continuousAt
  have hN0 : Region.conePoint ρ a κ (σ ψ) (s₀, 0, 0) ∈ ball (0 : Space) 2 := by
    rw [mem_ball_zero_iff, Region.conePoint, mul_zero, add_zero, neg_zero, ← hwρ, hw]
    exact hc.2
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (hev.and (hN.eventually (isOpen_ball.mem_nhds hN0))).and
      ((hπ.eventually hρ).and (hρc.eventually (isOpen_Ioi.mem_nhds hρ0)))
  have hb : ∀ s' x' t', |s' - s₀| < η → |x'| < η → |t'| < η →
      (s', x', t') ∈ ball (s₀, (0 : ℝ), (0 : ℝ)) η := fun s' x' t' h2 h3 h4 => by
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq] using ⟨h2, h3, h4⟩
  obtain ⟨η', hη', hU'⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (lt_min hη hη') one_half_pos)
  obtain ⟨h2, hδ2⟩ := lt_min_iff.1 hδ'
  obtain ⟨hδη, hδη'⟩ := lt_min_iff.1 h2
  have hI : ∀ s' ∈ Icc (s₀ - δ) (s₀ + δ), |s' - s₀| ≤ δ := fun s' hs' =>
    abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have h3 : ∀ s' ∈ Icc (s₀ - δ) (s₀ + δ), _ := fun s' hs' =>
    h1 (s', 0, 0) (hb s' 0 0 ((hI s' hs').trans_lt hδη) (by simpa) (by simpa))
  -- the radius is monotone along the core
  have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc' (f := fun s' => ρ (s', 0))
    (by linarith : s₀ - δ ≤ s₀ + δ)
    (fun s' hs' => ((h3 s' hs').2.1.continuousAt.comp (f := fun s' : ℝ => (s', (0 : ℝ)))
      (by fun_prop)).continuousWithinAt) fun s' hs' s'' hs'' e => by
    have h4 := (h3 s' hs').1.1
    have h5 := (h3 s'' hs'').1.1
    have e : ρ (s', 0) = ρ (s'', 0) := e
    simp only [Region.conePoint, e] at h4 h5
    obtain ⟨-, k, hk⟩ := hQ.exists_eq_add (s', 0, 0) (s'', 0, 0) (by simp) (by simp) (by simp)
      (by simp) ((mem_singleton_iff.1 h4.2).symm.trans (mem_singleton_iff.1 h5.2))
    have hk : s'' = s' + k := hk
    have h6 : |(k : ℝ)| < 1 :=
      abs_lt.2 ⟨by linarith [hs'.2, hs''.1], by linarith [hs'.1, hs''.2]⟩
    have h7 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [hk, h7, Int.cast_zero, add_zero]
  have hl : s₀ - δ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨le_rfl, by linarith⟩
  have hm : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hr : s₀ + δ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, le_rfl⟩
  have hsides : (ρ (s₀ - δ, 0) - ρ (s₀, 0)) * (ρ (s₀ + δ, 0) - ρ (s₀, 0)) < 0 := by
    obtain h4 | h4 := hmono
    · have h5 : ρ (s₀ - δ, 0) < ρ (s₀, 0) := h4 hl hm (by linarith)
      have h6 : ρ (s₀, 0) < ρ (s₀ + δ, 0) := h4 hm hr (by linarith)
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have h5 : ρ (s₀, 0) < ρ (s₀ - δ, 0) := h4 hl hm (by linarith)
      have h6 : ρ (s₀ + δ, 0) < ρ (s₀, 0) := h4 hm hr (by linarith)
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  let F : ℝ → ℝ := fun y => (‖ρ (s₀ - δ, 0) • (!₂[a + κ * y, 0, σ ψ] : Space)‖ - c) *
    (‖ρ (s₀ + δ, 0) • (!₂[a + κ * y, 0, σ ψ] : Space)‖ - c)
  have hF : Continuous F := by fun_prop
  have hc0 : ρ (s₀, 0) * ‖(!₂[a, 0, σ ψ] : Space)‖ = c := by
    rw [← hw, hwρ, norm_smul, Real.norm_of_nonneg hρ0.le]
  have hF0 : F 0 < 0 := by
    have h4 : 0 < ‖(!₂[a, 0, σ ψ] : Space)‖ := by
      refine (norm_nonneg _).lt_of_ne fun h => ?_
      rw [← h, mul_zero] at hc0
      linarith [hc.1]
    have h5 : F 0 = (ρ (s₀ - δ, 0) - ρ (s₀, 0)) * (ρ (s₀ + δ, 0) - ρ (s₀, 0)) *
        ‖(!₂[a, 0, σ ψ] : Space)‖ ^ 2 := by
      simp only [F, mul_zero, add_zero, norm_smul]
      rw [Real.norm_of_nonneg (h3 _ hl).2.2.le, Real.norm_of_nonneg (h3 _ hr).2.2.le, ← hc0]
      ring
    rw [h5]
    exact mul_neg_of_neg_of_pos hsides (by positivity)
  obtain ⟨ε, hε, hεF⟩ :=
    Metric.mem_nhds_iff.1 (hF.continuousAt.eventually (isOpen_Iio.mem_nhds hF0))
  obtain ⟨ε', hε', hε''⟩ := exists_between
    (lt_min (lt_min hη hε) (show 0 < 1 - |a| by linarith))
  obtain ⟨h4, hεa⟩ := lt_min_iff.1 hε''
  obtain ⟨hεη, hεε⟩ := lt_min_iff.1 h4
  refine ⟨ψ, hψ, s₀ - δ, s₀ + δ, ⟨by linarith, by linarith⟩, fun s' hs' => hU' ?_, ε', hε',
    a, κ, ρ, fun e => by simp [e] at hκ, fun y hy => ?_, ?_, fun y hy => hεF ?_⟩
  · rw [mem_ball, Real.dist_eq]
    exact (hI s' hs').trans_lt hδη'
  · calc |a + κ * y| ≤ |a| + |κ * y| := abs_add_le _ _
      _ < 1 := by
        rw [abs_mul, hκ, one_mul]
        linarith
  · have h5 : IsOpen {q : ℝ × ℝ | |q.1 - s₀| < η ∧ |q.2| < η} :=
      (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    filter_upwards [h5.mem_nhdsSet.2 fun q hq => ⟨(hI _ hq.1).trans_lt hδη, by
      rw [show q.2 = 0 from hq.2]
      simpa⟩] with q hq
    have h6 := fun y (hy : |y| ≤ ε') => h1 (q.1, y, q.2) (hb q.1 y q.2 hq.1 (hy.trans_lt hεη) hq.2)
    have h7 := h6 0 (by simpa using hε'.le)
    exact ⟨h7.2.1, h7.2.2, fun y hy => ⟨mem_ball_zero_iff.1 (h6 y hy).1.2, (h6 y hy).1.1⟩⟩
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact hy.trans_lt hεε

/-- **Thin tubes are radial**, if they are radial at their cores. -/
theorem exists_isRadialZone (hU : IsOpen U) (hU1 : ∀ s ∈ U, ∀ k : ℤ, s + k ∈ U)
    (hUQ : ∀ s, Q (s, 0, 0) ∈ V.region.pages {c} → s ∈ U) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ s x, |x| ≤ ε → Q (s, x, 0) ∈ V.region.pages {c} →
      ∃ φ ∈ V.region.feet, ∃ s₁ s₂, s ∈ Ioo s₁ s₂ ∧ Icc s₁ s₂ ⊆ U ∧
        V.region.IsRadialZone φ c (σ φ) ε Q s₁ s₂ := by
  let S : ℝ → ℝ → Prop := fun s ε => ∀ x, |x| ≤ ε → Q (s, x, 0) ∈ V.region.pages {c} →
    ∃ φ ∈ V.region.feet, ∃ s₁ s₂, s ∈ Ioo s₁ s₂ ∧ Icc s₁ s₂ ⊆ U ∧
      V.region.IsRadialZone φ c (σ φ) ε Q s₁ s₂
  have key : ∀ s₁, ∀ᶠ p : ℝ × ℝ in 𝓝 s₁ ×ˢ 𝓝[>] 0, S p.1 p.2 := fun s₀ => by
    by_cases hx : Q (s₀, 0, 0) ∈ V.region.pages {c}
    · obtain ⟨φ, hφ, s₁, s₂, hs, hsU, ε, hε, hz⟩ :=
        exists_isRadialZone_of_mem_pages hQ hc h hx (hU.mem_nhds (hUQ s₀ hx))
      filter_upwards [prod_mem_prod (Ioo_mem_nhds hs.1 hs.2) (Ioo_mem_nhdsGT hε)] with p hp x _ _
      exact ⟨φ, hφ, s₁, s₂, hp.1, hsU, hz.mono hp.2.2.le⟩
    · have hcl : IsClosed (V.region.pages {c}) := by
        rw [← Icc_self]
        exact Region.isClosed_pages hc.1 hc.2
      have hcont : ContinuousAt Q (s₀, 0, 0) :=
        (hQ.isLocalDiffeomorphAt (s₀, 0, 0) (by simp) (by simp)).contMDiffAt.continuousAt
      obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1
        (hcont.eventually (hcl.isOpen_compl.mem_nhds hx))
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds s₀ hη) (Ioo_mem_nhdsGT hη)] with p hp
        x hxp hxc
      refine absurd hxc (h1 (p.1, x, 0) ?_)
      rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
      simpa [Real.dist_eq] using ⟨hp.1, hxp.trans_lt hp.2.2⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 <| isCompact_Icc.mem_nhdsSet_prod_of_forall
    fun s (_ : s ∈ Icc (0 : ℝ) 1) => key s
  obtain ⟨ε, hε, hε0, hε1⟩ := (Filter.Eventually.and hB (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨ε, hε0, hε1, fun s x hx hxc => ?_⟩
  have hs : S (Int.fract s) ε :=
    hAB (mk_mem_prod (subset_of_mem_nhdsSet hA ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩) hε)
  rw [← Int.fract_add_floor s, hQ.add_intCast] at hxc
  obtain ⟨φ, hφ, s₁, s₂, hss, hsU, hz⟩ := hs x hx hxc
  refine ⟨φ, hφ, s₁ + ⌊s⌋, s₂ + ⌊s⌋, ⟨by linarith [hss.1, Int.fract_add_floor s],
    by linarith [hss.2, Int.fract_add_floor s]⟩, fun s' hs' => ?_, hz.add_intCast hQ _⟩
  rw [← sub_add_cancel s' (⌊s⌋ : ℝ)]
  exact hU1 _ (hsU ⟨by linarith [hs'.1], by linarith [hs'.2]⟩) _

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end

/-
Bands with prescribed coordinates in a window.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.SineCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Bands with a prescribed window

A local coordinate `f` that runs along the core of a positive band `G` with the speed of the band
at one point and has its orientation is read in the band as the identity up to a shear, a positive
stretch of the height and higher order terms.  The differences from the stretch, cut off in a box
much flatter than it is wide and repeated with the period, are so small against the stretch that
adding them keeps the map injective.  So `G` has new coordinates that are `f` near the point and
keep the core pointwise away from it.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_band_window`: the new coordinates.
-/

open Set Function Filter Manifold FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsPositiveAt bandDeriv stripValue stripInverse)
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A function with support in `|x| < π` repeated with the period `2π` about `c`. -/
def periodicWindow (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  F (toIocMod Real.two_pi_pos (-π) (p.1 - c), p.2)

theorem periodicWindow_add (c : ℝ) (F : ℝ × ℝ → ℝ) (u y : ℝ) :
    periodicWindow c F (u + 2 * π, y) = periodicWindow c F (u, y) := by
  simp only [periodicWindow, add_sub_right_comm u, toIocMod_add_right]

theorem periodicWindow_of_abs_lt {c : ℝ} (F : ℝ × ℝ → ℝ) {x : ℝ} (hx : |x| < π) (y : ℝ) :
    periodicWindow c F (c + x, y) = F (x, y) := by
  rw [periodicWindow, add_sub_cancel_left, (toIocMod_eq_self Real.two_pi_pos).2]
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  exact ⟨h1, by linarith⟩

/-- A slope bound on a box bounds increments there. -/
theorem abs_sub_le_of_slopes {F : ℝ × ℝ → ℝ} {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J)
    {a b : ℝ} (hF : ∀ p ∈ I ×ˢ J, DifferentiableAt ℝ F p ∧ |fderiv ℝ F p (1, 0)| ≤ a ∧
      |fderiv ℝ F p (0, 1)| ≤ b) {p q : ℝ × ℝ} (hp : p ∈ I ×ˢ J) (hq : q ∈ I ×ˢ J) :
    |F p - F q| ≤ a * |p.1 - q.1| + b * |p.2 - q.2| := by
  have h1 : |F (p.1, q.2) - F q| ≤ a * |p.1 - q.1| := by
    simpa [Real.norm_eq_abs] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := I) (f := fun x => F (x, q.2))
      (fun x hx => ((hF (x, q.2) ⟨hx, hq.2⟩).1.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x q.2))).hasDerivWithinAt)
      (fun x hx => (hF (x, q.2) ⟨hx, hq.2⟩).2.1) hq.1 hp.1
  have h2 : |F p - F (p.1, q.2)| ≤ b * |p.2 - q.2| := by
    simpa [Real.norm_eq_abs] using hJ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := J) (f := fun y => F (p.1, y))
      (fun y hy => ((hF (p.1, y) ⟨hp.1, hy⟩).1.hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id y))).hasDerivWithinAt)
      (fun y hy => (hF (p.1, y) ⟨hp.1, hy⟩).2.2) hq.2 hp.2
  linarith [abs_sub_le (F p) (F (p.1, q.2)) (F q)]

/-- Slope bounds bound the derivative in every direction. -/
theorem abs_fderiv_apply_le {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {a b : ℝ}
    (ha : |fderiv ℝ F p (1, 0)| ≤ a) (hb : |fderiv ℝ F p (0, 1)| ≤ b) (v : ℝ × ℝ) :
    |fderiv ℝ F p v| ≤ a * |v.1| + b * |v.2| := by
  have h : fderiv ℝ F p v = v.1 * fderiv ℝ F p (1, 0) + v.2 * fderiv ℝ F p (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, mul_comm a, mul_comm b]
  gcongr

/-- Perturbations with small slopes of the stretch by `β` leave only zero at zero. -/
theorem eq_zero_of_slopes {x y d e β L₁ L₂ L₃ L₄ : ℝ} (hβ : 0 < β) (hL₂ : 0 ≤ L₂) (h4 : L₄ ≤ β / 2)
    (h : L₁ + L₂ * (2 * L₃ / β) < 1) (hd : |d| ≤ L₁ * |x| + L₂ * |y|)
    (he : |e| ≤ L₃ * |x| + L₄ * |y|) (h1 : x + d = 0) (h2 : β * y + e = 0) : x = 0 ∧ y = 0 := by
  have hy : |y| ≤ 2 * L₃ / β * |x| := by
    have : β * |y| ≤ L₃ * |x| + β / 2 * |y| := by
      rw [← abs_of_pos hβ, ← abs_mul, show β * y = -e by linarith, abs_neg, abs_of_pos hβ]
      exact he.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
    linarith
  have hxd : |x| = |d| := by rw [show x = -d by linarith, abs_neg]
  have hx : |x| ≤ (L₁ + L₂ * (2 * L₃ / β)) * |x| := by
    nlinarith [mul_le_mul_of_nonneg_left hy hL₂]
  have h0 : |x| = 0 := le_antisymm (by nlinarith [abs_nonneg x]) (abs_nonneg x)
  rw [h0, mul_zero] at hy
  exact ⟨abs_eq_zero.1 h0, abs_eq_zero.1 (le_antisymm hy (abs_nonneg y))⟩

section Extension

variable {c ρ : ℝ} {F : ℝ × ℝ → ℝ} (hρ : ρ < π) (hF : ∀ p : ℝ × ℝ, ρ ≤ |p.1| → F p = 0)

include hρ hF

/-- The repeated function is near a point a translate of the function. -/
theorem periodicWindow_eventuallyEq (p : ℝ × ℝ) :
    ∃ a, periodicWindow c F =ᶠ[𝓝 p] fun q => F (q - (a, 0)) := by
  set n := toIocDiv Real.two_pi_pos (-π) (p.1 - c)
  refine ⟨c + n * (2 * π), ?_⟩
  have hp : p.1 - c - n * (2 * π) ∈ Ioc (-π) (-π + 2 * π) := by
    simpa [n] using sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) (p.1 - c)
  have hπ := Real.pi_pos
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - p.1| < π - ρ :=
    ((continuous_fst.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const
      (by simpa using hρ)
  filter_upwards [hev] with q hq
  set w := toIocMod Real.two_pi_pos (-π) (q.1 - c)
  have hw : w ∈ Ioc (-π) (-π + 2 * π) := toIocMod_mem_Ioc _ _ _
  set t := q.1 - c - n * (2 * π)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = w + k * (2 * π) := by
    refine ⟨toIocDiv Real.two_pi_pos (-π) (q.1 - c) - n, ?_⟩
    have := self_sub_toIocMod Real.two_pi_pos (-π) (q.1 - c)
    simp only [zsmul_eq_mul] at this
    push_cast
    simp only [t, w]
    linarith
  show F (w, q.2) = F (q - (c + n * (2 * π), 0))
  rw [show q - (c + n * (2 * π), (0 : ℝ)) = (t, q.2) from Prod.ext (by simp [t]; ring) (by simp)]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [hk]
    simp
  have ht : |t| < π + (π - ρ) := by
    rw [abs_lt] at hq ⊢
    constructor <;> simp only [t] <;> linarith [hp.1, hp.2]
  have hwt : ρ ≤ |w| ∧ ρ ≤ |t| := by
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hs : 2 * π ≤ |w| + |t| := by
      calc 2 * π ≤ |(k : ℝ) * (2 * π)| := by
            rw [abs_mul, abs_of_pos Real.two_pi_pos]
            exact le_mul_of_one_le_left Real.two_pi_pos.le hk1
        _ = |t - w| := by rw [hk, add_sub_cancel_left]
        _ ≤ |w| + |t| := (abs_sub _ _).trans (add_comm _ _).le
    have hw' : |w| ≤ π := abs_le.2 ⟨hw.1.le, by linarith [hw.2]⟩
    constructor <;> linarith
  rw [hF _ hwt.1, hF _ hwt.2]

/-- The repeated function is smooth. -/
theorem contDiff_periodicWindow (hs : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (periodicWindow c F) :=
  contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨a, ha⟩ := periodicWindow_eventuallyEq hρ hF (c := c) p
    exact (hs.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq ha

/-- The repeated function has the slopes of the function. -/
theorem slopes_periodicWindow (hs : ContDiff ℝ ∞ F) {a b : ℝ}
    (hb : ∀ p, |fderiv ℝ F p (1, 0)| ≤ a ∧ |fderiv ℝ F p (0, 1)| ≤ b) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (periodicWindow c F) p ∧
      |fderiv ℝ (periodicWindow c F) p (1, 0)| ≤ a ∧
      |fderiv ℝ (periodicWindow c F) p (0, 1)| ≤ b := by
  obtain ⟨s, hs'⟩ := periodicWindow_eventuallyEq hρ hF (c := c) p
  refine ⟨((contDiff_periodicWindow hρ hF hs).differentiable (by simp)).differentiableAt, ?_⟩
  rw [hs'.fderiv_eq, fderiv_comp_sub (s, 0)]
  exact hb _

omit hρ in
/-- Away from the translates of the window the repeated function vanishes. -/
theorem periodicWindow_eq_zero {u y : ℝ} (hu : ∀ n : ℤ, ρ ≤ |u - c - n * (2 * π)|) :
    periodicWindow c F (u, y) = 0 := by
  refine hF _ ?_
  have := hu (toIocDiv Real.two_pi_pos (-π) (u - c))
  rwa [← zsmul_eq_mul, ← toIocMod] at this

end Extension

/-- **A cut off.**  A function with slopes at most `a`, `b` and values at most `d` on a box is
kept on the inner half box and made zero outside, with slopes at most `K d / σ + a` and
`K d / τ + b`. -/
theorem exists_flatCutoff : ∃ K > 0, ∀ {D : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {σ τ d a b : ℝ},
    IsOpen V → ContDiffOn ℝ ∞ D V → 0 < σ → 0 < τ → Icc (-σ) σ ×ˢ Icc (-τ) τ ⊆ V →
    0 ≤ a → 0 ≤ b → 0 ≤ d →
    (∀ p ∈ Icc (-σ) σ ×ˢ Icc (-τ) τ,
      |D p| ≤ d ∧ |fderiv ℝ D p (1, 0)| ≤ a ∧ |fderiv ℝ D p (0, 1)| ≤ b) →
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ p : ℝ × ℝ, σ ≤ |p.1| → F p = 0) ∧
      (∀ p : ℝ × ℝ, |p.1| ≤ σ / 2 → |p.2| ≤ τ / 2 → F p = D p) ∧
      (∀ p, D p = 0 → F p = 0) ∧
      ∀ p, |fderiv ℝ F p (1, 0)| ≤ K * d / σ + a ∧ |fderiv ℝ F p (0, 1)| ≤ K * d / τ + b := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  obtain ⟨K₀, hK₀⟩ := (φ.contDiff (n := ⊤)).continuous_deriv (by simp)
    |>.bounded_above_of_compact_support φ.hasCompactSupport.deriv
  set K := max K₀ 1
  refine ⟨K, by positivity, fun {D V σ τ d a b} hV hD hσ hτ hsub ha hb hd hbd => ?_⟩
  set C : ℝ × ℝ → ℝ := fun p => φ (p.1 / σ) * φ (p.2 / τ)
  have hC : ContDiff ℝ ∞ C :=
    (φ.contDiff.comp (contDiff_fst.div_const σ)).mul (φ.contDiff.comp (contDiff_snd.div_const τ))
  have hzero : ∀ p : ℝ × ℝ, σ ≤ |p.1| ∨ τ ≤ |p.2| → C p = 0 := fun p hp => by
    rcases hp with h | h <;> simp only [C]
    · rw [φ.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hσ]
        exact (one_le_div hσ).2 h), zero_mul]
    · rw [φ.zero_of_le_dist (x := p.2 / τ) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hτ]
        exact (one_le_div hτ).2 h), mul_zero]
  have hout : ∀ p ∉ Icc (-σ) σ ×ˢ Icc (-τ) τ, ∀ᶠ q in 𝓝 p, C q * D q = 0 := fun p hp => by
    filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hp] with q hq
    rw [hzero q ?_, zero_mul]
    by_contra h
    push Not at h
    exact hq ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩
  refine ⟨fun p => C p * D p, contDiff_iff_contDiffAt.2 fun p => ?_,
    fun p hp => by simp [hzero p (.inl hp)], fun p h1 h2 => ?_, fun p hp => by simp [hp],
    fun p => ?_⟩
  · by_cases hp : p ∈ Icc (-σ) σ ×ˢ Icc (-τ) τ
    · exact hC.contDiffAt.mul (hD.contDiffAt (hV.mem_nhds (hsub hp)))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout p hp)
  · show φ (p.1 / σ) * φ (p.2 / τ) * D p = D p
    rw [φ.one_of_mem_closedBall, φ.one_of_mem_closedBall, one_mul, one_mul] <;>
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div]
    · rw [abs_of_pos hτ, div_le_iff₀ hτ]
      show |p.2| ≤ 1 / 2 * τ
      linarith
    · rw [abs_of_pos hσ, div_le_iff₀ hσ]
      show |p.1| ≤ 1 / 2 * σ
      linarith
  · by_cases hp : p ∈ Icc (-σ) σ ×ˢ Icc (-τ) τ
    swap
    · have h0 : fderiv ℝ (fun q => C q * D q) p = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (hout p hp : _ =ᶠ[𝓝 p] fun _ => (0 : ℝ))]
        simp
      simp only [h0, zero_apply, abs_zero]
      constructor <;> positivity
    have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x =>
      ((φ.contDiff (n := ⊤)).differentiable (by simp)).differentiableAt
    have hCv : HasFDerivAt C
        (φ (p.1 / σ) • (deriv φ (p.2 / τ) • τ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          φ (p.2 / τ) • (deriv φ (p.1 / σ) • σ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      refine ((hφd _).hasDerivAt.comp_hasFDerivAt p ?_).mul
        ((hφd _).hasDerivAt.comp_hasFDerivAt p ?_)
      · simpa [div_eq_inv_mul] using (hasFDerivAt_fst (p := p)).const_mul σ⁻¹
      · simpa [div_eq_inv_mul] using (hasFDerivAt_snd (p := p)).const_mul τ⁻¹
    obtain ⟨hd', ha', hb'⟩ := hbd p hp
    have hDd : DifferentiableAt ℝ D p :=
      (hD.contDiffAt (hV.mem_nhds (hsub hp))).differentiableAt (by simp)
    rw [(hCv.fun_mul hDd.hasFDerivAt).fderiv]
    have hφ1 : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg φ.nonneg]; exact φ.le_one
    have hφK : ∀ x, |deriv φ x| ≤ K := fun x => (hK₀ x).trans (le_max_left _ _)
    have hbound : ∀ {x y s e r : ℝ}, 0 < s → |e| ≤ r →
        |φ x * φ y * e + D p * (φ y * (deriv φ x * s⁻¹))| ≤ K * d / s + r :=
      fun {x y s e r} hs he => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul (φ y), abs_mul (deriv φ x), abs_inv, abs_of_pos hs,
          add_comm, mul_comm K, div_eq_mul_inv, mul_assoc d]
        refine add_le_add (mul_le_mul hd' ?_ (by positivity) hd) ?_
        · exact (mul_le_of_le_one_left (by positivity) (hφ1 y)).trans
            (mul_le_mul_of_nonneg_right (hφK x) (by positivity))
        · exact (mul_le_of_le_one_left (abs_nonneg e)
            (mul_le_one₀ (hφ1 x) (abs_nonneg _) (hφ1 y))).trans he
    constructor
    · have := hbound (x := p.1 / σ) (y := p.2 / τ) hσ ha'
      convert this using 2
      simp [C]
    · have := hbound (x := p.2 / τ) (y := p.1 / σ) hτ hb'
      rw [mul_comm (φ (p.2 / τ))] at this
      convert this using 2
      simp [C]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The coordinates of `f` in the band near the point. -/
theorem exists_bandReading {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {f : ℝ × ℝ → S} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (hf : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f p) {u₀ : ℝ}
    (hf0 : f 0 = G (u₀, 0))
    (hcore : ∀ x, (x, (0 : ℝ)) ∈ W → f (x, 0) ∈ range fun u => G (u, 0))
    (hspeed : curveVelocity (fun x : ℝ => f (x, 0)) 0 =
      curveVelocity (fun u : ℝ => G (u, 0)) u₀)
    (hside : 0 < HS.bandArea f (f 0) 0) :
    ∃ (V : Set (ℝ × ℝ)) (D E : ℝ × ℝ → ℝ) (β : ℝ), 0 < β ∧ IsOpen V ∧ (0 : ℝ × ℝ) ∈ V ∧
      ContDiffOn ℝ ∞ D V ∧ ContDiffOn ℝ ∞ E V ∧ D 0 = 0 ∧ (∀ x, (x, (0 : ℝ)) ∈ V → E (x, 0) = 0) ∧
      fderiv ℝ D 0 (1, 0) = 0 ∧ fderiv ℝ E 0 (1, 0) = 0 ∧ fderiv ℝ E 0 (0, 1) = 0 ∧
      ∀ p ∈ V, G (u₀ + p.1 + D p, stripValue (β * p.2 + E p)) = f p := by
  have hb : |((u₀, 0) : ℝ × ℝ).2| < 1 := by simp
  have hloc := hG.isLocalDiffeomorphAt _ hb
  set g : ℝ × ℝ → ℝ × ℝ := hloc.localInverse ∘ f
  have hsrc : f 0 ∈ hloc.localInverse.source := hf0 ▸ hloc.localInverse_mem_source
  have hg0 : g 0 = (u₀, 0) := by
    show hloc.localInverse (f 0) = _
    rw [hf0]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hgs : ∀ p ∈ W, f p ∈ hloc.localInverse.source → ContDiffAt ℝ ∞ g p := fun p hp hp' =>
    contMDiffAt_iff_contDiffAt.1 ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hp')).comp p (hf p hp).contMDiffAt)
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ W ∧ f p ∈ hloc.localInverse.source ∧ |(g p).2| < 1 :=
    (show ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ W from hW.mem_nhds h0).and
      (((hf 0 h0).contMDiffAt.continuousAt.eventually_mem
        (hloc.localInverse_open_source.mem_nhds hsrc)).and
      (((continuous_snd.continuousAt.comp (hgs 0 h0 hsrc).continuousAt).abs).eventually_lt
        continuousAt_const (by simp [hg0])))
  obtain ⟨V, hV, hVo, hV0⟩ := _root_.eventually_nhds_iff.1 hev
  have hGg : ∀ p ∈ V, G (g p) = f p := fun p hp => hloc.localInverse_right_inv (hV p hp).2.1
  have hgd : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    ((hgs 0 h0 hsrc).differentiableAt (by simp)).hasFDerivAt
  -- the first derivatives
  have hg1 : fderiv ℝ g 0 (1, 0) = (1, 0) := by
    have hx : HasDerivAt (fun x : ℝ => g (x, 0)) (fderiv ℝ g 0 (1, 0)) 0 :=
      hgd.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 0)) rfl
    have hu : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) u₀ :=
      (hasDerivAt_id u₀).prodMk (hasDerivAt_const u₀ 0)
    have heq : (fun x : ℝ => f (x, 0)) =ᶠ[𝓝 0] G ∘ fun x => g (x, 0) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hVo.mem_nhds hV0 : V ∈ 𝓝 ((id (0 : ℝ)), (0 : ℝ)))] with x hx
      exact (hGg _ hx).symm
    change _ = curveVelocity (G ∘ fun u : ℝ => (u, (0 : ℝ))) u₀ at hspeed
    rw [hG.curveVelocity_eq hx heq, hG.curveVelocity_eq hu EventuallyEq.rfl,
      show g ((0 : ℝ), (0 : ℝ)) = (u₀, 0) from hg0] at hspeed
    exact hG.bandDeriv_injective hb hspeed
  set β := (fderiv ℝ g 0 (0, 1)).2
  have hβ : 0 < β := by
    have hGd := ((HS.contDiffAt_chart_band hG (x₀ := f 0) (p := (u₀, 0))
      (hf0 ▸ mem_chart_source ℂ (f 0))).differentiableAt one_ne_zero).hasFDerivAt
    rw [← hg0] at hGd
    have he : (fun r => chartAt ℂ (f 0) (f r)) =ᶠ[𝓝 0]
        (fun r => chartAt ℂ (f 0) (G r)) ∘ g := by
      filter_upwards [hVo.mem_nhds hV0] with p hp
      simp only [comp_apply, hGg p hp]
    have hA : 0 < HS.bandArea G (f 0) (u₀, 0) := hf0 ▸ hG.bandArea_pos hpos hb
    rw [HS.bandArea, he.fderiv_eq, (hGd.comp 0 hgd).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Isotopy.signedArea_map, hg1, hg0] at hside
    simp only [one_mul, zero_mul, sub_zero] at hside
    exact pos_of_mul_pos_left hside hA.le
  set D : ℝ × ℝ → ℝ := fun p => (g p).1 - u₀ - p.1
  set E : ℝ × ℝ → ℝ := fun p => stripInverse (g p).2 - β * p.2
  have hD : HasFDerivAt D (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g 0)) -
      ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    (hgd.fst.sub_const u₀).sub hasFDerivAt_fst
  have hsi : HasDerivAt stripInverse 1 (g 0).2 := by
    have h : HasDerivAt stripInverse (1 : ℝ) 0 := by
      have := (hasDerivAt_id (0 : ℝ)).div
        ((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).sqrt (by simp)) (by simp)
      exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    rwa [hg0]
  have hE : HasFDerivAt E (((1 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g 0)) -
      β • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    have h := hsi.comp_hasFDerivAt (0 : ℝ × ℝ) (f := fun p => (g p).2) hgd.snd
    exact h.sub
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul β)
  refine ⟨V, D, E, β, hβ, hVo, hV0,
    fun p hp => ?_, fun p hp => ?_, by simp [D, hg0], fun x hx => ?_, ?_, ?_, ?_, fun p hp => ?_⟩
  · exact (((hgs p (hV p hp).1 (hV p hp).2.1).fst.sub contDiffAt_const).sub
      contDiffAt_fst).contDiffWithinAt
  · exact (((Isotopy.contDiffAt_stripInverse (hV p hp).2.2).comp p
      (hgs p (hV p hp).1 (hV p hp).2.1).snd).sub
        (contDiffAt_const.mul contDiffAt_snd)).contDiffWithinAt
  · obtain ⟨u, hu⟩ := hcore x (hV _ hx).1
    obtain ⟨h2, -⟩ := hG.injective (g (x, 0)) (u, 0) (hV _ hx).2.2 (by simp)
      ((hGg _ hx).trans hu.symm)
    simp [E, h2, Isotopy.stripInverse]
  · rw [hD.fderiv]
    simp [hg1]
  · rw [hE.fderiv]
    simp [hg1]
  · rw [hE.fderiv]
    simp [β]
  · simp only [D, E]
    rw [show u₀ + p.1 + ((g p).1 - u₀ - p.1) = (g p).1 by ring, add_sub_cancel,
      Isotopy.stripValue_stripInverse (hV p hp).2.2]
    exact hGg p hp

/-- **A band with a prescribed window.** -/
theorem exists_band_window {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {f : ℝ × ℝ → S} {W : Set (ℝ × ℝ)} (hW : IsOpen W) (h0 : (0 : ℝ × ℝ) ∈ W)
    (hf : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f p) {u₀ : ℝ}
    (hf0 : f 0 = G (u₀, 0))
    (hcore : ∀ x, (x, (0 : ℝ)) ∈ W → f (x, 0) ∈ range fun u => G (u, 0))
    (hspeed : curveVelocity (fun x : ℝ => f (x, 0)) 0 =
      curveVelocity (fun u : ℝ => G (u, 0)) u₀)
    (hside : 0 < HS.bandArea f (f 0) 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (Φ : ℝ × ℝ → ℝ × ℝ) (μ : ℝ), 0 < μ ∧ ContDiff ℝ ∞ Φ ∧
      IsBand (G ∘ Φ) ∧ IsPositiveAt (G ∘ Φ) 0 ∧ (∀ p : ℝ × ℝ, |p.2| < 1 → |(Φ p).2| < 1) ∧
      (∀ u, (Φ (u, 0)).2 = 0) ∧ StrictMono (fun u => (Φ (u, 0)).1) ∧
      (∀ u, (∀ n : ℤ, ρ ≤ |u - u₀ - n * (2 * π)|) → Φ (u, 0) = (u, 0)) ∧
      ∀ x y, |x| ≤ μ → |y| ≤ μ → G (Φ (u₀ + x, y)) = f (x, y) := by
  obtain ⟨V, D, E, β, hβ, hVo, hV0, hD, hE, hD0, hE0, hD1, hE1, hE2, hfV⟩ :=
    exists_bandReading hG hpos hW h0 hf hf0 hcore hspeed hside
  obtain ⟨K, hK, hcut⟩ := exists_flatCutoff
  -- the flatness `κ` of the boxes and the slope `η` at the point
  set A := |fderiv ℝ D 0 (0, 1)| + 1
  have hA : 0 < A := by positivity
  set κ := min 1 (1 / (4 * (K * A)))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκK : K * A * κ ≤ 1 / 4 := by
    calc K * A * κ ≤ K * A * (1 / (4 * (K * A))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 4 := by field_simp
  obtain ⟨η, hη0, hη1, hη4, hη⟩ : ∃ η, 0 < η ∧ η < 1 ∧ (K + 1) * η ≤ β / 2 ∧
      K * (η + A * κ) + η + (K * (η + A * κ) / κ + A) * (2 * (K * η * κ + η) / β) < 1 := by
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), η < 1 ∧ (K + 1) * η < β / 2 ∧
        K * (η + A * κ) + η + (K * (η + A * κ) / κ + A) * (2 * (K * η * κ + η) / β) < 1 :=
      (eventually_lt_nhds one_pos).and ((ContinuousAt.eventually_lt (by fun_prop)
        continuousAt_const (by simpa using hβ)).and (ContinuousAt.eventually_lt (by fun_prop)
          continuousAt_const (by simp; linarith)))
    obtain ⟨η, ⟨a, b, c⟩, h⟩ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    exact ⟨η, h, a, b.le, c⟩
  have hslope : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F V → ∀ v : ℝ × ℝ, ∀ r : ℝ,
      |fderiv ℝ F 0 v| < r → ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |fderiv ℝ F p v| < r :=
    fun {F} hF v r hr => by
      have hc : ContinuousAt (fderiv ℝ F) 0 :=
        (hF.contDiffAt (hVo.mem_nhds hV0)).continuousAt_fderiv (by simp)
      exact ((hc.clm_apply continuousAt_const).abs).eventually_lt continuousAt_const hr
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff_ball.1 ((show
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ V from hVo.mem_nhds hV0).and
    ((hslope hD (1, 0) η (by simp [hD1, hη0])).and
    ((hslope hD (0, 1) A (lt_add_one _)).and ((hslope hE (1, 0) η (by simp [hE1, hη0])).and
      (hslope hE (0, 1) η (by simp [hE2, hη0]))))))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr Real.pi_pos)] with ρ hρ
  obtain ⟨hρr, hρπ⟩ := lt_min_iff.1 hρ.2
  have hρ0 := hρ.1
  set τ := κ * ρ
  have hτ : 0 < τ := mul_pos hκ hρ0
  have hτρ : τ ≤ ρ := mul_le_of_le_one_left hρ0.le (min_le_left _ _)
  set B := Icc (-ρ) ρ ×ˢ Icc (-τ) τ
  have hB : ∀ p ∈ B, p ∈ V ∧ |fderiv ℝ D p (1, 0)| < η ∧ |fderiv ℝ D p (0, 1)| < A ∧
      |fderiv ℝ E p (1, 0)| < η ∧ |fderiv ℝ E p (0, 1)| < η := fun p hp => by
    refine hbox p ?_
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt ((abs_le.2 hp.1).trans_lt hρr) (((abs_le.2 hp.2).trans hτρ).trans_lt hρr)
  have hdiff : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F V → ∀ p ∈ B, DifferentiableAt ℝ F p :=
    fun hF p hp => (hF.contDiffAt (hVo.mem_nhds (hB p hp).1)).differentiableAt (by simp)
  have hDB : ∀ p ∈ B, |D p| ≤ η * ρ + A * τ := fun p hp => by
    have h := abs_sub_le_of_slopes (convex_Icc (-ρ) ρ) (convex_Icc (-τ) τ)
      (fun q hq => ⟨hdiff hD q hq, (hB q hq).2.1.le, (hB q hq).2.2.1.le⟩) hp
      (q := 0) ⟨⟨by simp [hρ0.le], hρ0.le⟩, ⟨by simp [hτ.le], hτ.le⟩⟩
    rw [hD0, sub_zero] at h
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (abs_le.2 hp.1) hη0.le)
      (mul_le_mul_of_nonneg_left (abs_le.2 hp.2) hA.le))
  have hEB : ∀ p ∈ B, |E p| ≤ η * τ := fun p hp => by
    have hp0 : (p.1, (0 : ℝ)) ∈ B := ⟨hp.1, by simp [hτ.le]⟩
    have h := abs_sub_le_of_slopes (convex_Icc (-ρ) ρ) (convex_Icc (-τ) τ)
      (fun q hq => ⟨hdiff hE q hq, (hB q hq).2.2.2.1.le, (hB q hq).2.2.2.2.le⟩) hp hp0
    simp only [hE0 _ (hB _ hp0).1, sub_zero, sub_self, abs_zero, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.2 hp.2) hη0.le)
  obtain ⟨D', hD's, hD'z, hD'e, -, hD'b⟩ := hcut (d := η * ρ + A * τ) hVo hD hρ0 hτ
    (fun p hp => (hB p hp).1) hη0.le hA.le (by positivity)
    fun p hp => ⟨hDB p hp, (hB p hp).2.1.le, (hB p hp).2.2.1.le⟩
  obtain ⟨E', hE's, hE'z, hE'e, hE'0, hE'b⟩ := hcut (d := η * τ) hVo hE hρ0 hτ
    (fun p hp => (hB p hp).1) hη0.le hη0.le (by positivity)
    fun p hp => ⟨hEB p hp, (hB p hp).2.2.2.1.le, (hB p hp).2.2.2.2.le⟩
  set L₁ := K * (η * ρ + A * τ) / ρ + η
  set L₂ := K * (η * ρ + A * τ) / τ + A
  set L₃ := K * (η * τ) / ρ + η
  set L₄ := K * (η * τ) / τ + η
  have hL₂ : 0 ≤ L₂ := by positivity
  have hL₄ : L₄ ≤ β / 2 := by
    refine le_of_eq_of_le ?_ hη4
    simp only [L₄]
    field_simp
  have hL : L₁ + L₂ * (2 * L₃ / β) < 1 := by
    refine lt_of_eq_of_lt ?_ hη
    simp only [L₁, L₂, L₃, τ]
    field_simp
  set P := periodicWindow u₀ D'
  set Q := periodicWindow u₀ E'
  have hPb := fun p => slopes_periodicWindow hρπ hD'z hD's hD'b (c := u₀) p
  have hQb := fun p => slopes_periodicWindow hρπ hE'z hE's hE'b (c := u₀) p
  have hPs : ContDiff ℝ ∞ P := contDiff_periodicWindow hρπ hD'z hD's
  have hQs : ContDiff ℝ ∞ Q := contDiff_periodicWindow hρπ hE'z hE's
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + P p, stripValue (β * p.2 + Q p))
  have hΦs : ContDiff ℝ ∞ Φ := (contDiff_fst.add hPs).prodMk
    (Isotopy.contDiff_stripValue.comp ((contDiff_const.mul contDiff_snd).add hQs))
  have hinj : Injective Φ := fun p q hpq => by
    have h1 : p.1 + P p = q.1 + P q := congrArg Prod.fst hpq
    have h2 : β * p.2 + Q p = β * q.2 + Q q :=
      Isotopy.strictMono_stripValue.injective (congrArg Prod.snd hpq)
    obtain ⟨e1, e2⟩ := eq_zero_of_slopes hβ hL₂ hL₄ hL
      (x := p.1 - q.1) (y := p.2 - q.2) (d := P p - P q) (e := Q p - Q q)
      (abs_sub_le_of_slopes convex_univ convex_univ (fun z _ => hPb z)
        ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)
      (abs_sub_le_of_slopes convex_univ convex_univ (fun z _ => hQb z)
        ⟨trivial, trivial⟩ ⟨trivial, trivial⟩)
      (by linarith) (by linarith)
    exact Prod.ext (sub_eq_zero.1 e1) (sub_eq_zero.1 e2)
  have hbij : ∀ p, Bijective (fderiv ℝ Φ p) := fun p => by
    have hs := Isotopy.hasDerivAt_stripValue (β * p.2 + Q p)
    have hz : HasFDerivAt (fun q : ℝ × ℝ => β * q.2 + Q q)
        (β • ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Q p) p :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul β).add (hQb p).1.hasFDerivAt
    have hsz := hs.comp_hasFDerivAt p hz
    have hd : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ P p).prod
        ((1 / ((1 + (β * p.2 + Q p) ^ 2) * √(1 + (β * p.2 + Q p) ^ 2))) •
          (β • ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Q p))) p :=
      (hasFDerivAt_fst.add (hPb p).1.hasFDerivAt).prodMk hsz
    rw [hd.fderiv]
    set T := (ContinuousLinearMap.fst ℝ ℝ ℝ + fderiv ℝ P p).prod
        ((1 / ((1 + (β * p.2 + Q p) ^ 2) * √(1 + (β * p.2 + Q p) ^ 2))) •
          (β • ContinuousLinearMap.snd ℝ ℝ ℝ + fderiv ℝ Q p))
    have hTi : Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
      have hc : (1 / ((1 + (β * p.2 + Q p) ^ 2) * √(1 + (β * p.2 + Q p) ^ 2))) ≠ 0 := by
        positivity
      have h1 : v.1 + fderiv ℝ P p v = 0 := congrArg Prod.fst hv
      have h2 : β * v.2 + fderiv ℝ Q p v = 0 :=
        (mul_eq_zero.1 (congrArg Prod.snd hv)).resolve_left hc
      obtain ⟨e1, e2⟩ := eq_zero_of_slopes hβ hL₂ hL₄ hL
        (abs_fderiv_apply_le (hPb p).2.1 (hPb p).2.2 v)
        (abs_fderiv_apply_le (hQb p).2.1 (hQb p).2.2 v) h1 h2
      exact Prod.ext e1 e2
    exact ⟨hTi, (LinearMap.injective_iff_surjective (f := (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hTi⟩
  have hband : IsBand (G ∘ Φ) := hG.comp hΦs (fun p => Isotopy.abs_stripValue_lt _)
    (fun u y => by ext <;> simp [Φ, P, Q, periodicWindow_add]; ring) hinj hbij
  have hzero : ∀ u, Q (u, 0) = 0 := fun u => by
    simp only [Q, periodicWindow]
    set w := toIocMod Real.two_pi_pos (-π) (u - u₀)
    rcases le_or_gt ρ |w| with h | h
    · exact hE'z _ h
    · exact hE'0 _ (hE0 w (hB _ ⟨abs_le.1 h.le, by simp [hτ.le]⟩).1)
  have hwin : ∀ x y, |x| ≤ τ / 2 → |y| ≤ τ / 2 → G (Φ (u₀ + x, y)) = f (x, y) :=
    fun x y hx hy => by
    have hxρ : |x| ≤ ρ / 2 := by linarith
    have hxπ : |x| < π := by linarith
    simp only [Φ, P, Q, periodicWindow_of_abs_lt _ hxπ, hD'e (x, y) hxρ hy, hE'e (x, y) hxρ hy]
    exact hfV (x, y) (hB _ ⟨abs_le.1 (by linarith), abs_le.1 (by linarith)⟩).1
  refine ⟨Φ, τ / 2, half_pos hτ, hΦs, hband, ?_, fun p _ => Isotopy.abs_stripValue_lt _,
    fun u => by simp [Φ, hzero, Isotopy.stripValue], fun u v huv => ?_, fun u hu => ?_, hwin⟩
  · -- the orientation is that of `f`
    refine (hband.bandArea_pos_iff (p := (u₀, 0)) (by simp)).1 ?_
    have hv : (G ∘ Φ) (u₀, 0) = f 0 := by
      have h0τ : |(0 : ℝ)| ≤ τ / 2 := by simpa using (half_pos hτ).le
      simpa [Prod.mk_zero_zero] using hwin 0 0 h0τ h0τ
    have he : (fun q => chartAt ℂ (f 0) (f q)) =ᶠ[𝓝 0]
        fun q => (fun r => chartAt ℂ (f 0) ((G ∘ Φ) r)) ((u₀, 0) + q) := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) (half_pos hτ)] with q hq
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hq
      simp only [comp_apply]
      rw [show ((u₀, 0) : ℝ × ℝ) + q = (u₀ + q.1, q.2) from Prod.ext rfl (zero_add _),
        hwin q.1 q.2 hq.1 hq.2]
    rw [HS.bandArea, he.fderiv_eq,
      fderiv_comp_add_left (f := fun r => chartAt ℂ (f 0) ((G ∘ Φ) r))] at hside
    simp only [add_zero] at hside
    rw [hv]
    exact hside
  · have hb : ∀ z, |P z - P (v, 0)| ≤ L₁ * |z.1 - v| + L₂ * |z.2 - 0| := fun z =>
      abs_sub_le_of_slopes convex_univ convex_univ (fun w _ => hPb w)
        ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
    have h := abs_le.1 (hb (u, 0))
    rw [sub_self, abs_zero, mul_zero, add_zero, abs_of_neg (sub_neg.2 huv)] at h
    have hL1 : L₁ < 1 := by
      have : 0 ≤ L₂ * (2 * L₃ / β) := by positivity
      linarith
    show u + P (u, 0) < v + P (v, 0)
    nlinarith [h.1, h.2, sub_pos.2 huv]
  · simp [Φ, P, hzero, periodicWindow_eq_zero hD'z hu, Isotopy.stripValue]

end FloerTheory.BorderedUniqueness.Lower

end

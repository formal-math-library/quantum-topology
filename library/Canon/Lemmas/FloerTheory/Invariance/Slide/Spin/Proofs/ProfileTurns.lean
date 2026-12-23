/-
Lemmas only: turns of loops and velocities under scalings of the heights.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ProfileCurve
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseExists
import Canon.Lemmas.FloerAnalysis.SpinClass.PlaneHoles
import Canon.Lemmas.FloerAnalysis.SpinClass.RoundTurns

/-!
# Round bands under scalings of the heights

Scaling the heights by a positive profile is a homeomorphism of the plane keeping the abscissas.
It is joined to the identity by such scalings, so a round circle carried by it goes about a point
as often as the circle about the preimage; and the image of the horizontal vector keeps a positive
real part, so it does not turn along loops.

## Main results

* `FloerTheory.Slide.winds_profileMap_sub`: the turns of a carried circle about a point.
* `FloerTheory.Slide.exists_bandWidth`: thin round bands stay near their carried circle.
* `FloerTheory.Slide.winds_normal_discVel_comp`: turns in a disc composed with the scaling.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy FloerAnalysis.SpinClass FarFloer.Signs

noncomputable section

namespace FloerTheory.Slide

/-- The scaling is continuous. -/
theorem continuous_profileMap {k : ℝ → ℝ} (hk : Continuous k) : Continuous (profileMap k) := by
  unfold profileMap
  fun_prop

/-- The scaling by the inverse profile inverts it. -/
theorem profileMap_inv {k : ℝ → ℝ} (hk : ∀ x, 0 < k x) (z : ℂ) :
    profileMap (fun x => (k x)⁻¹) (profileMap k z) = z ∧
      profileMap k (profileMap (fun x => (k x)⁻¹) z) = z := by
  have h := (Real.sqrt_pos.2 (hk z.re)).ne'
  constructor <;> refine Complex.ext (by simp) ?_ <;>
    simp [Real.sqrt_inv, h]

/-- The form of the curve with a profile is that of the round circle at the preimage. -/
theorem mul_roundForm_profileMap_inv {k : ℝ → ℝ} (hk : ∀ x, 0 < k x) (a b : ℝ) (z : ℂ) :
    k z.re * roundForm a b (profileMap (fun x => (k x)⁻¹) z) =
      (z.re - a) * (z.re - b) * k z.re + z.im ^ 2 := by
  rw [roundForm_eq, profileMap_re, profileMap_im, mul_pow, Real.sq_sqrt (inv_pos.2 (hk _)).le]
  field_simp [(hk z.re).ne']

/-- A carried circle goes about a point as the circle about its preimage. -/
theorem winds_profileMap_sub {k : ℝ → ℝ} (hk : Continuous k) (hpos : ∀ x, 0 < k x) {c ρ : ℝ}
    {q : ℂ} {n : ℤ} (hne : ∀ θ, (c : ℂ) + ρ * rim θ ≠ q)
    (h : Winds (fun θ => (c : ℂ) + ρ * rim θ - q) n) :
    Winds (fun θ => profileMap k ((c : ℂ) + ρ * rim θ) - profileMap k q) n := by
  set G : ℝ → ℝ → ℂ := fun τ θ => profileMap (fun x => (1 - τ) + τ * k x) ((c : ℂ) + ρ * rim θ) -
    profileMap (fun x => (1 - τ) + τ * k x) q with hG
  have h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, G τ θ ≠ 0 := by
    intro τ hτ θ e
    have hp : ∀ x, 0 < (1 - τ) + τ * k x := fun x => by
      rcases hτ.1.eq_or_lt with rfl | h0
      · simp
      · nlinarith [hτ.2, mul_pos h0 (hpos x)]
    refine hne θ ?_
    rw [← (profileMap_inv hp ((c : ℂ) + ρ * rim θ)).1, sub_eq_zero.1 e, (profileMap_inv hp q).1]
  have hend := (winds_iff_of_homotopy (G := G) (Continuous.continuousOn (by
      simp only [hG, profileMap, Function.uncurry_def]
      fun_prop [rim])) h0
    (fun τ _ θ => by simp only [hG, periodic_rim θ]) (n := n)).1 (by
      convert h using 1
      funext θ
      simp only [hG]
      rw [profileMap_of_eq_one (by simp), profileMap_of_eq_one (by simp)])
  convert hend using 1
  funext θ
  simp [hG]

/-- Thin round bands stay near their carried circle. -/
theorem exists_bandWidth {k : ℝ → ℝ} (hk : Continuous k) {O : Set ℂ} (hO : IsOpen O)
    {c R δ₀ r₀ : ℝ} (hR : 0 < R) (hδ₀ : 0 < δ₀) (hr₀ : r₀ < R)
    (hmem : ∀ θ : ℝ, profileMap k ((c : ℂ) + R * rim θ) ∈ O) :
    ∃ δ', 0 < δ' ∧ δ' ≤ δ₀ ∧ ∀ θ y : ℝ, |y| ≤ 2 →
      profileMap k (roundPoint c R δ' (θ, y)) ∈ O ∧ r₀ < roundRadius R δ' y := by
  have hg : Continuous fun p : ℝ × ℂ => profileMap k ((c : ℂ) + (p.1 : ℂ) * p.2) :=
    (continuous_profileMap hk).comp (by fun_prop)
  have hnear : ∀ᶠ ρ : ℝ in 𝓝 R, (∀ ζ ∈ sphere (0 : ℂ) 1, profileMap k ((c : ℂ) + (ρ : ℂ) * ζ) ∈ O) ∧
      r₀ < ρ := by
    refine ((isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun ζ hζ => ?_).and
      (eventually_gt_nhds hr₀)
    refine hg.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
    have e : rim ζ.arg = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at this
    show profileMap k ((c : ℂ) + (R : ℂ) * ζ) ∈ O
    rw [← e]
    exact hmem _
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨min δ₀ (ε / 5), by positivity, min_le_left _ _, fun θ y hy => ?_⟩
  have hρ := abs_roundRadius_sub_le (R := R) (δ := min δ₀ (ε / 5)) hR (by positivity) hy
  obtain ⟨h1, h2⟩ := hb (y := roundRadius R (min δ₀ (ε / 5)) y)
    (by rw [Real.dist_eq]; linarith [min_le_right δ₀ (ε / 5)])
  exact ⟨h1 (rim θ) (mem_sphere_zero_iff_norm.2 (norm_rim θ)), h2⟩

/-- Small heights on either side give radii apart from the middle one. -/
theorem roundRadius_sides {R δ d : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hd : 0 < d) :
    (∀ e ∈ Icc d (1 / 4), ∀ s : ℤ, s = 1 ∨ s = -1 → roundRadius R δ (s * e) ∈
      Icc (roundRadius R δ (-(1 / 4))) (roundRadius R δ (-d)) ∪
        Icc (roundRadius R δ d) (roundRadius R δ (1 / 4))) ∧
    roundRadius R δ (-d) < R ∧ R < roundRadius R δ d := by
  have hm := strictMono_roundRadius hR hδ
  have h0 : roundRadius R δ 0 = R := by simp [roundRadius, Real.sqrt_sq hR.le]
  refine ⟨fun e he s hs => ?_, (hm (neg_lt_zero.2 hd)).trans_eq h0,
    h0.symm.trans_lt (hm hd)⟩
  rcases hs with rfl | rfl <;> push_cast
  · exact Or.inr ⟨hm.monotone (by linarith [he.1]), hm.monotone (by linarith [he.2])⟩
  · exact Or.inl ⟨hm.monotone (by linarith [he.2]), hm.monotone (by linarith [he.1])⟩

/-- The image of the horizontal vector under a scaling has real part one. -/
theorem re_fderiv_profileMap {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hpos : ∀ x, 0 < k x) (z : ℂ) :
    (fderiv ℝ (profileMap k) z 1).re = 1 := by
  have hd : DifferentiableAt ℝ (profileMap k) z :=
    ((contDiffOn_profileMap' hk).differentiableOn (by simp)).differentiableAt
      ((isOpen_lt continuous_const (hk.continuous.comp Complex.continuous_re)).mem_nhds (hpos _))
  have h := (Complex.reCLM.hasFDerivAt.comp z hd.hasFDerivAt).unique
    ((Complex.reCLM.hasFDerivAt (x := z)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => profileMap_re k w))
  simpa using congrArg (fun T : ℂ →L[ℝ] ℝ => T 1) h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {ψ : ℂ → S} {O : Set ℂ}

omit [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- Vectors in a disc composed with a map of the plane. -/
theorem discVel_comp (hψ : BP.IsDisc ψ O) {h : ℂ → ℂ} {z : ℂ} (hz : h z ∈ O)
    (hd : DifferentiableAt ℝ h z) (v : ℂ) :
    discVel ι L (ψ ∘ h) z v = discVel ι L ψ (h z) (fderiv ℝ h z v) := by
  have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ h) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (h z)).comp (fderiv ℝ h z) := by
    rw [mfderiv_comp z (hψ.mdifferentiableAt hz) hd.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  unfold discVel
  rw [e]
  rfl

/-- **Turns in a scaled disc.**  The normal coordinate of the horizontal vector of a disc composed
with a scaling turns along a loop as that of the disc along the carried loop. -/
theorem winds_normal_discVel_comp (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hψ : BP.IsDisc ψ O)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hpos : ∀ x, 0 < k x)
    {P : Set M} {r : M → ℂ × ℂ} (hr : ContinuousOn r P)
    (hrp : ∀ q ∈ P, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0)
    {ζ : ℝ → ℂ} (hζ : Continuous ζ) (hζp : Periodic ζ (2 * π))
    (hζO : ∀ t, profileMap k (ζ t) ∈ O) (hζP : ∀ t, ι (ψ (profileMap k (ζ t))) ∈ P) {n : ℤ}
    (hn : Winds (fun t => normal (r (ι (ψ (profileMap k (ζ t)))))
      (discVel ι L ψ (profileMap k (ζ t)) 1)) n) :
    Winds (fun t => normal (r (ι ((ψ ∘ profileMap k) (ζ t))))
      (discVel ι L (ψ ∘ profileMap k) (ζ t) 1)) n := by
  have hcd : ContDiff ℝ ∞ (profileMap k) := by
    exact contDiffOn_univ.1 ((contDiffOn_profileMap' hk).mono fun z _ => hpos z.re)
  set v : ℝ → ℂ := fun t => fderiv ℝ (profileMap k) (ζ t) 1 with hv
  have hvre : ∀ t, 0 < (v t).re := fun t => by simp [hv, re_fderiv_profileMap hk hpos]
  have hv0 : ∀ t, v t ≠ 0 := fun t e => by simpa [e] using hvre t
  have hvc : Continuous v :=
    ((hcd.continuous_fderiv (by simp)).comp hζ).clm_apply continuous_const
  have hvp : Periodic v (2 * π) := fun t => by simp only [hv, hζp t]
  have hwv : Winds v 0 := winds_zero_of_convex (μ := id) (convex_halfSpace_re_gt 0)
    continuousOn_id (fun x hx e => by simp [show x = 0 from e] at hx) hvc hvre hvp
  have h := winds_normal_discVel hι hLc hψ hτ hsign hr hrp
    (ζ := fun t => profileMap k (ζ t)) ((continuous_profileMap hk.continuous).comp hζ) hζO hζP
    hvc hv0 (fun t => by simp only [hζp t]) hvp hn hwv
  rw [mul_zero, add_zero] at h
  convert h using 1
  funext t
  rw [discVel_comp hψ (hζO t) (hcd.differentiable (by simp) _)]
  rfl

end FloerTheory.Slide

end

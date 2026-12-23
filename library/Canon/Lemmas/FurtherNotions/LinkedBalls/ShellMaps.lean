/-
Diffeomorphisms of a shell of four-space that fix both its spheres.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereGerm
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Diffeomorphisms of a shell

The shell is the part of `ℝ⁴` between the spheres of radius `1/2` and `1`.  A diffeomorphism of it
that fixes both spheres pointwise, but not their neighbourhoods, is a composite of three: the last
stage of an isotopy near the inner sphere, a diffeomorphism with compact support between the
spheres, and the last stage of an isotopy near the outer sphere.

## Main results

* `FurtherNotions.LinkedBalls.uniqueDiffOn_shell`: derivatives within the shell are unique.
* `FurtherNotions.LinkedBalls.exists_outer_family`, `FurtherNotions.LinkedBalls.exists_inner_family`: the
  two isotopies.
* `FurtherNotions.LinkedBalls.exists_shell_factors`: the three factors.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Function Metric Filter Manifold FloerLinks.LinkedBall

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The shell between the spheres of radius one half and one. -/
def shell : Set E4 := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

/-- Derivatives within the shell are unique. -/
theorem uniqueDiffOn_shell : UniqueDiffOn ℝ shell := fun x hx => by
  have h0 : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hx.1
  set c : E4 := (3 / 4 * ‖x‖⁻¹) • x with hc
  have hcn : ‖c‖ = 3 / 4 := by
    rw [hc, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ h0.ne',
      mul_one]
  have hxc : x ∈ closedBall c (1 / 4) := by
    have e : x - c = (1 - 3 / 4 * ‖x‖⁻¹) • x := by rw [hc, sub_smul, one_smul]
    have e' : (1 - 3 / 4 * ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 3 / 4 := by field_simp
    rw [mem_closedBall, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← abs_of_pos h0,
      ← abs_mul, abs_of_pos h0, e', abs_le]
    constructor <;> linarith [hx.1, hx.2]
  refine (uniqueDiffOn_convex (convex_closedBall c (1 / 4)) ⟨c, ?_⟩ x hxc).mono fun y hy => ?_
  · exact ball_subset_interior_closedBall (mem_ball_self (by norm_num))
  · have h := abs_le.1 ((abs_norm_sub_norm_le y c).trans (mem_closedBall_iff_norm.1 hy))
    rw [hcn] at h
    constructor <;> linarith [h.1, h.2]

variable {D : E4 → E4}

/-- Near a point of the shell a map of the space that agrees there with a map of the shell has its
differentials. -/
theorem bijective_fderiv_of_eq {g : E4 → E4} {x : E4} (hx : x ∈ shell)
    (hd : Bijective (fderivWithin ℝ D shell x)) (hg : DifferentiableAt ℝ g x)
    (h : ∀ᶠ y in 𝓝[shell] x, g y = D y) (hgx : g x = D x) : Bijective (fderiv ℝ g x) := by
  rwa [← hg.fderivWithin (uniqueDiffOn_shell x hx), EventuallyEq.fderivWithin_eq h hgx]

/-- **The germ at the outer sphere.**  Near the outer sphere a diffeomorphism of the shell that
fixes that sphere pointwise is the last stage of an isotopy supported near it. -/
theorem exists_outer_family (hD : ContDiffOn ℝ ∞ D shell) (hmaps : MapsTo D shell shell)
    (hd : ∀ x ∈ shell, Bijective (fderivWithin ℝ D shell x)) (h1 : ∀ x, ‖x‖ = 1 → D x = x) :
    ∃ Θ : ℝ → E4 → E4, IsSupportedFamily {x | 3 / 4 < ‖x‖ ∧ ‖x‖ < 2} Θ ∧
      (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧ (∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), ‖x‖ ≤ 1 → Θ 1 x = D x := by
  obtain ⟨g, hg, hgD⟩ := exists_contDiff_eventually_eq_inner (a := 1 / 2) (by norm_num)
    (hD.mono fun x hx => ⟨le_of_lt hx.1, hx.2⟩)
  have hS : ∀ x ∈ sphere (0 : E4) 1, x ∈ shell := fun x hx => by
    rw [mem_sphere_zero_iff_norm] at hx
    exact ⟨by rw [hx]; norm_num, hx.le⟩
  have hgx : ∀ x ∈ sphere (0 : E4) 1, g x = x := fun x hx =>
    ((hgD.self_of_nhdsSet x hx) (mem_sphere_zero_iff_norm.1 hx).le).trans
      (h1 x (mem_sphere_zero_iff_norm.1 hx))
  have hloc : ∀ x ∈ sphere (0 : E4) 1, ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 → g y = D y :=
    eventually_nhdsSet_iff_forall.1 hgD
  obtain ⟨Θ, h, hfix, hball, hag⟩ := exists_supportedFamily_sphereGerm isOpen_univ
    (subset_univ _) hg.contDiffOn hgx (fun x hx => by
      have hn := mem_sphere_zero_iff_norm.1 hx
      have hp := inner_fderiv_self_pos hn (hg.differentiable (by simp) x)
        (bijective_fderiv_of_eq (hS x hx) (hd x (hS x hx)) (hg.differentiable (by simp) x)
          (by
            filter_upwards [mem_nhdsWithin_of_mem_nhds (hloc x hx), self_mem_nhdsWithin]
              with y hy hy' using hy hy'.2)
          (by rw [hgx x hx, h1 x hn]))
        (fun y hy => by rw [hgx y hy, mem_sphere_zero_iff_norm.1 hy])
        (by
          filter_upwards [hloc x hx, (isOpen_lt continuous_const continuous_norm).mem_nhds
            (show (1 / 2 : ℝ) < ‖x‖ by rw [hn]; norm_num)] with y hy hy' hy1
          rw [hy hy1]
          exact (hmaps ⟨le_of_lt hy', hy1⟩).2)
      rwa [hgx x hx] at hp) (r := 3 / 4) (by norm_num)
  refine ⟨Θ, h, fun t x hx => hfix t x (mem_sphere_zero_iff_norm.2 hx), hball, ?_⟩
  filter_upwards [hag, hgD] with x hx hx' hx1
  rw [hx, hx' hx1]

/-- Halving and doubling cancel. -/
theorem half_smul_two_smul (x : E4) : (1 / 2 : ℝ) • (2 : ℝ) • x = x := by
  rw [smul_smul]
  norm_num

/-- Doubling and halving cancel. -/
theorem two_smul_half_smul (x : E4) : (2 : ℝ) • (1 / 2 : ℝ) • x = x := by
  rw [smul_smul]
  norm_num

/-- The norm of half a vector. -/
theorem norm_half_smul (x : E4) : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The norm of twice a vector. -/
theorem norm_two_smul (x : E4) : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]

/-- An isotopy near the unit sphere, halved, is one near the sphere of half the radius. -/
theorem isSupportedFamily_halved {Θ : ℝ → E4 → E4}
    (h : IsSupportedFamily {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2} Θ) :
    IsSupportedFamily {x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1}
      fun t x => (1 / 2 : ℝ) • Θ t ((2 : ℝ) • x) := by
  have hs : ∀ {F : ℝ → E4 → E4}, ContDiff ℝ ∞ (uncurry F) →
      ContDiff ℝ ∞ (uncurry fun t x => (1 / 2 : ℝ) • F t ((2 : ℝ) • x)) := fun hF =>
    (hF.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (2 : ℝ)))).const_smul (1 / 2 : ℝ)
  obtain ⟨h1, h0, ⟨Θ', h1', hinv⟩, C, hC, hCO, hid⟩ := h
  refine ⟨hs h1, fun x => ?_, ⟨fun t x => (1 / 2 : ℝ) • Θ' t ((2 : ℝ) • x), hs h1',
    fun t x => ?_⟩, (fun x => (1 / 2 : ℝ) • x) '' C,
    hC.image (continuous_const_smul _), ?_, fun t x hx => ?_⟩
  · simp only [h0, half_smul_two_smul]
  · simp only [two_smul_half_smul, (hinv t _).1, (hinv t _).2, half_smul_two_smul, and_self]
  · rintro _ ⟨y, hy, rfl⟩
    have := hCO hy
    show 1 / 4 < ‖(1 / 2 : ℝ) • y‖ ∧ ‖(1 / 2 : ℝ) • y‖ < 1
    rw [norm_half_smul]
    constructor <;> linarith [this.1, this.2]
  · simp only [hid t _ fun h => hx ⟨_, h, half_smul_two_smul x⟩, half_smul_two_smul]

/-- A diffeomorphism of the shell that fixes the inner sphere pointwise extends across it, in
doubled coordinates, to a local diffeomorphism that keeps the two sides. -/
theorem exists_inner_extension (hD : ContDiffOn ℝ ∞ D shell) (hmaps : MapsTo D shell shell)
    (hd : ∀ x ∈ shell, Bijective (fderivWithin ℝ D shell x))
    (h2 : ∀ x, ‖x‖ = 1 / 2 → D x = x) :
    ∃ g : E4 → E4, ContDiffOn ℝ ∞ g {0}ᶜ ∧ (∀ x ∈ sphere (0 : E4) 1, g x = x) ∧
      (∀ x ∈ sphere (0 : E4) 1, 0 < ⟪x, fderiv ℝ g x x⟫) ∧
      ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), 1 ≤ ‖y‖ → g y = (2 : ℝ) • D ((1 / 2 : ℝ) • y) := by
  have hshell : ∀ x : E4, 1 ≤ ‖x‖ → ‖x‖ ≤ 2 → (1 / 2 : ℝ) • x ∈ shell := fun x h1 h2 => by
    constructor <;> rw [norm_half_smul] <;> linarith
  obtain ⟨g, hg, hgD⟩ := exists_contDiff_eventually_eq_outer (b := 2)
    (f := fun x => (2 : ℝ) • D ((1 / 2 : ℝ) • x)) (by norm_num)
    ((hD.comp (contDiff_id.const_smul (1 / 2 : ℝ)).contDiffOn
      fun x hx => hshell x hx.1 (le_of_lt hx.2)).const_smul (2 : ℝ))
  have hgx : ∀ x ∈ sphere (0 : E4) 1, g x = x := fun x hx => by
    have hx1 := mem_sphere_zero_iff_norm.1 hx
    rw [(hgD.self_of_nhdsSet x hx) hx1.ge, h2 _ (by rw [norm_half_smul, hx1]), two_smul_half_smul]
  refine ⟨g, hg, hgx, fun x hx => ?_, hgD⟩
  have hx1 := mem_sphere_zero_iff_norm.1 hx
  have hs := hshell x hx1.ge (hx1.le.trans one_le_two)
  have hloc := eventually_nhdsSet_iff_forall.1 hgD x hx
  have hgc : DifferentiableAt ℝ g x := (hg.contDiffAt (isOpen_compl_singleton.mem_nhds
    (ne_zero_of_norm_ne_zero (by rw [hx1]; exact one_ne_zero)))).differentiableAt (by simp)
  have hG : HasFDerivAt (fun z => (1 / 2 : ℝ) • g ((2 : ℝ) • z)) (fderiv ℝ g x)
      ((1 / 2 : ℝ) • x) := by
    have h := ((two_smul_half_smul x).symm ▸ hgc.hasFDerivAt :
      HasFDerivAt g (fderiv ℝ g x) ((2 : ℝ) • (1 / 2 : ℝ) • x)).comp ((1 / 2 : ℝ) • x)
      ((hasFDerivAt_id ((1 / 2 : ℝ) • x)).const_smul (2 : ℝ))
    refine (h.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v : 1
    simp [smul_smul]
  have hgb : Bijective (fderiv ℝ g x) := by
    rw [← hG.fderiv]
    refine bijective_fderiv_of_eq hs (hd _ hs) hG.differentiableAt ?_ ?_
    · have hc : Tendsto (fun z : E4 => (2 : ℝ) • z) (𝓝 ((1 / 2 : ℝ) • x)) (𝓝 x) := by
        have h := (continuous_const_smul (2 : ℝ)).tendsto ((1 / 2 : ℝ) • x)
        rwa [two_smul_half_smul] at h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually hloc), self_mem_nhdsWithin]
        with y hy hy'
      rw [hy (by rw [norm_two_smul]; linarith [hy'.1]), half_smul_two_smul, half_smul_two_smul]
    · rw [two_smul_half_smul, hgx x hx, h2 _ (by rw [norm_half_smul, hx1])]
  have hp := inner_fderiv_self_pos_of_outer hx1 hgc hgb
    (fun y hy => by rw [hgx y hy, mem_sphere_zero_iff_norm.1 hy]) (by
      filter_upwards [hloc, (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖x‖ < 2 by rw [hx1]; norm_num)] with y hy hy' hy1
      rw [hy hy1, norm_two_smul]
      linarith [(hmaps (hshell y hy1 (le_of_lt hy'))).1])
  rwa [hgx x hx] at hp

/-- **The germ at the inner sphere.**  Near the inner sphere a diffeomorphism of the shell that
fixes that sphere pointwise is the last stage of an isotopy supported near it. -/
theorem exists_inner_family (hD : ContDiffOn ℝ ∞ D shell) (hmaps : MapsTo D shell shell)
    (hd : ∀ x ∈ shell, Bijective (fderivWithin ℝ D shell x))
    (h2 : ∀ x, ‖x‖ = 1 / 2 → D x = x) :
    ∃ θ : ℝ → E4 → E4, IsSupportedFamily {x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1} θ ∧
      (∀ t x, ‖x‖ = 1 / 2 → θ t x = x) ∧ (∀ t x, ‖θ t x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 / 2) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) (1 / 2)), 1 / 2 ≤ ‖x‖ → θ 1 x = D x := by
  obtain ⟨g, hg, hgx, hgp, hgD⟩ := exists_inner_extension hD hmaps hd h2
  obtain ⟨Θ, h, hfix, hball, hag⟩ := exists_supportedFamily_sphereGerm isOpen_compl_singleton
    (fun x hx => ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩) hg hgx hgp (r := 1 / 2) (by norm_num)
  refine ⟨_, isSupportedFamily_halved h, fun t x hx => ?_, fun t x => ?_, ?_⟩
  · rw [hfix t _ (mem_sphere_zero_iff_norm.2 (by rw [norm_two_smul, hx]; norm_num)),
      half_smul_two_smul]
  · have h1 := hball t ((2 : ℝ) • x)
    rw [norm_two_smul] at h1
    rw [norm_half_smul]
    constructor <;> intro h
    · linarith [h1.1 (by linarith)]
    · linarith [h1.2 (by linarith)]
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have h2x : (2 : ℝ) • x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 (by
      rw [norm_two_smul, mem_sphere_zero_iff_norm.1 hx]; norm_num)
    have hc : Tendsto (fun z : E4 => (2 : ℝ) • z) (𝓝 x) (𝓝 ((2 : ℝ) • x)) :=
      (continuous_const_smul (2 : ℝ)).tendsto x
    filter_upwards [hc.eventually (eventually_nhdsSet_iff_forall.1 hag _ h2x),
      hc.eventually (eventually_nhdsSet_iff_forall.1 hgD _ h2x)] with y hy hy' hy1
    rw [hy, hy' (by rw [norm_two_smul]; linarith), half_smul_two_smul, half_smul_two_smul]

/-- An isotopy near the outer sphere that keeps the ball keeps the shell. -/
theorem mem_shell_iff_outer {Θ : ℝ → E4 → E4}
    (h : IsSupportedFamily {x | 3 / 4 < ‖x‖ ∧ ‖x‖ < 2} Θ)
    (hball : ∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) (t : ℝ) (x : E4) : Θ t x ∈ shell ↔ x ∈ shell := by
  refine and_congr ?_ (hball t x)
  by_cases hx : x ∈ {x : E4 | 3 / 4 < ‖x‖ ∧ ‖x‖ < 2}
  · have h' := h.mapsTo t hx
    exact ⟨fun _ => by linarith [hx.1], fun _ => by linarith [h'.1]⟩
  · rw [h.eq_of_notMem t hx]

/-- An isotopy near the inner sphere that fixes that sphere and keeps its inside keeps the shell,
and its open inside. -/
theorem mem_shell_iff_inner {θ : ℝ → E4 → E4}
    (h : IsSupportedFamily {x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1} θ) (hfix : ∀ t x, ‖x‖ = 1 / 2 → θ t x = x)
    (hball : ∀ t x, ‖θ t x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 / 2) (t : ℝ) (x : E4) :
    (θ t x ∈ shell ↔ x ∈ shell) ∧ (1 / 2 < ‖θ t x‖ ↔ 1 / 2 < ‖x‖) ∧ (‖θ t x‖ < 1 ↔ ‖x‖ < 1) := by
  have h1 : ‖θ t x‖ = 1 / 2 ↔ ‖x‖ = 1 / 2 := by
    refine ⟨fun hx => ?_, fun hx => by rw [hfix t x hx, hx]⟩
    rwa [(h.bijective t).1 (hfix t _ hx)] at hx
  have h2 : 1 / 2 < ‖θ t x‖ ↔ 1 / 2 < ‖x‖ := by
    rw [← not_le, ← not_le, hball]
  by_cases hx : x ∈ {x : E4 | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1}
  · have h' := h.mapsTo t hx
    refine ⟨and_congr ?_ ⟨fun _ => hx.2.le, fun _ => h'.2.le⟩, h2,
      fun _ => hx.2, fun _ => h'.2⟩
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h2, eq_comm, h1, eq_comm]
  · rw [h.eq_of_notMem t hx]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **The three factors.**  A diffeomorphism of the shell that fixes both spheres pointwise is the
last stage of an isotopy near the inner sphere, then a diffeomorphism of the space with compact
support between the spheres, then the last stage of an isotopy near the outer sphere; the two
isotopies fix their spheres pointwise and keep the balls bounded by them. -/
theorem exists_shell_factors (hD : ContDiffOn ℝ ∞ D shell) (hinj : InjOn D shell)
    (hmaps : MapsTo D shell shell) (hd : ∀ x ∈ shell, Bijective (fderivWithin ℝ D shell x))
    (h1 : ∀ x, ‖x‖ = 1 → D x = x) (h2 : ∀ x, ‖x‖ = 1 / 2 → D x = x) :
    ∃ (θ Θ : ℝ → E4 → E4) (F : E4 → E4),
      (IsSupportedFamily {x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 1} θ ∧ (∀ t x, ‖x‖ = 1 / 2 → θ t x = x) ∧
        ∀ t x, ‖θ t x‖ ≤ 1 / 2 ↔ ‖x‖ ≤ 1 / 2) ∧
      (IsSupportedFamily {x | 3 / 4 < ‖x‖ ∧ ‖x‖ < 2} Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
        ∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      (ContDiff ℝ ∞ F ∧ Injective F ∧ (∀ x, Bijective (fderiv ℝ F x)) ∧
        ∃ C, IsCompact C ∧ C ⊆ {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ∧ ∀ x ∉ C, F x = x) ∧
      ∀ x ∈ shell, D x = Θ 1 (F (θ 1 x)) := by
  classical
  obtain ⟨Θ, hΘ, hΘf, hΘb, hΘD⟩ := exists_outer_family hD hmaps hd h1
  obtain ⟨θ, hθ, hθf, hθb, hθD⟩ := exists_inner_family hD hmaps hd h2
  obtain ⟨Θ', hΘ', hΘi⟩ := hΘ.exists_inverse
  obtain ⟨θ', hθ', hθi⟩ := hθ.exists_inverse
  have hθ's : ∀ x, (θ' 1 x ∈ shell ↔ x ∈ shell) ∧ (1 / 2 < ‖θ' 1 x‖ ↔ 1 / 2 < ‖x‖) ∧
      (‖θ' 1 x‖ < 1 ↔ ‖x‖ < 1) := fun x => by
    have h := mem_shell_iff_inner hθ hθf hθb 1 (θ' 1 x)
    rw [(hθi 1 x).2] at h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  have hΘ's : ∀ x, Θ' 1 x ∈ shell ↔ x ∈ shell := fun x => by
    have h := mem_shell_iff_outer hΘ hΘb 1 (Θ' 1 x)
    rw [(hΘi 1 x).2] at h
    exact h.symm
  let F : E4 → E4 := fun x => if x ∈ shell then Θ' 1 (D (θ' 1 x)) else x
  have hFs : ∀ x ∈ shell, F x = Θ' 1 (D (θ' 1 x)) := fun x hx => if_pos hx
  have hFm : ∀ x ∈ shell, F x ∈ shell := fun x hx => by
    rw [hFs x hx, hΘ's]
    exact hmaps ((hθ's x).1.2 hx)
  -- near both spheres the middle factor is the identity
  obtain ⟨N₁, hN₁, hS₁, hND₁⟩ := mem_nhdsSet_iff_exists.1 hΘD
  obtain ⟨N₂, hN₂, hS₂, hND₂⟩ := mem_nhdsSet_iff_exists.1 hθD
  obtain ⟨-, -, -, K, hK, hKO, hKid⟩ := id hθ'
  set M₁ : Set E4 := N₁ ∩ Kᶜ with hM₁
  set M₂ : Set E4 := θ' 1 ⁻¹' N₂ ∩ {x | ‖x‖ < 3 / 4} with hM₂
  have hM₁o : IsOpen M₁ := hN₁.inter hK.isClosed.isOpen_compl
  have hM₂o : IsOpen M₂ := (hN₂.preimage (hθ'.contDiff 1).continuous).inter
    (isOpen_lt continuous_norm continuous_const)
  have hF₁ : ∀ x ∈ shell, x ∈ M₁ → F x = x := fun x hx hxM => by
    rw [hFs x hx, hKid 1 x hxM.2, ← hND₁ hxM.1 hx.2, (hΘi 1 x).1]
  have hF₂ : ∀ x ∈ shell, x ∈ M₂ → F x = x := fun x hx hxM => by
    rw [hFs x hx, ← hND₂ hxM.1 ((hθ's x).1.2 hx).1, (hθi 1 x).2]
    exact hΘ'.eq_of_notMem 1 fun h => absurd h.1 (not_lt.2 (le_of_lt hxM.2))
  have hclosed : IsClosed shell :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  set C : Set E4 := shell \ (M₁ ∪ M₂) with hC
  have hCc : IsCompact C := (isCompact_closedBall (0 : E4) 1).of_isClosed_subset
    (hclosed.sdiff (hM₁o.union hM₂o)) fun x hx => mem_closedBall_zero_iff.2 hx.1.2
  have hCO : C ⊆ {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} := fun x hx => by
    refine ⟨lt_of_le_of_ne hx.1.1 fun h => hx.2 (Or.inr ⟨?_, ?_⟩),
      lt_of_le_of_ne hx.1.2 fun h => hx.2 (Or.inl ⟨hS₁ (mem_sphere_zero_iff_norm.2 h),
        fun hk => absurd (hKO hk).2 (not_lt.2 h.ge)⟩)⟩
    · have e : θ' 1 x = x := by
        conv_lhs => rw [← hθf 1 x h.symm]
        exact (hθi 1 x).1
      show θ' 1 x ∈ N₂
      rw [e]
      exact hS₂ (mem_sphere_zero_iff_norm.2 h.symm)
    · show ‖x‖ < 3 / 4
      rw [← h]
      norm_num
  have hFid : ∀ x ∉ C, F x = x := fun x hx => by
    by_cases hxs : x ∈ shell
    · by_cases h : x ∈ M₁
      · exact hF₁ x hxs h
      · exact hF₂ x hxs (by_contra fun h' => hx ⟨hxs, fun hu => hu.elim h h'⟩)
    · exact if_neg hxs
  -- between the spheres it is a composite of local diffeomorphisms
  have hmid : ∀ x ∈ C, F =ᶠ[𝓝 x] (Θ' 1 ∘ D ∘ θ' 1) ∧ shell ∈ 𝓝 (θ' 1 x) := fun x hx => by
    have hG : IsOpen {x : E4 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hGs : {x : E4 | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1} ⊆ shell := fun y hy => ⟨hy.1.le, hy.2.le⟩
    refine ⟨?_, mem_of_superset (hG.mem_nhds ?_) hGs⟩
    · filter_upwards [hG.mem_nhds (hCO hx)] with y hy using hFs y (hGs hy)
    · exact ⟨(hθ's x).2.1.2 (hCO hx).1, (hθ's x).2.2.2 (hCO hx).2⟩
  have hout : ∀ x ∉ C, F =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hx] with y hy using hFid y hy
  refine ⟨θ, Θ, F, ⟨hθ, hθf, hθb⟩, ⟨hΘ, hΘf, hΘb⟩, ⟨contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x y e => ?_, fun x => ?_, C, hCc, hCO, hFid⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · obtain ⟨h, hs⟩ := hmid x hx
      exact ((hΘ'.contDiff 1).contDiffAt.comp x ((hD.contDiffAt hs).comp x
        (hθ'.contDiff 1).contDiffAt)).congr_of_eventuallyEq h
    · exact contDiffAt_id.congr_of_eventuallyEq (hout x hx)
  · by_cases hx : x ∈ shell <;> by_cases hy : y ∈ shell
    · rw [hFs x hx, hFs y hy] at e
      exact (hθ'.bijective 1).1 (hinj ((hθ's x).1.2 hx) ((hθ's y).1.2 hy)
        ((hΘ'.bijective 1).1 e))
    · exact absurd (by rw [← show F y = y from if_neg hy, ← e]; exact hFm x hx) hy
    · exact absurd (by rw [← show F x = x from if_neg hx, e]; exact hFm y hy) hx
    · rwa [show F x = x from if_neg hx, show F y = y from if_neg hy] at e
  · by_cases hx : x ∈ C
    · obtain ⟨h, hs⟩ := hmid x hx
      have hd1 := (hθ'.contDiff 1).differentiable (by simp) x
      have hd2 := (hD.contDiffAt hs).differentiableAt (by simp)
      rw [h.fderiv_eq, fderiv_comp x ((hΘ'.contDiff 1).differentiable (by simp) _)
        (hd2.comp x hd1), fderiv_comp x hd2 hd1, ← fderivWithin_of_mem_nhds hs]
      exact (hΘ'.bijective_fderiv 1 _).comp ((hd _ (mem_of_mem_nhds hs)).comp
        (hθ'.bijective_fderiv 1 x))
    · rw [(hout x hx).fderiv_eq, fderiv_id]
      exact bijective_id
  · rw [hFs _ ((mem_shell_iff_inner hθ hθf hθb 1 x).1.2 hx), (hθi 1 x).1, (hΘi 1 _).2]

end FurtherNotions.LinkedBalls

end

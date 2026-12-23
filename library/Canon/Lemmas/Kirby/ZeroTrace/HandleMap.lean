/-
A map of the open handle into the outside of the ball that agrees with a given one at the seam.
-/
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Knot.SphereGerm
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The handle outside the ball

Let `Φ` be a thickened disc outside the unit ball of `ℝ⁴` and `Λ` a germ along the seam, both equal
to the tube on the seam and both transverse to the sphere.  A diffeomorphism keeping the ball makes
`Φ` agree with `Λ` near the circle; squeezing the disc coordinate away from the seam then gives an
injective local diffeomorphism of the whole open handle into the outside of the ball which is `Λ`
near the seam.

## Main results

* `Kirby.TraceGluing.exists_handleMap`: that map.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace Kirby.HandleMap

/-- Four-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- A map with bijective differential has near the point a local inverse. -/
theorem exists_localInverse {F : ℂ × ℂ → Space} (hF : ContDiff ℝ ∞ F) {q : ℂ × ℂ}
    (h : Bijective (fderiv ℝ F q)) {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hq : q ∈ O) :
    ∃ Γ : OpenPartialHomeomorph (ℂ × ℂ) Space, q ∈ Γ.source ∧ Γ.source ⊆ O ∧ (∀ x, Γ x = F x) ∧
      ContDiffOn ℝ ∞ Γ.symm Γ.target := by
  obtain ⟨Γ, h1, h2, h3, -, h4⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hO hq
    hF.contDiffOn (A := (LinearEquiv.ofBijective (fderiv ℝ F q).toLinearMap
      h).toContinuousLinearEquiv) (((hF.differentiable (by simp) q).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl))
  exact ⟨Γ, h1, h2, h3, h4⟩

/-- On an open set of injectivity the image is open and the inverse smooth. -/
theorem isOpen_image_and_contDiffOn_invFunOn {F : ℂ × ℂ → Space} (hF : ContDiff ℝ ∞ F)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hi : InjOn F O)
    (hb : ∀ q ∈ O, Bijective (fderiv ℝ F q)) :
    IsOpen (F '' O) ∧ ContDiffOn ℝ ∞ (invFunOn F O) (F '' O) := by
  have key : ∀ q ∈ O, F '' O ∈ 𝓝 (F q) ∧ ContDiffAt ℝ ∞ (invFunOn F O) (F q) := by
    intro q hq
    obtain ⟨Γ, hqΓ, hΓO, hΓF, hΓs⟩ := exists_localInverse hF (hb q hq) hO hq
    have hy : F q ∈ Γ.target := hΓF q ▸ Γ.map_source hqΓ
    have hev : ∀ᶠ y in 𝓝 (F q), y ∈ F '' O ∧ invFunOn F O y = Γ.symm y := by
      filter_upwards [Γ.open_target.mem_nhds hy] with y hy
      have h1 : F (Γ.symm y) = y := (hΓF _).symm.trans (Γ.right_inv hy)
      have h2 : y ∈ F '' O := ⟨_, hΓO (Γ.map_target hy), h1⟩
      exact ⟨h2, hi (invFunOn_mem h2) (hΓO (Γ.map_target hy))
        ((invFunOn_eq h2).trans h1.symm)⟩
    exact ⟨hev.mono fun _ h => h.1, (hΓs.contDiffAt
      (Γ.open_target.mem_nhds hy)).congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  exact ⟨isOpen_iff_mem_nhds.2 fun y ⟨q, hq, e⟩ => e ▸ (key q hq).1,
    fun y ⟨q, hq, e⟩ => e ▸ (key q hq).2.contDiffWithinAt⟩

/-- A bijective differential stays bijective nearby. -/
theorem eventually_bijective_fderiv {F : ℂ × ℂ → Space} (hF : ContDiff ℝ ∞ F) {q : ℂ × ℂ}
    (h : Bijective (fderiv ℝ F q)) : ∀ᶠ y in 𝓝 q, Bijective (fderiv ℝ F y) := by
  have hmem : fderiv ℝ F q ∈ range ((↑) : ((ℂ × ℂ) ≃L[ℝ] Space) → (ℂ × ℂ) →L[ℝ] Space) :=
    ⟨(LinearEquiv.ofBijective (fderiv ℝ F q).toLinearMap h).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  filter_upwards [(hF.continuous_fderiv (by simp)).continuousAt.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds hmem)] with y hy
  obtain ⟨A, hA⟩ := hy
  rw [← hA]
  exact A.bijective

/-- A nonzero complex number is its norm times a point of the circle, at distance `|‖a‖ - 1|`. -/
theorem exists_circle_eq_smul {a : ℂ} (ha : a ≠ 0) :
    ∃ x : Circle, a = ‖a‖ • (x : ℂ) ∧ ‖a - (x : ℂ)‖ = |‖a‖ - 1| := by
  refine ⟨⟨‖a‖⁻¹ • a, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)])⟩, ?_, ?_⟩
  · show a = ‖a‖ • (‖a‖⁻¹ • a)
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]
  · have h : a - ‖a‖⁻¹ • a = (‖a‖ - 1) • (‖a‖⁻¹ • a) := by
      rw [sub_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul, one_smul]
    show ‖a - ‖a‖⁻¹ • a‖ = _
    rw [h, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha),
      mul_one, Real.norm_eq_abs]

/-- Near the seam a map transverse to the sphere is outside before the seam and inside beyond. -/
theorem exists_radial {F : ℂ × ℂ → Space} (hF : ContDiff ℝ ∞ F) (ρ : ℝ)
    (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ → ‖F ((a : ℂ), b)‖ = 1)
    (hd : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ →
      ⟪F ((a : ℂ), b), fderiv ℝ F ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ q : ℂ × ℂ, ‖q.2‖ ≤ ρ → 1 - d < ‖q.1‖ → ‖q.1‖ < 1 + d →
      (‖q.1‖ < 1 → 1 < ‖F q‖) ∧ (1 < ‖q.1‖ → ‖F q‖ < 1) := by
  set P : Set (ℂ × ℂ) := {q | ⟪F q, fderiv ℝ F q (q.1, 0)⟫_ℝ < 0}
  have hP : IsOpen P := isOpen_lt (hF.continuous.inner ((hF.continuous_fderiv (by simp)).clm_apply
    (continuous_fst.prodMk continuous_const))) continuous_const
  have hC : IsCompact (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ρ) :=
    (isCompact_sphere 0 1).prod (isCompact_closedBall 0 ρ)
  obtain ⟨η, hη, hηP⟩ := hC.exists_thickening_subset_open hP (fun q hq => by
    exact hd ⟨q.1, hq.1⟩ q.2 (mem_closedBall_zero_iff.1 hq.2))
  refine ⟨min η (1 / 2), lt_min hη one_half_pos, (min_le_right _ _).trans_lt one_half_lt_one,
    fun q hb h1 h2 => ?_⟩
  have hη1 := min_le_left η (1 / 2 : ℝ)
  have hη2 := min_le_right η (1 / 2 : ℝ)
  set d := min η (1 / 2 : ℝ)
  obtain ⟨x, hx, -⟩ := exists_circle_eq_smul (a := q.1) (norm_pos_iff.1 (by linarith))
  set g : ℝ → ℝ := fun s => ‖F (s • (x : ℂ), q.2)‖ ^ 2
  have hg : ∀ s, HasDerivAt g
      (2 * ⟪F (s • (x : ℂ), q.2), fderiv ℝ F (s • (x : ℂ), q.2) ((x : ℂ), 0)⟫_ℝ) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => (s • (x : ℂ), q.2)) ((x : ℂ), (0 : ℂ)) s := by
      simpa using ((hasDerivAt_id s).smul_const (x : ℂ)).prodMk (hasDerivAt_const s q.2)
    exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl).norm_sq
  have hneg : ∀ s ∈ interior (Ioo (1 - d) (1 + d)), deriv g s < 0 := fun s hs => by
    rw [interior_Ioo] at hs
    rw [(hg s).deriv]
    have hs0 : 0 < s := by linarith [hs.1]
    have hmem : (s • (x : ℂ), q.2) ∈ P := hηP (mem_thickening_iff.2 ⟨((x : ℂ), q.2),
      ⟨x.2, mem_closedBall_zero_iff.2 hb⟩, by
      rw [dist_prod_same_right, dist_eq_norm,
        show s • (x : ℂ) - (x : ℂ) = (s - 1) • (x : ℂ) by rw [sub_smul, one_smul],
        norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
    change ⟪F _, fderiv ℝ F _ (s • (x : ℂ), 0)⟫_ℝ < 0 at hmem
    rw [show ((s • (x : ℂ)), (0 : ℂ)) = s • ((x : ℂ), (0 : ℂ)) by simp, map_smul,
      real_inner_smul_right] at hmem
    nlinarith
  have hanti : StrictAntiOn g (Ioo (1 - d) (1 + d)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      hneg
  have h1g : g 1 = 1 := by simp [g, hn x q.2 hb]
  have hqg : g ‖q.1‖ = ‖F q‖ ^ 2 := by simp only [g, ← hx]
  have hm1 : (1 : ℝ) ∈ Ioo (1 - d) (1 + d) := ⟨by linarith, by linarith⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hanti ⟨h1, h2⟩ hm1 h
    rw [h1g, hqg] at this
    nlinarith [norm_nonneg (F q)]
  · have := hanti hm1 ⟨h1, h2⟩ h
    rw [h1g, hqg] at this
    nlinarith [norm_nonneg (F q)]

/-- On the seam the normal part of the differential sees only the radial direction. -/
theorem inner_fderiv_eq {F : ℂ × ℂ → Space} (hF : ContDiff ℝ ∞ F) {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ρ → ‖F ((a : ℂ), b)‖ = 1) (a : Circle) (u : ℂ × ℂ) :
    ⟪F ((a : ℂ), 0), fderiv ℝ F ((a : ℂ), 0) u⟫_ℝ =
      ((starRingEnd ℂ) (a : ℂ) * u.1).re *
        ⟪F ((a : ℂ), 0), fderiv ℝ F ((a : ℂ), 0) ((a : ℂ), 0)⟫_ℝ := by
  set z := (starRingEnd ℂ) (a : ℂ) * u.1
  set w : ℂ × ℂ := ((a : ℂ) * (z.im * Complex.I), u.2)
  have hu : u = z.re • ((a : ℂ), (0 : ℂ)) + w := by
    refine Prod.ext ?_ (by simp [w])
    show u.1 = z.re • (a : ℂ) + (a : ℂ) * (z.im * Complex.I)
    have h1 : (a : ℂ) * (starRingEnd ℂ) (a : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; simp
    rw [Complex.real_smul, mul_comm (z.re : ℂ), ← mul_add, Complex.re_add_im]
    simp only [z, ← mul_assoc, h1, one_mul]
  have hl : HasDerivAt (fun t : ℝ => (((a * Circle.exp (z.im * t) : Circle) : ℂ), t • u.2)) w
      0 := by
    have hc : HasDerivAt (fun t : ℝ => (a : ℂ) * Complex.exp ((t : ℂ) * (z.im * Complex.I)))
        ((a : ℂ) * (z.im * Complex.I)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
        ((z.im : ℂ) * Complex.I)).cexp).const_mul (a : ℂ)
      simpa using h
    have hs : HasDerivAt (fun t : ℝ => t • u.2) u.2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u.2
    refine (hc.prodMk hs).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Circle.coe_mul, Circle.coe_exp]
    push_cast
    ring_nf
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖F (((a * Circle.exp (z.im * t) : Circle) : ℂ), t • u.2)‖ ^ 2 = (1 : ℝ) := by
    have hsm : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • u.2‖ < ρ :=
      ((continuous_id.smul continuous_const).norm).continuousAt.eventually_lt continuousAt_const
        (by simpa using hρ)
    filter_upwards [hsm] with t ht
    rw [hn _ _ ht.le, one_pow]
  have h0 := ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).norm_sq.unique
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
  simp only [comp_apply, mul_zero, Circle.exp_zero, mul_one, zero_smul] at h0
  conv_lhs => rw [hu]
  rw [map_add, map_smul, inner_add_right, real_inner_smul_right]
  linarith

/-- Two thickened circles that are equal on the seam and transverse to the sphere differ near the
circle by a diffeomorphism that keeps the ball. -/
theorem exists_diffeomorph_eq {Φ Λ : ℂ × ℂ → Space} {r : ℝ} (hr : 0 < r)
    (hΦ : ContDiff ℝ ∞ Φ) (hΛ : ContDiff ℝ ∞ Λ)
    (hΦΛ : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Φ ((a : ℂ), b) = Λ ((a : ℂ), b))
    (hn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ‖Λ ((a : ℂ), b)‖ = 1)
    (hi : InjOn Φ (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r))
    (hb : ∀ a : Circle, Bijective (fderiv ℝ Φ ((a : ℂ), 0)))
    (hΦin : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r →
      ⟪Φ ((a : ℂ), b), fderiv ℝ Φ ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0)
    (hΛin : ∀ a : Circle, ⟪Λ ((a : ℂ), 0), fderiv ℝ Λ ((a : ℂ), 0) ((a : ℂ), 0)⟫_ℝ < 0) :
    ∃ Θ : Space → Space, ContDiff ℝ ∞ Θ ∧ Injective Θ ∧ (∀ x, Bijective (fderiv ℝ Θ x)) ∧
      (∀ x, ‖Θ x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀ᶠ q in 𝓝ˢ (sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)}), Θ (Φ q) = Λ q := by
  set K₀ : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)}
  have hK₀ : IsCompact K₀ := (isCompact_sphere 0 1).prod isCompact_singleton
  have hK₀mem : ∀ q ∈ K₀, ∃ a : Circle, q = ((a : ℂ), (0 : ℂ)) :=
    fun q hq => ⟨⟨q.1, hq.1⟩, Prod.ext rfl hq.2⟩
  have hΦn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ‖Φ ((a : ℂ), b)‖ = 1 := fun a b h => by
    rw [hΦΛ a b h, hn a b h]
  obtain ⟨d, hd0, hd1, hd⟩ := exists_radial hΦ r hΦn hΦin
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ K₀, InjOn Φ t :=
    InjOn.exists_mem_nhdsSet (hi.mono (prod_mono subset_rfl (by
      simpa using hr.le))) hK₀ (fun q _ => hΦ.continuous.continuousAt) fun q hq => by
        obtain ⟨a, rfl⟩ := hK₀mem q hq
        obtain ⟨Γ, h1, -, h3, -⟩ := exists_localInverse hΦ (hb a) isOpen_univ (mem_univ _)
        exact ⟨Γ.source, Γ.open_source.mem_nhds h1,
          fun x hx y hy e => Γ.injOn hx hy (by rw [h3, h3, e])⟩
  have hbev : {q | Bijective (fderiv ℝ Φ q)} ∈ 𝓝ˢ K₀ := mem_nhdsSet_iff_forall.2 fun q hq => by
    obtain ⟨a, rfl⟩ := hK₀mem q hq
    exact eventually_bijective_fderiv hΦ (hb a)
  obtain ⟨O₁, hO₁, hK₀O₁, hO₁t⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht hbev)
  set O := O₁ ∩ {q : ℂ × ℂ | (1 - d < ‖q.1‖ ∧ ‖q.1‖ < 1 + d) ∧ ‖q.2‖ < r}
  have hO : IsOpen O := hO₁.inter (((isOpen_lt continuous_const continuous_fst.norm).inter
    (isOpen_lt continuous_fst.norm continuous_const)).inter
    (isOpen_lt continuous_snd.norm continuous_const))
  have hK₀O : K₀ ⊆ O := fun q hq => by
    obtain ⟨a, rfl⟩ := hK₀mem q hq
    refine ⟨hK₀O₁ hq, ⟨?_, ?_⟩, by simpa using hr⟩ <;>
      simp only [Circle.norm_coe] <;> linarith
  have hiO : InjOn Φ O := hti.mono fun q hq => (hO₁t hq.1).1
  obtain ⟨hUo, hinv⟩ := isOpen_image_and_contDiffOn_invFunOn hΦ hO hiO
    fun q hq => (hO₁t hq.1).2
  set f : Space → Space := Λ ∘ invFunOn Φ O
  have hf : ∀ q ∈ O, f (Φ q) = Λ q := fun q hq =>
    congrArg Λ (hiO.leftInvOn_invFunOn hq)
  have hv : Φ ((1 : ℂ), (r : ℂ)) ∉ Φ '' K₀ := by
    rintro ⟨q, ⟨hq1, hq2⟩, e⟩
    have h := (hi ⟨hq1, by rw [show q.2 = 0 from hq2]; simpa using hr.le⟩
      ⟨by simp, by simpa using (abs_of_pos hr).le⟩ e)
    rw [h] at hq2
    exact hr.ne' (Complex.ofReal_eq_zero.1 hq2)
  obtain ⟨Θ, hΘ, hΘb, hΘd, hΘle, -, hΘf⟩ := Knot.exists_diffeomorph_extending_sphereGerm
    (hK₀.image hΦ.continuous) hUo (image_mono hK₀O)
    (fun x ⟨q, hq, e⟩ => by
      obtain ⟨a, rfl⟩ := hK₀mem q hq
      exact mem_sphere_zero_iff_norm.2 (e ▸ hΦn a 0 (by simpa using hr.le)))
    (v := Φ ((1 : ℂ), (r : ℂ)))
    (hΦn 1 (r : ℂ) (by simpa using (abs_of_pos hr).le)) hv
    (f := f) (hΛ.comp_contDiffOn hinv) (fun x ⟨q, hq, e⟩ hx => by
      subst e
      rw [hf q hq]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq.2
      have h1a : ‖q.1‖ = 1 := by
        rcases lt_trichotomy ‖q.1‖ 1 with h | h | h
        · exact absurd hx ((hd q h3.le h1 h2).1 h).ne'
        · exact h
        · exact absurd hx ((hd q h3.le h1 h2).2 h).ne
      exact (hΦΛ ⟨q.1, mem_sphere_zero_iff_norm.2 h1a⟩ q.2 h3.le).symm)
    (fun x ⟨q, hq, e⟩ => by
      obtain ⟨a, rfl⟩ := hK₀mem q hq
      subst e
      have hfd : DifferentiableAt ℝ f (Φ ((a : ℂ), 0)) :=
        ((hΛ.comp_contDiffOn hinv).contDiffAt (hUo.mem_nhds ⟨_, hK₀O hq, rfl⟩)).differentiableAt
          (by simp)
      have heq : (fderiv ℝ f (Φ ((a : ℂ), 0))).comp (fderiv ℝ Φ ((a : ℂ), 0)) =
          fderiv ℝ Λ ((a : ℂ), 0) := by
        rw [← fderiv_comp _ hfd (hΦ.differentiable (by simp) _)]
        exact (Filter.eventuallyEq_of_mem (hO.mem_nhds (hK₀O hq)) fun y hy => hf y hy).fderiv_eq
      obtain ⟨u, hu⟩ := (hb a).2 (Φ ((a : ℂ), 0))
      have h1 : ⟪Φ ((a : ℂ), 0), fderiv ℝ Φ ((a : ℂ), 0) u⟫_ℝ = 1 := by
        rw [hu, real_inner_self_eq_norm_sq, hΦn a 0 (by simpa using hr.le), one_pow]
      have h2 : fderiv ℝ f (Φ ((a : ℂ), 0)) (Φ ((a : ℂ), 0)) = fderiv ℝ Λ ((a : ℂ), 0) u := by
        rw [← heq, ContinuousLinearMap.comp_apply, hu]
      rw [inner_fderiv_eq hΦ hr hΦn] at h1
      rw [h2, real_inner_comm, hΦΛ a 0 (by simpa using hr.le), inner_fderiv_eq hΛ hr hn]
      have h3 := hΦin a 0 (by simpa using hr.le)
      exact mul_pos_of_neg_of_neg (by nlinarith) (hΛin a))
  refine ⟨Θ, hΘ, hΘb.1, hΘd, hΘle, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro q hq
  filter_upwards [hΦ.continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.1 hΘf _ ⟨q, hq, rfl⟩), hO.mem_nhds (hK₀O hq)] with y hy hyO
  rw [hy, hf y hyO]

/-- The disc coordinate shrunk away from the seam. -/
theorem exists_squeeze {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ1 : κ ≤ 1) :
    ∃ k : ℂ → ℝ, ContDiff ℝ ∞ k ∧ (∀ a, κ ≤ k a ∧ k a ≤ 1) ∧
      (∀ a, ‖a‖ ≤ 1 - δ → k a = κ) ∧ ∀ a, 1 - δ / 2 ≤ ‖a‖ → k a = 1 := by
  set c := (1 - δ / 2) ^ 2 - (1 - δ) ^ 2
  have hc : 0 < c := by
    have : c = δ / 2 * (2 - 3 * δ / 2) := by ring
    rw [this]
    exact mul_pos (half_pos hδ) (by linarith)
  refine ⟨fun a => κ + (1 - κ) * Real.smoothTransition ((‖a‖ ^ 2 - (1 - δ) ^ 2) / c),
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const c))), fun a => ⟨?_, ?_⟩, fun a ha => ?_,
    fun a ha => ?_⟩
  · nlinarith [Real.smoothTransition.nonneg ((‖a‖ ^ 2 - (1 - δ) ^ 2) / c)]
  · nlinarith [Real.smoothTransition.le_one ((‖a‖ ^ 2 - (1 - δ) ^ 2) / c)]
  · have h : (‖a‖ ^ 2 - (1 - δ) ^ 2) / c ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg a]) hc.le
    simp only []
    rw [Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero]
  · have h : 1 ≤ (‖a‖ ^ 2 - (1 - δ) ^ 2) / c := (one_le_div hc).2 (by simp only [c]; nlinarith)
    simp only []
    rw [Real.smoothTransition.one_of_one_le h, mul_one, add_sub_cancel]

/-- Shrinking the disc coordinate by a positive function is a diffeomorphism. -/
theorem bijective_fderiv_squeeze {k : ℂ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ a, k a ≠ 0)
    (q : ℂ × ℂ) : Bijective (fderiv ℝ (fun p : ℂ × ℂ => (p.1, k p.1 • p.2)) q) := by
  set S : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, k p.1 • p.2)
  set R : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, (k p.1)⁻¹ • p.2)
  have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk ((hk.comp contDiff_fst).smul contDiff_snd)
  have hR : ContDiff ℝ ∞ R := contDiff_fst.prodMk
    (((hk.comp contDiff_fst).inv fun p => hk0 p.1).smul contDiff_snd)
  have hRS : R ∘ S = id := funext fun p => Prod.ext rfl (by
    show (k p.1)⁻¹ • (k p.1 • p.2) = p.2
    rw [smul_smul, inv_mul_cancel₀ (hk0 _), one_smul])
  have h := fderiv_comp q (hR.differentiable (by simp) _) (hS.differentiable (by simp) q)
  rw [hRS, fderiv_id] at h
  have hi : Injective (fderiv ℝ S q) := fun v w e =>
    (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) h).trans
      ((congrArg (fderiv ℝ R (S q)) e).trans
        (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L w) h).symm)
  exact ⟨hi, LinearMap.injective_iff_surjective.1
    (show Injective (fderiv ℝ S q).toLinearMap from hi)⟩

end Kirby.HandleMap

namespace Kirby.TraceGluing

open HandleMap

/-- **The open handle maps into the outside of the ball as a given germ at the seam.** -/
theorem exists_handleMap {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) {Φ Λ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦi : InjOn Φ (closedBall 0 1 ×ˢ closedBall 0 ε))
    (hΦd : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε, Bijective (fderiv ℝ Φ q))
    (hΦout : ∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → 1 < ‖Φ (z, w)‖)
    (hΦT : ∀ (a : Circle) (w : ℂ), ‖w‖ ≤ ε → Φ ((a : ℂ), w) = tubePoint T (a, w))
    (hΦin : ∀ (a : Circle) (w : ℂ), ‖w‖ ≤ ε →
      ⟪Φ ((a : ℂ), w), fderiv ℝ Φ ((a : ℂ), w) ((a : ℂ), 0)⟫_ℝ < 0)
    (hΛ : ContDiff ℝ ∞ Λ)
    (hΛT : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Λ ((a : ℂ), b) = tubePoint T (a, b))
    (hΛd : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Bijective (fderiv ℝ Λ ((a : ℂ), b)) ∧
      ⟪Λ ((a : ℂ), b), fderiv ℝ Λ ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0) :
    ∃ (H : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ), 0 < δ ∧
      (∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ r →
        ContDiffAt ℝ ∞ H q ∧ Bijective (fderiv ℝ H q) ∧ 1 < ‖H q‖) ∧
      InjOn H {q : ℂ × ℂ | ‖q.1‖ < 1 ∧ ‖q.2‖ ≤ r} ∧
      ∀ q : ℂ × ℂ, 1 - δ < ‖q.1‖ → ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ r → H q = Λ q := by
  have hm : ∀ {b : ℂ}, ‖b‖ ≤ min r ε → ‖b‖ ≤ r ∧ ‖b‖ ≤ ε := fun h =>
    ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hΛn : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → ‖Λ ((a : ℂ), b)‖ = 1 := fun a b h => by
    rw [hΛT a b h, norm_tubePoint]
  -- the thickened disc, moved to agree with the germ
  obtain ⟨Θ, hΘ, hΘi, hΘd, hΘle, hΘev⟩ := exists_diffeomorph_eq (lt_min hr hε) hΦ hΛ
    (fun a b h => by rw [hΦT a b (hm h).2, hΛT a b (hm h).1])
    (fun a b h => hΛn a b (hm h).1)
    (hΦi.mono (prod_mono sphere_subset_closedBall
      (closedBall_subset_closedBall (min_le_right _ _))))
    (fun a => hΦd _ ⟨mem_closedBall_zero_iff.2 (Circle.norm_coe a).le,
      by simpa using hε.le⟩) (fun a b h => hΦin a b (hm h).2)
    (fun a => (hΛd a 0 (by simpa using hr.le)).2)
  obtain ⟨Q, hQ, hK₀Q, hQeq⟩ := mem_nhdsSet_iff_exists.1 hΘev
  obtain ⟨ρ₀, hρ₀, hρQ⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open hQ hK₀Q
  set ρ := min ρ₀ (min ε (1 / 2))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hε one_half_pos)
  have hρ0 : ρ ≤ ρ₀ := min_le_left _ _
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hagree : ∀ q : ℂ × ℂ, 1 - ρ < ‖q.1‖ → ‖q.1‖ < 1 + ρ → ‖q.2‖ < ρ → Θ (Φ q) = Λ q := by
    intro q h1 h2 h3
    obtain ⟨x, -, hx⟩ := exists_circle_eq_smul (a := q.1) (norm_pos_iff.1 (by linarith))
    refine hQeq (hρQ (mem_thickening_iff.2 ⟨((x : ℂ), 0), ⟨x.2, rfl⟩, ?_⟩))
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, sub_zero, hx, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  set Ψ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := Θ ∘ Φ
  have hΨ : ContDiff ℝ ∞ Ψ := hΘ.comp hΦ
  set E : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q => if 1 - ρ / 2 < ‖q.1‖ then Λ q else Ψ q
  have hEΨ : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 + ρ → ‖q.2‖ < ρ → E q = Ψ q := fun q h1 h2 => by
    simp only [E]
    split_ifs with h
    · exact (hagree q (by linarith) h1 h2).symm
    · rfl
  have hΨout : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ < ρ → 1 < ‖Ψ q‖ := fun q h1 h2 =>
    not_le.1 fun h => (hΦout q.1 q.2 h1 (h2.le.trans hρε)).not_ge ((hΘle _).1 h)
  have hΨd : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε,
      Bijective (fderiv ℝ Ψ q) := fun q hq => by
    rw [fderiv_comp q (hΘ.differentiable (by simp) _) (hΦ.differentiable (by simp) q)]
    exact (hΘd _).comp (hΦd q hq)
  -- near the seam and near the core `E` is a local diffeomorphism, and injective
  set C₁ : Set (ℂ × ℂ) := sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r ∪
    closedBall (0 : ℂ) 1 ×ˢ {(0 : ℂ)}
  have hC₁ : IsCompact C₁ := ((isCompact_sphere 0 1).prod (isCompact_closedBall 0 r)).union
    ((isCompact_closedBall 0 1).prod isCompact_singleton)
  have hloc : ∀ q ∈ C₁, ∃ F : ℂ × ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ F ∧
      Bijective (fderiv ℝ F q) ∧ E =ᶠ[𝓝 q] F := by
    rintro q (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨Λ, hΛ, (hΛd ⟨q.1, h1⟩ q.2 (mem_closedBall_zero_iff.1 h2)).1,
        eventually_of_mem ((isOpen_lt continuous_const continuous_fst.norm).mem_nhds
          (show 1 - ρ / 2 < ‖q.1‖ by rw [mem_sphere_zero_iff_norm.1 h1]; linarith)) fun y hy => ?_⟩
      exact if_pos hy
    · have hq2 : q.2 = 0 := h2
      refine ⟨Ψ, hΨ, hΨd q ⟨h1, by rw [hq2]; simpa using hε.le⟩,
        eventually_of_mem (((isOpen_lt continuous_fst.norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
          (show ‖q.1‖ < 1 + ρ ∧ ‖q.2‖ < ρ from ⟨by
            linarith [mem_closedBall_zero_iff.1 h1], by rw [hq2, norm_zero]; exact hρ⟩))
        fun y hy => hEΨ y hy.1 hy.2⟩
  have hout : ∀ q ∈ C₁, ‖q.1‖ < 1 → q.2 = 0 := fun q hq h =>
    hq.elim (fun h' => absurd (mem_sphere_zero_iff_norm.1 h'.1) h.ne) fun h' => h'.2
  have hEn : ∀ q ∈ C₁, (‖q.1‖ < 1 → 1 < ‖E q‖) ∧ (‖q.1‖ = 1 → ‖E q‖ = 1) ∧ ‖q.1‖ ≤ 1 := by
    intro q hq
    have hle : ‖q.1‖ ≤ 1 := hq.elim (fun h => (mem_sphere_zero_iff_norm.1 h.1).le)
      fun h => mem_closedBall_zero_iff.1 h.1
    refine ⟨fun h => ?_, fun h => ?_, hle⟩
    · have h2 : ‖q.2‖ < ρ := by rw [hout q hq h, norm_zero]; exact hρ
      rw [hEΨ q (by linarith) h2]
      exact hΨout q h h2
    · have h2 : ‖q.2‖ ≤ r := hq.elim (fun h => mem_closedBall_zero_iff.1 h.2)
        fun h => by rw [show q.2 = 0 from h.2, norm_zero]; exact hr.le
      rw [show E q = Λ q from if_pos (by linarith)]
      exact hΛn ⟨q.1, mem_sphere_zero_iff_norm.2 h⟩ q.2 h2
  have hEi : InjOn E C₁ := by
    intro p hp q hq e
    obtain ⟨hp1, hp2, hp3⟩ := hEn p hp
    obtain ⟨hq1, hq2, hq3⟩ := hEn q hq
    rcases hp3.lt_or_eq with hp4 | hp4 <;> rcases hq3.lt_or_eq with hq4 | hq4
    · have hpρ : ‖p.2‖ < ρ := by rw [hout p hp hp4, norm_zero]; exact hρ
      have hqρ : ‖q.2‖ < ρ := by rw [hout q hq hq4, norm_zero]; exact hρ
      rw [hEΨ p (by linarith) hpρ, hEΨ q (by linarith) hqρ] at e
      exact hΦi ⟨mem_closedBall_zero_iff.2 hp3, mem_closedBall_zero_iff.2 (hpρ.le.trans hρε)⟩
        ⟨mem_closedBall_zero_iff.2 hq3, mem_closedBall_zero_iff.2 (hqρ.le.trans hρε)⟩ (hΘi e)
    · exact absurd (e ▸ hp1 hp4) (hq2 hq4).le.not_gt
    · exact absurd (e.symm ▸ hq1 hq4) (hp2 hp4).le.not_gt
    · have hb : ∀ q ∈ C₁, ‖q.1‖ = 1 → ‖q.2‖ ≤ r := fun q hq _ =>
        hq.elim (fun h => mem_closedBall_zero_iff.1 h.2)
          fun h => by rw [show q.2 = 0 from h.2, norm_zero]; exact hr.le
      rw [show E p = Λ p from if_pos (by linarith), show E q = Λ q from if_pos (by linarith),
        show Λ p = _ from hΛT ⟨p.1, mem_sphere_zero_iff_norm.2 hp4⟩ p.2 (hb p hp hp4),
        show Λ q = _ from hΛT ⟨q.1, mem_sphere_zero_iff_norm.2 hq4⟩ q.2 (hb q hq hq4)] at e
      have h := Prod.ext_iff.1 (injective_tubePoint T e)
      exact Prod.ext (congrArg Subtype.val h.1) h.2
  obtain ⟨t, ht, hti⟩ : ∃ t ∈ 𝓝ˢ C₁, InjOn E t :=
    hEi.exists_mem_nhdsSet hC₁ (fun q hq => by
      obtain ⟨F, hF, -, hFE⟩ := hloc q hq
      exact hF.continuous.continuousAt.congr hFE.symm) fun q hq => by
      obtain ⟨F, hF, hFb, hFE⟩ := hloc q hq
      obtain ⟨O, hOE, hO, hqO⟩ := _root_.eventually_nhds_iff.1 hFE
      obtain ⟨Γ, h1, h2, h3, -⟩ := exists_localInverse hF hFb hO hqO
      exact ⟨Γ.source, Γ.open_source.mem_nhds h1, fun x hx y hy e => Γ.injOn hx hy
        (by rw [h3, h3, ← hOE x (h2 hx), ← hOE y (h2 hy), e])⟩
  have hgood : {q | ContDiffAt ℝ ∞ E q ∧ Bijective (fderiv ℝ E q)} ∈ 𝓝ˢ C₁ :=
    mem_nhdsSet_iff_forall.2 fun q hq => by
      obtain ⟨F, hF, hFb, hFE⟩ := hloc q hq
      filter_upwards [hFE.eventuallyEq_nhds, eventually_bijective_fderiv hF hFb] with y hy hyb
      exact ⟨hF.contDiffAt.congr_of_eventuallyEq hy, by rwa [hy.fderiv_eq]⟩
  obtain ⟨N, hN, hC₁N, hNt⟩ := mem_nhdsSet_iff_exists.1 (inter_mem ht hgood)
  obtain ⟨η, hη, hηN⟩ := hC₁.exists_thickening_subset_open hN hC₁N
  -- squeeze the disc coordinate
  obtain ⟨d, hd0, hd1, hd⟩ := exists_radial hΛ r hΛn fun a b h => (hΛd a b h).2
  set δ := min (min η d) (ρ / 2)
  have hδ : 0 < δ := lt_min (lt_min hη hd0) (half_pos hρ)
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hδρ : δ ≤ ρ / 2 := min_le_right _ _
  set κ := min 1 (min η ρ / (2 * r))
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκr : ∀ {b : ℂ}, ‖b‖ ≤ r → ‖κ • b‖ < η ∧ ‖κ • b‖ < ρ := fun {b} hb => by
    have h0 : 0 < min η ρ := lt_min hη hρ
    have h : ‖κ • b‖ ≤ min η ρ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hκ.le]
      refine (mul_le_mul (min_le_right _ _) hb (norm_nonneg b) (by positivity)).trans_eq ?_
      field_simp
    constructor <;> linarith [min_le_left η ρ, min_le_right η ρ]
  obtain ⟨k, hk, hk01, hkκ, hk1⟩ := exists_squeeze hδ (by linarith)
    (show κ ≤ 1 from min_le_left _ _)
  have hk0 : ∀ a, k a ≠ 0 := fun a => (hκ.trans_le (hk01 a).1).ne'
  set S : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, k q.1 • q.2)
  have hS : ContDiff ℝ ∞ S := contDiff_fst.prodMk ((hk.comp contDiff_fst).smul contDiff_snd)
  have hS2 : ∀ q : ℂ × ℂ, ‖q.2‖ ≤ r → ‖(S q).2‖ ≤ r := fun q h => by
    show ‖k q.1 • q.2‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg (hκ.le.trans (hk01 _).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hk01 _).2).trans h
  have hSN : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → ‖q.2‖ ≤ r → S q ∈ N ∧ 1 < ‖E (S q)‖ := by
    intro q h1 h2
    by_cases h : 1 - δ < ‖q.1‖
    · constructor
      · obtain ⟨x, -, hx⟩ := exists_circle_eq_smul (a := q.1) (norm_pos_iff.1 (by linarith))
        refine hηN (mem_thickening_iff.2 ⟨((x : ℂ), (S q).2),
          Or.inl ⟨x.2, mem_closedBall_zero_iff.2 (hS2 q h2)⟩, ?_⟩)
        rw [Prod.dist_eq, max_lt_iff, dist_self, dist_eq_norm]
        exact ⟨by rw [show (S q).1 = q.1 from rfl, hx, abs_lt]; constructor <;> linarith, hη⟩
      · rw [show E (S q) = Λ (S q) from if_pos (by show 1 - ρ / 2 < ‖q.1‖; linarith)]
        exact (hd (S q) (hS2 q h2) (by show 1 - d < ‖q.1‖; linarith)
          (by show ‖q.1‖ < 1 + d; linarith)).1 h1
    · have hkq : S q = (q.1, κ • q.2) := by simp only [S, hkκ q.1 (not_lt.1 h)]
      rw [hkq]
      constructor
      · refine hηN (mem_thickening_iff.2 ⟨(q.1, 0),
          Or.inr ⟨mem_closedBall_zero_iff.2 h1.le, rfl⟩, ?_⟩)
        rw [Prod.dist_eq, max_lt_iff, dist_self, dist_eq_norm, sub_zero]
        exact ⟨hη, (hκr h2).1⟩
      · rw [hEΨ _ (by linarith) (hκr h2).2]
        exact hΨout _ h1 (hκr h2).2
  refine ⟨E ∘ S, δ / 2, half_pos hδ, fun q h1 h2 => ?_, ?_, fun q h1 h2 h3 => ?_⟩
  · obtain ⟨hmem, hout⟩ := hSN q h1 h2
    obtain ⟨hc, hb⟩ := (hNt hmem).2
    refine ⟨hc.comp q hS.contDiffAt, ?_, hout⟩
    rw [fderiv_comp q (hc.differentiableAt (by simp)) (hS.differentiable (by simp) q)]
    exact hb.comp (bijective_fderiv_squeeze hk hk0 q)
  · intro p hp q hq e
    have h := Prod.ext_iff.1 (hti (hNt (hSN p hp.1 hp.2).1).1 (hNt (hSN q hq.1 hq.2).1).1 e)
    have h1 : p.1 = q.1 := h.1
    have h2 : k p.1 • p.2 = k q.1 • q.2 := h.2
    rw [h1] at h2
    exact Prod.ext h1 (smul_right_injective ℂ (hk0 q.1) h2)
  · have hS1 : S q = q := by simp only [S, hk1 q.1 h1.le, one_smul]
    show E (S q) = Λ q
    rw [hS1]
    exact if_pos (by linarith)

end Kirby.TraceGluing

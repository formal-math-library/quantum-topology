/-
Connections on a square whose curvature is a multiple of a holonomy.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Discs
import Canon.Lemmas.FurtherProofs.SplitCircles.Radial
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# One disc

A connection on a square has a holonomy `h` in a disc and a holonomy `b` outside it.  Its curvature
is a function times the imaginary part of `h` in the disc, and zero outside.  If `h` and `b` are
orthogonal at a point of the boundary, and the integral of the function is small but not zero, then
`h` is real.

## Main results

* `FurtherProofs.SplitCircles.im_eq_zero_of_square`: the holonomy is real.
-/

open scoped ContDiff Quaternion Topology
open Set Filter MeasureTheory Gauge.RadialGauge Real

namespace FurtherProofs.SplitCircles

section Disc

variable {c r R ρ : ℝ} {x : ℝ × ℝ} {ψ : ℝ × ℝ → ℝ}

theorem add_mem_disc : (c, 0) + x ∈ disc c r ↔ x.1 ^ 2 + x.2 ^ 2 < r ^ 2 := by simp [disc]

theorem le_of_add_mem_closure (hx : (c, 0) + x ∈ closure (disc c r)) :
    x.1 ^ 2 + x.2 ^ 2 ≤ r ^ 2 := by
  have h : closure (disc c r) ⊆ {x | (x.1 - c) ^ 2 + x.2 ^ 2 ≤ r ^ 2} :=
    closure_minimal (fun x hx => le_of_lt (α := ℝ) hx) (isClosed_le (by fun_prop) continuous_const)
  simpa using h hx

theorem add_mem_square (hρ0 : 0 ≤ ρ) (hρ : ρ < R) (hx : x.1 ^ 2 + x.2 ^ 2 ≤ ρ ^ 2) :
    (c, 0) + x ∈ square c R := by
  have h1 := abs_lt.1 ((abs_le_of_sq_le_sq (by nlinarith : x.1 ^ 2 ≤ ρ ^ 2) hρ0).trans_lt hρ)
  have h2 := abs_lt.1 ((abs_le_of_sq_le_sq (by nlinarith : x.2 ^ 2 ≤ ρ ^ 2) hρ0).trans_lt hρ)
  simpa [square, sub_eq_add_neg] using And.intro h1 h2

theorem disc_subset_square (hr : 0 ≤ r) (hR : r < R) : disc c r ⊆ square c R := fun x hx => by
  rw [← add_sub_cancel (c, 0) x] at hx ⊢
  exact add_mem_square hr hR (add_mem_disc.1 hx).le

/-- The integral over a disc in polar coordinates. -/
theorem integral_disc (hρ : 0 ≤ ρ) (c : ℝ) (hψ : Continuous ψ) :
    ∫ x in disc c ρ, ψ x = ∫ φ in -π..π, ρ ^ 2 * ∫ t in (0 : ℝ)..1,
      t * ψ (c + t * (ρ * cos φ), t * (ρ * sin φ)) := by
  have hF : Continuous fun p : ℝ × ℝ => p.1 * ψ (c + p.1 * cos p.2, p.1 * sin p.2) := by fun_prop
  have hs : Ioo 0 ρ ×ˢ Ioo (-π) π ⊆ polarCoord.target := prod_mono Ioo_subset_Ioi_self subset_rfl
  have hd {s : ℝ} (hs : 0 < s) (φ : ℝ) : (c, 0) + (s * cos φ, s * sin φ) ∈ disc c ρ ↔ s < ρ := by
    rw [← sq_lt_sq₀ hs.le hρ, add_mem_disc]
    simp [mul_pow, ← mul_add]
  have hi {a b a' b' : ℝ} : IntegrableOn
      (fun p : ℝ × ℝ => p.1 * ψ (c + p.1 * cos p.2, p.1 * sin p.2)) (Icc a b ×ˢ Icc a' b') :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc ∫ x in disc c ρ, ψ x
      = ∫ p in polarCoord.target, p.1 * (disc c ρ).indicator ψ ((c, 0) + polarCoord.symm p) := by
        rw [← integral_indicator (isOpen_disc c ρ).measurableSet,
          ← integral_add_left_eq_self _ ((c, 0) : ℝ × ℝ), ← integral_comp_polarCoord_symm]
        rfl
    _ = ∫ p in Ioo 0 ρ ×ˢ Ioo (-π) π, p.1 * ψ (c + p.1 * cos p.2, p.1 * sin p.2) := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          polarCoord.open_target.measurableSet hs fun p hp => ?_]
        · refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
          simp only [polarCoord_symm_apply]
          rw [indicator_of_mem ((hd hp.1.1 p.2).2 hp.1.2)]
          simp
        · rw [polarCoord_symm_apply, indicator_of_notMem, mul_zero]
          exact fun h => hp.2 ⟨⟨hp.1.1, (hd hp.1.1 p.2).1 h⟩, hp.1.2⟩
    _ = ∫ s in (0 : ℝ)..ρ, ∫ φ in -π..π, s * ψ (c + s * cos φ, s * sin φ) := by
        rw [Measure.volume_eq_prod, setIntegral_prod _ (hi.mono_set
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))]
        simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ,
          ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
    _ = ∫ φ in -π..π, ∫ s in (0 : ℝ)..ρ, s * ψ (c + s * cos φ, s * sin φ) :=
        intervalIntegral_intervalIntegral_swap
          (hi.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    _ = _ := intervalIntegral.integral_congr fun φ _ => by
        have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun s => s * ψ (c + s * cos φ, s * sin φ)) ρ
        rw [mul_zero, mul_one] at this
        simp only [← this, smul_eq_mul, sq, mul_assoc, ← intervalIntegral.integral_const_mul,
          mul_left_comm ρ]

end Disc

/-- **One disc.**  A connection in a square whose curvature is a multiple of the holonomy `h` in a
disc is flat. -/
theorem im_eq_zero_of_square {c r R : ℝ} (hr : 0 < r) (hR : r < R)
    {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hα : ContDiffOn ℝ ∞ α (square c R))
    (hre : ∀ x ∈ square c R, ∀ v, (α x v).re = 0) {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ)
    (hψD : tsupport ψ ∩ square c R ⊆ disc c r) (hψ0 : ∫ x in disc c r, ψ x ≠ 0)
    (hψπ : |∫ x in disc c r, ψ x| < π) {h b : ℝ × ℝ → ℍ[ℝ]}
    (hh : Intertwines (disc c r) α α h) (hh1 : ∀ x ∈ disc c r, ‖h x‖ = 1)
    (hb : Intertwines (square c R \ closure (disc c r)) α α b)
    (hb1 : ∀ x ∈ square c R \ closure (disc c r), ‖b x‖ = 1 ∧ (b x).re = 0)
    (hbh : Tendsto (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (b p.1 * star (h p.2)).re)
      (𝓝[(closure (disc c r))ᶜ] (c - r, 0) ×ˢ 𝓝[disc c r] (c - r, 0)) (𝓝 0))
    (hF : ∀ x ∈ square c R, curvature α x (1, 0) (0, 1) = ψ x • (h x).im) :
    ∀ x ∈ disc c r, (h x).im = 0 := by
  obtain ⟨u, hu, hu1, hβ⟩ := exists_radial hα hre
  have hu' := hu.differentiableOn (by simp)
  have hSo : IsOpen (square c R) := isOpen_Ioo.prod isOpen_Ioo
  have hDS := disc_subset_square (c := c) hr.le hR
  have hc : (c, 0) ∈ disc c r := by simpa [disc] using pow_pos hr 2
  have hSt {x : ℝ × ℝ} (hx : (c, 0) + x ∈ square c R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (c, 0) + t • x ∈ square c R :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).add_smul_mem (hDS hc) hx ht
  -- The holonomy is constant in the disc.
  have hH {x : ℝ × ℝ} (hx : (c, 0) + x ∈ disc c r) : conj u h ((c, 0) + x) = conj u h (c, 0) := by
    have h0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => conj u h ((c, 0) + t • x)) 0 t := by
      intro t ht
      have h1 : (c, 0) + t • x ∈ disc c r := by
        refine add_mem_disc.2 (lt_of_le_of_lt ?_ (add_mem_disc.1 hx))
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2)
      refine (hasDerivAt_conj (isOpen_disc c r) (hu'.mono hDS) (fun x hx => hu1 x (hDS hx)) hh
        (((hasDerivAt_id t).smul_const x).const_add (c, 0)) h1).congr_deriv ?_
      simp only [id, one_smul]
      rw [hβ _ (hDS h1)]
      simp [mul_assoc, mul_comm x.1]
    simpa using constant_of_has_deriv_right_zero
      (fun t ht => (h0 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h0 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  set q := conj u h (c, 0)
  have hψ' {x : ℝ × ℝ} (hx : x ∈ square c R) (hx' : x ∉ disc c r) : ψ x = 0 := by
    by_contra h1
    exact hx' (hψD ⟨subset_tsupport _ h1, hx⟩)
  -- The connection has values on the line through `q.im`.
  have hK {x : ℝ × ℝ} (hx : x ∈ square c R) :
      conj u (fun y => curvature α y (1, 0) (0, 1)) x = ψ x • q.im := by
    rw [conj, hF x hx, mul_smul_comm, smul_mul_assoc]
    by_cases hx' : x ∈ disc c r
    · have h1 := hH (x := x - (c, 0)) (by simpa)
      rw [add_sub_cancel] at h1
      rw [← (star_mul_mul_parts (hu1 x hx) (h x)).2, ← h1, conj]
    · simp [hψ' hx hx']
  have hβ' {x : ℝ × ℝ} (hx : (c, 0) + x ∈ square c R) (v : ℝ × ℝ) :
      transformed u (fun y => α y v) v ((c, 0) + x) =
        ((x.1 * v.2 - x.2 * v.1) * ∫ t in (0 : ℝ)..1, t * ψ ((c, 0) + t • x)) • q.im := by
    rw [hβ x hx v, mul_smul, ← intervalIntegral.integral_smul_const]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hK (hSt hx ht), smul_smul]
  have hψρ {ρ : ℝ} (hρ : r < ρ) (hρR : ρ < R) : ∫ x in disc c ρ, ψ x = ∫ x in disc c r, ψ x := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_disc c ρ).measurableSet
      (fun x hx => ?_) fun x hx => ?_
    all_goals rw [← add_sub_cancel (c, 0) x] at hx ⊢
    · exact add_mem_disc.2 ((add_mem_disc.1 hx).trans (by gcongr))
    · exact hψ' (add_mem_square (hr.trans hρ).le hρR (add_mem_disc.1 hx.1).le) hx.2
  -- The circles around the disc.
  have hg {ρ : ℝ} (hρ : r < ρ) (hρR : ρ < R) :
      |(conj u b ((c, 0) + (-ρ, 0)) * star q).re| = ‖q.im‖ := by
    have hρ0 : 0 < ρ := hr.trans hρ
    let γ (φ : ℝ) : ℝ × ℝ := (ρ * cos φ, ρ * sin φ)
    have hγ0 (φ : ℝ) : (γ φ).1 ^ 2 + (γ φ).2 ^ 2 = ρ ^ 2 := by simp [γ, mul_pow, ← mul_add]
    have hγ (φ : ℝ) : (c, 0) + γ φ ∈ square c R \ closure (disc c r) :=
      ⟨add_mem_square hρ0.le hρR (hγ0 φ).le, fun h1 => by
        have := le_of_add_mem_closure h1
        rw [hγ0] at this
        nlinarith⟩
    have hl : Continuous fun φ : ℝ => ρ ^ 2 * ∫ t in (0 : ℝ)..1,
        t * ψ (c + t * (ρ * cos φ), t * (ρ * sin φ)) :=
      continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
    have hγ' (φ : ℝ) : HasDerivAt γ (ρ * -sin φ, ρ * cos φ) φ :=
      ((hasDerivAt_cos φ).const_mul ρ).prodMk ((hasDerivAt_sin φ).const_mul ρ)
    have h1 := commute_exp (a := -π) (b := π) hl (ξ := q.im)
      (B := fun φ => conj u b ((c, 0) + γ φ)) (fun φ => ?_) (by simp [γ])
    · have h2 := hγ π
      have h3 := star_mul_mul_parts (hu1 _ h2.1) (b ((c, 0) + γ π))
      rw [← integral_disc hρ0.le c hψ, hψρ hρ hρR] at h1
      rw [show ((-ρ, 0) : ℝ × ℝ) = γ π by simp [γ]]
      exact abs_re_mul_star ((norm_star_mul_mul (hu1 _ (hDS hc)) _).trans (hh1 _ hc))
        ((norm_star_mul_mul (hu1 _ h2.1) _).trans (hb1 _ h2).1) (h3.1.trans (hb1 _ h2).2) hψ0 hψπ h1
    · refine (hasDerivAt_conj (hSo.sdiff isClosed_closure) (hu'.mono sdiff_subset)
        (fun x hx => hu1 x hx.1) hb ((hγ' φ).const_add (c, 0)) (hγ φ)).congr_deriv ?_
      have h2 : (γ φ).1 * (ρ * cos φ) - (γ φ).2 * (ρ * -sin φ) = ρ ^ 2 := by
        rw [← hγ0 φ]
        simp [γ]
        ring
      rw [hβ' (hγ φ).1, h2, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      simp [γ]
  -- The point of the boundary.
  have hq : q.im = 0 := by
    have hxs (s : ℝ) : ((c - r - s, 0) : ℝ × ℝ) = (c, 0) + (-(r + s), 0) := by ext <;> simp; ring
    have hys (s : ℝ) : ((c - r + s, 0) : ℝ × ℝ) = (c, 0) + (s - r, 0) := by ext <;> simp; ring
    have hs : Ioo (0 : ℝ) (min (R - r) r) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by simp [hr, hR])
    have hxC {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (min (R - r) r)) :
        (c - r - s, 0) ∈ square c R \ closure (disc c r) := by
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hs.2
      rw [hxs]
      refine ⟨add_mem_square (ρ := r + s) (by linarith [hs.1]) (by linarith)
        (by simp only; linarith), fun h3 => ?_⟩
      have := le_of_add_mem_closure h3
      simp only at this
      nlinarith [hs.1]
    have hyD {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) (min (R - r) r)) : (c - r + s, 0) ∈ disc c r := by
      obtain ⟨h1, h2⟩ := lt_min_iff.1 hs.2
      rw [hys, add_mem_disc]
      simp only
      nlinarith [hs.1]
    have hx : Tendsto (fun s : ℝ => ((c - r - s, 0) : ℝ × ℝ)) (𝓝[>] 0)
        (𝓝[(closure (disc c r))ᶜ] (c - r, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds, by filter_upwards [hs] with s hs using (hxC hs).2⟩
    have hy : Tendsto (fun s : ℝ => ((c - r + s, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝[disc c r] (c - r, 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds, by filter_upwards [hs] with s hs using hyD hs⟩
    have hcu : ContinuousAt u (c - r, 0) := by
      refine hu.continuousOn.continuousAt (hSo.mem_nhds ?_)
      simpa [sub_eq_add_neg] using add_mem_square (c := c) (x := (-r, 0)) hr.le hR (by simp)
    have h1 := (hbh.comp (hx.prodMk hy)).abs.add
      (((hcu.tendsto.comp (hx.mono_right nhdsWithin_le_nhds)).sub
        (hcu.tendsto.comp (hy.mono_right nhdsWithin_le_nhds))).norm.const_mul 2)
    rw [sub_self, abs_zero, norm_zero, mul_zero, add_zero] at h1
    refine norm_le_zero_iff.1 (ge_of_tendsto h1 ?_)
    filter_upwards [hs] with s hs
    have h2 := hyD hs
    rw [← hg (ρ := r + s) (by linarith [hs.1]) (by linarith [(lt_min_iff.1 hs.2).1]), ← hxs,
      ← hH (x := (s - r, 0)) (by rwa [← hys]), ← hys]
    exact abs_re_le (hu1 _ (hxC hs).1) (hu1 _ (hDS h2)) (hb1 _ (hxC hs)).1 (hh1 _ h2)
  intro x hx
  have h1 := (star_mul_mul_parts (hu1 x (hDS hx)) (h x)).2
  have h2 := hH (x := x - (c, 0)) (by simpa)
  rw [add_sub_cancel] at h2
  rw [← conj, h2, hq] at h1
  rw [← norm_eq_zero, ← norm_star_mul_mul (hu1 x (hDS hx)), ← h1, norm_zero]

end FurtherProofs.SplitCircles

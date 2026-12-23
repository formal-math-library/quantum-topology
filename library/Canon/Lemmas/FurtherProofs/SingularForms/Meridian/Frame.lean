/-
Parallel frames of flat connections near a meridian of a link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Irreducible
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Chart

/-!
# Flat connections near a meridian

In polar coordinates near a point of a link a flat connection has a parallel frame, which changes by
a constant once around the link.  The constant is the monodromy; it is imaginary for connections in
the configuration space of a singular model.

## Main definitions

* `FurtherProofs.InstantonKnot.polarStrip`, `FurtherProofs.InstantonKnot.polarMap`: the polar
  coordinates.

## Main results

* `FurtherProofs.InstantonKnot.IsMeridianChart.exists_isFrameAlong`: the frames and the monodromy.
* `FurtherProofs.InstantonKnot.IsMeridianChart.holonomyAround_eq`: holonomies round meridians.
* `FurtherProofs.InstantonKnot.IsMeridianChart.re_eq_zero`: the monodromy is imaginary.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot.Model

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The domain of the polar coordinates. -/
def polarStrip (t : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 1) × ℂ) :=
  ball t ε ×ˢ {c | c.re < Real.log ε}

/-- The map `S` in polar coordinates. -/
def polarMap (S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]) (p : EuclideanSpace ℝ (Fin 1) × ℂ) : ℍ[ℝ] :=
  S (p.1, Complex.exp p.2)

/-- One turn around the link. -/
def polarPeriod : EuclideanSpace ℝ (Fin 1) × ℂ := (0, 2 * Real.pi * Complex.I)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
  {η : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 1)} {U : Set ℍ[ℝ]}
  {S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ]} {t : EuclideanSpace ℝ (Fin 1)} {ε : ℝ} {A B : Form}
  {p : EuclideanSpace ℝ (Fin 1) × ℂ} {G : Gram}

/-- The domain of the polar coordinates is open. -/
theorem isOpen_polarStrip : IsOpen (polarStrip t ε) :=
  isOpen_ball.prod (isOpen_lt Complex.continuous_re continuous_const)

/-- The domain of the polar coordinates is convex. -/
theorem convex_polarStrip : Convex ℝ (polarStrip t ε) :=
  (convex_ball t ε).prod (convex_halfSpace_re_lt _)

/-- The domain of the polar coordinates is periodic. -/
theorem add_polarPeriod_mem (hp : p ∈ polarStrip t ε) : p + polarPeriod ∈ polarStrip t ε := by
  simpa [polarStrip, polarPeriod] using hp

/-- One turn around the link leads back to the same point. -/
theorem polarMap_add_polarPeriod (S : EuclideanSpace ℝ (Fin 1) × ℂ → ℍ[ℝ])
    (p : EuclideanSpace ℝ (Fin 1) × ℂ) : polarMap S (p + polarPeriod) = polarMap S p := by
  simp [polarMap, polarPeriod, Complex.exp_periodic p.2]

/-- The coordinates of the points of the strip. -/
theorem exp_mem_ball (hε : 0 < ε) (hp : p ∈ polarStrip t ε) :
    (p.1, Complex.exp p.2) ∈ ball (t, (0 : ℂ)) ε := by
  rw [← ball_prod_same]
  refine ⟨hp.1, ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_exp]
  exact (Real.lt_log_iff_exp_lt hε).1 hp.2

namespace IsMeridianChart

variable (h : IsMeridianChart Γ ζ η U S t ε)
include h

/-- The polar coordinates are smooth. -/
theorem contDiffOn_polarMap (hε : 0 < ε) : ContDiffOn ℝ ∞ (polarMap S) (polarStrip t ε) :=
  h.contDiffOn.comp (contDiff_fst.prodMk contDiff_snd.cexp).contDiffOn fun _ hp =>
    exp_mem_ball hε hp

/-- The polar coordinates stay off the link and the arc. -/
theorem mapsTo_polarMap (hε : 0 < ε) : MapsTo (polarMap S) (polarStrip t ε) Γ.complement :=
  fun _ hp => h.mem_complement (exp_mem_ball hε hp) (Complex.exp_ne_zero _)

/-- The pullback of a connection to polar coordinates. -/
theorem isConnectionOn (hε : 0 < ε) (hB : ∀ a, SmoothOn (B a) Γ.complement)
    (hre : ∀ a, ∀ x ∈ Γ.complement, (B a x).re = 0) :
    IsConnectionOn (pullForm B (polarMap S)) (polarStrip t ε) :=
  isConnectionOn_pullForm isOpen_cone (fun _ hx => hx.1) hB isOpen_polarStrip
    (h.contDiffOn_polarMap hε) (h.mapsTo_polarMap hε) hre

/-- **Periodic frames** of flat connections. -/
theorem exists_isFrameAlong (hε : 0 < ε) (hB : ∀ a, SmoothOn (B a) Γ.complement)
    (hre : ∀ a, ∀ x ∈ Γ.complement, (B a x).re = 0)
    (hflat : ∀ a, ∀ x ∈ Γ.complement, curvatureForm B a x = 0) :
    ∃ g m, IsFrameAlong (.id ℝ _) (pullForm B (polarMap S)) (polarStrip t ε) g ∧ ‖m‖ = 1 ∧
      ∀ p ∈ polarStrip t ε, g (p + polarPeriod) = g p * m := by
  have hα := h.isConnectionOn hε hB hre
  have h0 : (t, ((Real.log ε - 1 : ℝ) : ℂ)) ∈ polarStrip t ε := ⟨mem_ball_self hε, by simp⟩
  obtain ⟨g, hg⟩ := exists_isFrameAlong_of_starConvex hα (fun p hp v w =>
    formCurvature_pullForm isOpen_cone (fun _ hx => hx.1) hB isOpen_polarStrip
      (h.contDiffOn_polarMap hε) (h.mapsTo_polarMap hε) hflat hp v w) isOpen_polarStrip subset_rfl
    (convex_polarStrip.starConvex h0)
  obtain ⟨m, hm, h1⟩ := exists_eq_mul_of_isPreconnected hα isOpen_polarStrip
    convex_polarStrip.isPreconnected subset_rfl hg (hg.comp isOpen_polarStrip isOpen_polarStrip
      (φ := (· + polarPeriod)) (by fun_prop) (fun _ => add_polarPeriod_mem) fun p _ => by
        rw [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.comp_id, pullForm, pullForm,
          polarMap_add_polarPeriod, ← fderiv_comp_add_right, funext (polarMap_add_polarPeriod S)])
  exact ⟨g, m, hg, hm, h1⟩

omit h in
/-- Turns around the link stay in the domain of the polar coordinates. -/
theorem line_mem (hp : p ∈ polarStrip t ε) (τ : ℝ) :
    p + (0, τ * Complex.I) ∈ polarStrip t ε := by
  simpa [polarStrip] using hp

omit h in
/-- The velocity of a turn. -/
theorem hasDerivAt_line (p : EuclideanSpace ℝ (Fin 1) × ℂ) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => p + ((0 : EuclideanSpace ℝ (Fin 1)), τ * Complex.I)) (0, Complex.I)
      τ := by
  refine ((hasDerivAt_const τ _).prodMk ?_).const_add p
  simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I

/-- The value of a one-form on the velocity of a meridian. -/
theorem pullForm_line (hε : 0 < ε) (B : Form) (hp : p ∈ polarStrip t ε) (τ : ℝ) :
    pullForm B (polarMap S) (p + (0, τ * Complex.I)) (0, Complex.I) =
      alongCurve B (fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))) τ :=
  pullForm_curve (ℓ := fun τ : ℝ => p + (0, τ * Complex.I)) B (hasDerivAt_line p τ)
    (((h.contDiffOn_polarMap hε).contDiffAt (isOpen_polarStrip.mem_nhds
      (line_mem hp τ))).differentiableAt (by simp)) (h.mapsTo_polarMap hε (line_mem hp τ)).1

/-- **Holonomies round meridians** of a connection which differs from a flat one by a multiple of a
parallel form. -/
theorem holonomyAround_eq (hε : 0 < ε)
    (hα : IsConnectionOn (pullForm B (polarMap S)) (polarStrip t ε)) {g : _ → ℍ[ℝ]} {m : ℍ[ℝ]}
    (hg : IsFrameAlong (.id ℝ _) (pullForm B (polarMap S)) (polarStrip t ε) g)
    (hgm : ∀ p ∈ polarStrip t ε, g (p + polarPeriod) = g p * m) (hp : p ∈ polarStrip t ε)
    {e : ℝ → ℍ[ℝ]} {s : ℝ} (he0 : e 0 = 1) (he : ∀ τ, HasDerivAt e (-(s • (m * e τ))) τ)
    (hA : ∀ τ : ℝ, alongCurve A (fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))) τ =
      alongCurve B (fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))) τ +
        s • (g (p + (0, τ * Complex.I)) * m * star (g (p + (0, τ * Complex.I))))) :
    holonomyAround A (fun τ : ℝ => polarMap S (p + (0, τ * Complex.I))) =
      g p * (m * e (2 * Real.pi)) * star (g p) := by
  set ℓ : ℝ → EuclideanSpace ℝ (Fin 1) × ℂ := fun τ => p + (0, τ * Complex.I) with hℓ
  have hℓp (τ : ℝ) : ℓ τ ∈ polarStrip t ε := line_mem hp τ
  have hℓd (τ : ℝ) : HasDerivAt ℓ (0, Complex.I) τ := hasDerivAt_line p τ
  have hℓc : Continuous ℓ := continuous_iff_continuousAt.2 fun τ => (hℓd τ).continuousAt
  have hA' (τ : ℝ) : alongCurve A (fun τ => polarMap S (ℓ τ)) τ =
      pullForm B (polarMap S) (ℓ τ) (0, Complex.I) + s • (g (ℓ τ) * m * star (g (ℓ τ))) := by
    rw [hA, ← h.pullForm_line hε B hp]
  have hgc : Continuous fun τ => g (ℓ τ) := hg.contDiffOn.continuousOn.comp_continuous hℓc hℓp
  have hc : Continuous fun τ => alongCurve A (fun τ => polarMap S (ℓ τ)) τ := by
    simp only [hA']
    exact ((hα.contDiffOn.continuousOn.comp_continuous hℓc hℓp).clm_apply continuous_const).add
      (((hgc.mul continuous_const).mul hgc.star).const_smul s)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn
    (s := Icc 0 (2 * Real.pi)))
  have h0 : ℓ 0 = p := by simp [hℓ]
  have h2 : ℓ (2 * Real.pi) = p + polarPeriod := by simp [hℓ, polarPeriod]
  have hn (τ : ℝ) : star (g (ℓ τ)) * g (ℓ τ) = 1 :=
    star_mul_of_norm_eq_one (hg.norm_eq_one _ (hℓp τ))
  rw [holonomyAround_eq_of_solution (fun τ hτ => hK τ (Ico_subset_Icc_self hτ))
    (u := fun τ => g (ℓ τ) * e τ * star (g p)) ?_ fun τ => ?_]
  · simp only [h2, hgm p hp, mul_assoc]
  · simp only [h0, he0, mul_one]
    exact mul_star_of_norm_eq_one (hg.norm_eq_one _ hp)
  · have h3 := ((hg.contDiffOn.contDiffAt (isOpen_polarStrip.mem_nhds (hℓp τ))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt τ (hℓd τ)
    have h4 := hg.fderiv_eq (ℓ τ) (0, Complex.I) (hℓp τ)
    rw [ContinuousLinearMap.id_apply] at h4
    rw [h4] at h3
    refine ((h3.mul (he τ)).mul_const (star (g p))).congr_deriv ?_
    have h5 (x : ℍ[ℝ]) : star (g (ℓ τ)) * (g (ℓ τ) * x) = x := by rw [← mul_assoc, hn, one_mul]
    rw [hA']
    simp only [Function.comp_apply, add_mul, neg_mul, mul_neg, neg_add, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h5]

/-- **The monodromy round the link** is imaginary for the flat connections in the configuration
space of a singular model. -/
theorem re_eq_zero (hε : 0 < ε) (hA : IsSingularModel Γ A)
    (hol : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (holonomyAround A fun τ : ℝ => S (t, r * Complex.exp (τ * Complex.I))).re = 0)
    {C : ℝ} (hC : ∀ x, ‖x‖ = 1 → ζ x ≠ 0 → ∀ a, ‖ζ x‖ * G x a a ≤ C)
    (hG : ∀ x ∈ Γ.complement, (G x).PosDef) (hB : B ∈ configurationSpace Γ.complement G A)
    (hα : IsConnectionOn (pullForm B (polarMap S)) (polarStrip t ε)) {g : _ → ℍ[ℝ]} {m : ℍ[ℝ]}
    (hg : IsFrameAlong (.id ℝ _) (pullForm B (polarMap S)) (polarStrip t ε) g)
    (hgm : ∀ p ∈ polarStrip t ε, g (p + polarPeriod) = g p * m) : m.re = 0 := by
  obtain ⟨D, hD⟩ := hB.2.2.2 0
  have h0 : (t, (0 : ℂ)) ∈ ball (t, (0 : ℂ)) ε := mem_ball_self hε
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ q in 𝓝 (t, (0 : ℂ)), ‖fderiv ℝ S q‖ ≤ M :=
    ⟨_, (((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h0)).fderiv_right
      (m := 0) (by simp)).continuousAt.norm.eventually_le_const (lt_add_one _))⟩
  have hαA := h.isConnectionOn hε hA.1 hA.2.1
  have key (r : ℝ) (hr : 0 < r) (hrε : r < ε)
      (hM : ∀ τ : ℝ, ‖fderiv ℝ S (t, r * Complex.exp (τ * Complex.I))‖ ≤ M)
      (hol : (holonomyAround A fun τ : ℝ => S (t, r * Complex.exp (τ * Complex.I))).re = 0) :
      |m.re| ≤ 3 * (|D| * |M| * √(C * r)) * (2 * Real.pi) := by
    set p : EuclideanSpace ℝ (Fin 1) × ℂ := (t, (Real.log r : ℝ)) with hpr
    have hp : p ∈ polarStrip t ε := ⟨mem_ball_self hε, Real.log_lt_log hr hrε⟩
    set ℓ : ℝ → EuclideanSpace ℝ (Fin 1) × ℂ := fun τ => p + (0, τ * Complex.I) with hℓ
    have hc (τ : ℝ) : polarMap S (ℓ τ) = S (t, r * Complex.exp (τ * Complex.I)) := by
      simp [polarMap, hℓ, hpr, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    have hℓs : ContDiff ℝ ∞ ℓ := contDiff_const.add
      (contDiff_const.prodMk (Complex.ofRealCLM.contDiff.mul contDiff_const))
    have hℓd (τ : ℝ) : deriv ℓ τ = (0, Complex.I) := (hasDerivAt_line p τ).deriv
    have hP (τ : ℝ) : DifferentiableAt ℝ (polarMap S) (ℓ τ) :=
      ((h.contDiffOn_polarMap hε).contDiffAt (isOpen_polarStrip.mem_nhds
        (line_mem hp τ))).differentiableAt (by simp)
    have h1 (τ : ℝ) : polarMap S (ℓ τ) ∈ Γ.complement := h.mapsTo_polarMap hε (line_mem hp τ)
    obtain ⟨u, hu0, hu, hAu⟩ := exists_solution_pullForm hαA hℓs (line_mem hp) hP fun τ => (h1 τ).1
    obtain ⟨v, hv0, hv, hBv⟩ := exists_solution_pullForm hα hℓs (line_mem hp) hP fun τ => (h1 τ).1
    have h2 := norm_solution_sub_le (L := 3 * (|D| * |M| * √(C * r))) (fun τ => hαA.re _ _
      (line_mem hp τ)) (fun τ => hα.re _ _ (line_mem hp τ)) hu0 hu hv0 hv fun τ => by
        rw [hℓd, h.pullForm_line hε B hp, h.pullForm_line hε A hp]
        have h3 : alongCurve B (fun τ => polarMap S (ℓ τ)) τ -
            alongCurve A (fun τ => polarMap S (ℓ τ)) τ =
              alongCurve (B - A) (fun τ => polarMap S (ℓ τ)) τ := by
          simp only [alongCurve, Pi.sub_apply, smul_sub]
          abel
        rw [h3]
        have hq := exp_mem_ball hε (line_mem hp τ)
        have h4 : ‖ζ (polarMap S (ℓ τ))‖ = r := by
          refine (congrArg norm (congrArg Prod.snd (h.apply_eq hq))).trans ?_
          simp [Complex.norm_exp, hpr, Real.exp_log hr]
        have h5 : ‖deriv (fun τ => polarMap S (ℓ τ)) τ‖ ≤ |M| * r := by
          have h6 : HasDerivAt (fun τ : ℝ => (t, r * Complex.exp (τ * Complex.I)))
              (0, r * (Complex.exp (τ * Complex.I) * Complex.I)) τ := by
            refine (hasDerivAt_const τ t).prodMk ((HasDerivAt.cexp ?_).const_mul (r : ℂ))
            simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
          have h7 : DifferentiableAt ℝ S (t, r * Complex.exp (τ * Complex.I)) := by
            refine (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds ?_)).differentiableAt (by simp)
            rw [← ball_prod_same]
            exact ⟨mem_ball_self hε, by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]⟩
          rw [funext hc]
          refine (congrArg norm (h7.hasFDerivAt.comp_hasDerivAt τ h6).deriv).trans_le ?_
          refine ((fderiv ℝ S _).le_of_opNorm_le ((hM τ).trans (le_abs_self M)) _).trans_eq ?_
          rw [Prod.norm_def]
          simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr, hr.le]
        refine (norm_alongCurve_le (h1 τ).1 (C := √(C / r) * |D|) fun a => ?_).trans ?_
        · refine (norm_snd_le_pairNorm (hG _ (h1 τ)) (0, B - A) a).trans (mul_le_mul
            (Real.sqrt_le_sqrt ((le_div_iff₀' hr).2 ?_)) ((hD _ (h1 τ)).trans (le_abs_self D))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          rw [← h4]
          exact hC _ (h1 τ).1 (norm_pos_iff.1 (h4 ▸ hr)) a
        · have h6 : √(C / r) * r = √(C * r) := by
            rw [← Real.sqrt_mul_self hr.le, ← Real.sqrt_mul' _ (by positivity),
              Real.sqrt_mul_self hr.le, ← mul_assoc, div_mul_cancel₀ _ hr.ne']
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity))
            zero_le_three).trans_eq ?_
          rw [← h6]
          ring
    have h3 := h.holonomyAround_eq hε hα hg hgm hp (A := B) (e := fun _ => 1) (s := 0) rfl
      (fun τ => by simpa using hasDerivAt_const τ (1 : ℍ[ℝ])) fun τ => by simp
    have h4 : (v (2 * Real.pi)).re = m.re := by
      rw [← hBv]
      refine (congrArg (fun q : ℍ[ℝ] => q.re) h3).trans ?_
      rw [PropertyP.re_mul_comm, mul_one, ← mul_assoc, star_mul_of_norm_eq_one
        (hg.norm_eq_one _ hp), one_mul]
    have h5 : (u (2 * Real.pi)).re = 0 := (congrArg (fun q : ℍ[ℝ] => q.re) hAu).symm.trans
      ((congrArg (fun c => (holonomyAround A c).re) (funext hc)).trans hol)
    have h6 : m.re = (v (2 * Real.pi) - u (2 * Real.pi)).re := by
      rw [Quaternion.re_sub, h4, h5, sub_zero]
    rw [h6]
    exact (PropertyP.abs_re_le_norm _).trans h2
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hM
  refine abs_nonpos_iff.1 (ge_of_tendsto (f := fun r => 3 * (|D| * |M| * √(C * r)) * (2 * Real.pi))
    (x := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds) ?_)
  filter_upwards [hol, Ioo_mem_nhdsGT hε, Ioo_mem_nhdsGT hδ] with r h1 h2 h3
  refine key r h2.1 h2.2 (fun τ => hb _ ?_) h1
  rw [← ball_prod_same]
  refine ⟨mem_ball_self hδ, ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_of_nonneg h3.1.le]
  exact h3.2

end IsMeridianChart

end FurtherProofs.InstantonKnot

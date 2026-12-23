/-
A change of phase which makes a Seifert surface a whole level of a complex function.
-/
import Canon.Lemmas.Analysis.CircleValuedArg
import Canon.Lemmas.Knot.ComplexLevelSurface
import Canon.Lemmas.Knot.RayLevelPeriod
import Canon.Lemmas.Knot.SeifertSurfaceChain
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# A Seifert surface as a whole ray level

Let a complex function on `ℝ³` vanish exactly and regularly on a knot and be `1` far away.  The
component of the knot in a regular ray level is a Seifert surface.  Off it the argument has a
real lift, which next to it stays within one period; so a change of phase with compact support,
constant next to the surface, moves all other values off the surface's value and this value to
`-1`.

## Main results

* `Knot.exists_shift_rayLevel_of_orientation`: the change of phase, for a positively oriented
  function.
* `Knot.exists_shift_rayLevel`: the change of phase.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}

/-- A non-zero multiple of a unit complex number by a positive real has the angle of the number. -/
theorem coe_arg_conj_mul_eq_zero_iff {v z : ℂ} (hv : ‖v‖ = 1) (hz : z ≠ 0) :
    ((conj v * z).arg : Real.Angle) = 0 ↔ ∃ r : ℝ, 0 < r ∧ z = r • v := by
  have h0 : conj v * z ≠ 0 := mul_ne_zero (fun h => by simp [(map_eq_zero _).1 h] at hv) hz
  constructor
  · intro h
    have h' : (conj v * z).arg = 0 := by
      rw [← Real.Angle.toReal_coe_eq_self_iff.2 ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, h,
        Real.Angle.toReal_zero]
    obtain ⟨h1, h2⟩ := Complex.arg_eq_zero_iff.1 h'
    refine ⟨(conj v * z).re, lt_of_le_of_ne h1 fun hre => h0 (Complex.ext hre.symm h2), ?_⟩
    exact (eq_smul_iff_conj_mul_eq hv).2 (Complex.ext rfl (by simp [h2]))
  · rintro ⟨r, hr, rfl⟩
    rw [(eq_smul_iff_conj_mul_eq hv).1 rfl, Complex.arg_ofReal_of_nonneg hr.le, Real.Angle.coe_zero]

/-- Far away a continuous lift of a constant circle value is constant. -/
theorem exists_forall_lift_eq {θ : EuclideanSpace ℝ (Fin 3) → ℝ} {R a : ℝ} (hR : 0 ≤ R)
    (hθ : ContinuousOn θ {x | R < ‖x‖}) (h : ∀ x, R < ‖x‖ → (θ x : Real.Angle) = a) :
    ∃ m : ℤ, ∀ x, R < ‖x‖ → θ x = a + m * (2 * Real.pi) := by
  have hpc : IsPathConnected ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ) :=
    isPathConnected_compl_closedBall (by rw [← Module.finrank_eq_rank]; norm_cast; simp) hR
  have hset : ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ) = {x | R < ‖x‖} := by
    ext x; simp
  rw [hset] at hpc
  obtain ⟨x₀, hx₀⟩ := hpc.nonempty
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h x₀ hx₀)
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h x hx)
  have : PreconnectedSpace {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} :=
    isPreconnected_iff_preconnectedSpace.1 hpc.isConnected.isPreconnected
  have hc : Continuous fun y : {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} => θ y :=
    continuousOn_iff_continuous_domRestrict.1 hθ
  have hloc : IsLocallyConstant fun y : {x : EuclideanSpace ℝ (Fin 3) | R < ‖x‖} => θ y :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
      have h1 := AddCircle.eventually_sub_eq_of_coe_eq (p := 2 * Real.pi) hc.continuousAt
        (g := fun _ => a) continuousAt_const (x := y)
        (Eventually.of_forall fun z => h z z.2)
      filter_upwards [h1] with z hz
      linarith
  have := hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩
  simp only at this
  linarith

/-- **A Seifert surface as a whole ray level, for a positively oriented function.**  A smooth
complex function on `ℝ³` that vanishes exactly on the knot, positively along it, and is `1` far
away becomes, after a change of phase `g` with compact support, one whose value set
`ℝ_{<0}` is an oriented surface of the knot off the knot, along whose normal the imaginary part
of its negative increases. -/
theorem exists_shift_rayLevel_of_orientation (hΦ : ContDiff ℝ ∞ Φ)
    (hzero : ∀ x, Φ x = 0 ↔ x ∈ K.carrier) (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → Φ x = 1)
    (hor : ∀ i t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 3),
      (Matrix.of ![a.ofLp, b.ofLp, (deriv (K i) t).ofLp]).det =
        κ * (conj (fderiv ℝ Φ (K i t) a) * fderiv ℝ Φ (K i t) b).im) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ), IsSeifertMatrix.IsOrientedSurface K F ν ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      K.carrier ∪ rayLevel (fun x => Complex.exp (g x * Complex.I) * Φ x) (-1) = F ∧
      ∀ p ∈ F, 0 < fderiv ℝ (fun x => (-(Complex.exp (g x * Complex.I) * Φ x)).im) p (ν p) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hfar
  have hKne : K.carrier.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  have hKc : IsConnected K.carrier := by
    rw [show K.carrier = range (K 0) by
      ext x
      simp only [Link.carrier, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun h => ⟨0, h⟩⟩]
    exact isConnected_range (K.contDiff 0).continuous
  obtain ⟨F, ν, v, hF, hv, hv', hFG, hGF, hpos⟩ := exists_isOrientedSurface_in_rayLevel K hΦ hzero
    ⟨R₀, fun x hx => by simp [hR₀ x hx]⟩ hor
    fun u _ _ => ⟨_, hKc, Subset.rfl, subset_union_left⟩
  obtain ⟨⟨genus, hType⟩, hint, hedge, -⟩ := id hF
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hKF : K.carrier ⊆ F := fun x hx => (hedge x hx).mem hx
  have hne : ∀ x ∉ F, Φ x ≠ 0 := fun x hx h => hx (hKF ((hzero x).1 h))
  -- the argument relative to the direction of the surface and its lift off the surface
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hψ : AddCircle.HasSmoothLiftsOn
      (fun x => (conj v * Φ x).arg : EuclideanSpace ℝ (Fin 3) → Real.Angle) K.carrierᶜ :=
    (AddCircle.hasSmoothLiftsOn_arg isOpen_univ (contDiff_const.mul hΦ).contDiffOn).mono
      fun x hx => ⟨trivial, mul_ne_zero (by simpa using hv0) fun h => hx ((hzero x).1 h)⟩
  obtain ⟨θ, hθc, hθ⟩ := exists_lift_off_surface (p := 2 * Real.pi) Real.two_pi_pos hF
    fun x hx => hψ.continuousAt hx
  have hθs : ContDiffOn ℝ ∞ θ Fᶜ := fun x hx => by
    obtain ⟨U, hU, hxU, f, hf, hfψ⟩ := hψ x fun h => hx (hKF h)
    have he := AddCircle.eventually_sub_eq_of_coe_eq (p := 2 * Real.pi)
      (hθc.continuousAt (hFc.isClosed.isOpen_compl.mem_nhds hx))
      (hf.continuousOn.continuousAt (hU.mem_nhds hxU)) (by
        filter_upwards [hFc.isClosed.isOpen_compl.mem_nhds hx, hU.mem_nhds hxU] with y hy hyU
        exact (hθ y hy).trans (hfψ y hyU).symm)
    refine (((hf.contDiffAt (hU.mem_nhds hxU)).add
      (contDiffAt_const (c := θ x - f x))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he] with y hy
    linarith
  -- next to the surface it keeps to one period
  obtain ⟨k, W, hW, hFW, hWO, hWk⟩ := exists_nhds_forall_mem_Ioo
    (isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hType)).isPreconnected
    hint hedge hKne hGF.isOpen_compl (fun x hx h => h.2 hx) hθc Real.two_pi_pos
    fun x hxO hxF m hm => hxO ⟨Or.inr <| by
      refine (coe_arg_conj_mul_eq_zero_iff hv (hne x hxF)).1 ?_
      refine (hθ x hxF).symm.trans ?_
      rw [hm]
      exact Real.Angle.coe_eq_zero_iff.2 ⟨m, by simp⟩, hxF⟩
  -- the value far away
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.pi + (-conj v).arg := ⟨_, rfl⟩
  have hre : 0 < (-conj v).re := by simp; linarith
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have ha1 : (a : Real.Angle) = (conj v).arg := by
    rw [ha, Real.Angle.coe_add, Complex.arg_neg_coe_angle (by simpa using hv0), add_comm,
      add_assoc, Real.Angle.coe_pi_add_coe_pi, add_zero]
  obtain ⟨R, hR, hFR⟩ : ∃ R, max R₀ 0 ≤ R ∧ F ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hFc.isBounded.subset_closedBall 0
    exact ⟨max R (max R₀ 0), le_max_right _ _,
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have houtF : ∀ x, R < ‖x‖ → x ∉ F := fun x hx h => by
    have := hFR h
    rw [mem_closedBall_zero_iff] at this
    linarith
  obtain ⟨m, hm⟩ := exists_forall_lift_eq hR0 (hθc.mono fun x hx => houtF x hx) (a := a)
    fun x hx => by
      refine (hθ x (houtF x hx)).trans ?_
      rw [ha1, hR₀ x (((le_max_left _ _).trans hR).trans hx.le), mul_one]
  -- the cut-off and the change of phase
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (n := ⊤) hFc.isClosed (t := W ∩ Metric.ball 0 (R + 1)) (by
      rw [(hW.inter Metric.isOpen_ball).interior_eq]
      exact fun x hx => ⟨hFW hx, Metric.closedBall_subset_ball (by linarith) (hFR hx)⟩)
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, g = fun x =>
      f x * (a - Real.pi) + (1 - f x) * (a - (θ x - k * (2 * Real.pi))) +
        ((m : ℝ) - k) * (2 * Real.pi) := ⟨_, rfl⟩
  have hgF : ∀ p ∈ F, g =ᶠ[𝓝 p] fun _ => a - Real.pi + ((m : ℝ) - k) * (2 * Real.pi) :=
    fun p hp => (hf1.filter_mono (nhds_le_nhdsSet hp)).mono fun y hy => by rw [hg]; simp [hy]
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ F
    · exact contDiffAt_const.congr_of_eventuallyEq (hgF x hx)
    · have h1 : ContDiffAt ℝ ∞ f x := f.contMDiff.contDiff.contDiffAt
      have h2 : ContDiffAt ℝ ∞ θ x := hθs.contDiffAt (hFc.isClosed.isOpen_compl.mem_nhds hx)
      rw [hg]
      fun_prop
  have hgsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R + 1))
      fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    have h0 : f x = 0 := hf0 x fun h => by
      have := h.2
      rw [mem_ball_zero_iff] at this
      linarith
    rw [hg]
    simp only [h0, hm x (by linarith)]
    ring
  have hrot : Complex.exp ((a - Real.pi + ((m : ℝ) - k) * (2 * Real.pi) : ℝ) * Complex.I) =
      -conj v := by
    have h1 : Complex.exp ((a : ℂ) * Complex.I) = conj v := by
      have h2 : Complex.exp (((conj v).arg : ℂ) * Complex.I) = conj v := by
        have := Complex.norm_mul_exp_arg_mul_I (conj v)
        rwa [Complex.norm_conj, hv, Complex.ofReal_one, one_mul] at this
      rw [← h2]
      obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha1
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by
        rw [show (a : ℂ) = ((conj v).arg + 2 * Real.pi * n : ℝ) by exact_mod_cast by linarith]
        push_cast
        ring⟩
    rw [show ((a - Real.pi + ((m : ℝ) - k) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (a : ℂ) * Complex.I - Real.pi * Complex.I + ((m - k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_sub,
      Complex.exp_pi_mul_I, h1, div_neg, div_one]
  refine ⟨F, ν, g, hF, hgs, hgsupp, ?_, fun p hp => ?_⟩
  · refine Subset.antisymm (union_subset hKF ?_) fun x hx => ?_
    · rintro x ⟨r, hr, hxr⟩
      by_contra hxF
      -- off the surface the new angle is not that of `-1`
      have hθ0 : ((θ x + g x : ℝ) : Real.Angle) = ((conj v).arg + Real.pi : ℝ) := by
        have hΦ0 := hne x hxF
        have h1 : (θ x : Real.Angle) = (conj v * Φ x).arg := hθ x hxF
        rw [Real.Angle.coe_add, Real.Angle.coe_add]
        have hz : Φ x = (-r : ℝ) • Complex.exp ((-g x : ℝ) * Complex.I) := by
          have := congrArg (fun z => Complex.exp ((-g x : ℝ) * Complex.I) * z) hxr
          simp only [← mul_assoc, ← Complex.exp_add] at this
          rw [show ((-g x : ℝ) : ℂ) * Complex.I + (g x : ℂ) * Complex.I = 0 by push_cast; ring,
            Complex.exp_zero, one_mul] at this
          rw [this, Complex.real_smul, Complex.real_smul]
          push_cast
          ring
        have hcv : conj v ≠ 0 := by simpa using hv0
        have h2 : ((conj v * Φ x).arg : Real.Angle) = (conj v).arg + Real.pi - g x := by
          rw [Complex.arg_mul_coe_angle hcv hΦ0, hz, Complex.real_smul, Complex.ofReal_neg,
            neg_mul, Complex.arg_neg_coe_angle (mul_ne_zero (by exact_mod_cast hr.ne')
              (Complex.exp_ne_zero _)), Complex.arg_real_mul _ hr, Complex.arg_exp,
            Real.Angle.coe_toIocMod]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
            Complex.I_re, mul_one, mul_zero, add_zero, Real.Angle.coe_neg]
          abel
        rw [h1, h2]
        abel
      rw [Real.Angle.coe_add _ Real.pi, ← ha1, ← Real.Angle.coe_add] at hθ0
      obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hθ0
      simp only [hg] at hn
      have hcases : θ x + (f x * (a - Real.pi) + (1 - f x) * (a - (θ x - k * (2 * Real.pi)))) -
          k * (2 * Real.pi) ∈ Ioo (a - Real.pi) (a + Real.pi) := by
        by_cases hxW : x ∈ W ∧ x ∈ Metric.ball 0 (R + 1)
        · obtain ⟨l1, l2⟩ := hWk x hxW.1 hxF
          obtain ⟨c0, c1⟩ := hf01 x
          rw [show θ x + (f x * (a - Real.pi) + (1 - f x) * (a - (θ x - k * (2 * Real.pi)))) -
            k * (2 * Real.pi) = f x * (θ x - k * (2 * Real.pi) + (a - Real.pi)) + (1 - f x) * a
            by ring]
          rcases eq_or_lt_of_le c0 with hf | hf
          · rw [← hf]; constructor <;> linarith [Real.pi_pos]
          · constructor <;> nlinarith [mul_pos hf (sub_pos.2 l1), mul_pos hf (sub_pos.2 l2),
              mul_nonneg (sub_nonneg.2 c1) Real.pi_pos.le]
        · rw [hf0 x hxW]
          constructor <;> linarith [Real.pi_pos]
      have h1 : ((2 * n : ℤ) : ℝ) * Real.pi + (a + Real.pi) - ((m : ℝ)) * (2 * Real.pi) =
          θ x + (f x * (a - Real.pi) + (1 - f x) * (a - (θ x - k * (2 * Real.pi)))) -
            k * (2 * Real.pi) := by push_cast; linarith
      rw [← h1] at hcases
      have hpi := Real.pi_pos
      have l : ((n : ℝ) - m) * (2 * Real.pi) > -(2 * Real.pi) := by
        have := hcases.1; push_cast at this; linarith
      have u : ((n : ℝ) - m) * (2 * Real.pi) < 0 := by
        have := hcases.2; push_cast at this; linarith
      have l' : (-1 : ℝ) < n - m := by nlinarith
      have u' : (n : ℝ) - m < 0 := by nlinarith
      have l'' : (m : ℤ) < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
      have u'' : n < m := by exact_mod_cast (show (n : ℝ) < m by linarith)
      omega
    · rcases hFG hx with hxK | ⟨r, hr, hxr⟩
      · exact Or.inl hxK
      · refine Or.inr ⟨r, hr, ?_⟩
        dsimp only
        rw [(hgF x hx).self_of_nhds, hrot, neg_mul, (eq_smul_iff_conj_mul_eq hv).1 hxr,
          Complex.real_smul, mul_neg_one]
  · refine lt_of_lt_of_eq (hpos p hp) (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (ν p)) ?_)
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hgF p hp] with y hy
    rw [hy, hrot, neg_mul, neg_neg]

/-- The oriented area form of the differential at the points of a knot on which the function
vanishes is a continuous non-vanishing multiple of the determinant with the velocity. -/
theorem exists_orientation_factor (hΦ : ContDiff ℝ ∞ Φ) (hzero : ∀ x, Φ x = 0 ↔ x ∈ K.carrier)
    (hsub : ∀ p ∈ K.carrier, Function.Surjective (fderiv ℝ Φ p)) :
    ∃ μ : ℝ → ℝ, Continuous μ ∧ (∀ t, μ t ≠ 0) ∧ ∀ t (a b : EuclideanSpace ℝ (Fin 3)),
      (Matrix.of ![a.ofLp, b.ofLp, (deriv (K 0) t).ofLp]).det =
        μ t * (conj (fderiv ℝ Φ (K 0 t) a) * fderiv ℝ Φ (K 0 t) b).im := by
  let B : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun t a b =>
    (conj (fderiv ℝ Φ (K 0 t) a) * fderiv ℝ Φ (K 0 t) b).im
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := deriv (K 0)
  -- the form vanishes on the velocity
  have hAw : ∀ t, fderiv ℝ Φ (K 0 t) (w t) = 0 := fun t => by
    have h1 := (hΦ.differentiable (by simp) (K 0 t)).hasFDerivAt.comp_hasDerivAt t
      (((K.contDiff 0).differentiable (by simp)) t).hasDerivAt
    have h2 : (Φ ∘ K 0) = fun _ => 0 :=
      funext fun s => (hzero _).2 (mem_iUnion.2 ⟨0, s, rfl⟩)
    rw [h2] at h1
    exact ((hasDerivAt_const t (0 : ℂ)).unique h1).symm
  have hexp : ∀ a : EuclideanSpace ℝ (Fin 3), a = a 0 • e 0 + a 1 • e 1 + a 2 • e 2 := fun a => by
    ext i; fin_cases i <;> simp [e]
  have hB : ∀ t a b, B t a b = (a 1 * b 2 - a 2 * b 1) * B t (e 1) (e 2) +
      (a 2 * b 0 - a 0 * b 2) * B t (e 2) (e 0) + (a 0 * b 1 - a 1 * b 0) * B t (e 0) (e 1) :=
    fun t a b => by
      simp only [B]
      conv_lhs => rw [hexp a, hexp b]
      simp only [map_add, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
        Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
  let q : ℝ → ℝ := fun t => w t 0 * B t (e 1) (e 2) + w t 1 * B t (e 2) (e 0) +
    w t 2 * B t (e 0) (e 1)
  let n : ℝ → ℝ := fun t => w t 0 ^ 2 + w t 1 ^ 2 + w t 2 ^ 2
  have hn : ∀ t, 0 < n t := fun t => by
    rw [show n t = ‖w t‖ ^ 2 by simp [n, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]]
    exact pow_pos (norm_pos_iff.2 (K.deriv_ne_zero 0 t)) 2
  have hdet : ∀ t a b, n t * B t a b = q t *
      (Matrix.of ![a.ofLp, b.ofLp, (w t).ofLp]).det := fun t a b => by
    have hw0 : ∀ i, B t (e i) (w t) = 0 := fun i => by simp [B, hAw t]
    have c0 := hw0 0
    have c1 := hw0 1
    have c2 := hw0 2
    rw [hB] at c0 c1 c2
    simp only [e, PiLp.single_apply, Fin.reduceEq, ↓reduceIte] at c0 c1 c2
    rw [hB, Matrix.det_fin_three]
    simp only [n, q, e, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination ((a 2 * b 0 - a 0 * b 2) * w t 0 - (a 1 * b 2 - a 2 * b 1) * w t 1) * c2 +
      ((a 0 * b 1 - a 1 * b 0) * w t 1 - (a 2 * b 0 - a 0 * b 2) * w t 2) * c0 +
      ((a 1 * b 2 - a 2 * b 1) * w t 2 - (a 0 * b 1 - a 1 * b 0) * w t 0) * c1
  have hq : ∀ t, q t ≠ 0 := fun t h0 => by
    obtain ⟨a, ha⟩ := hsub _ (mem_iUnion.2 ⟨0, t, rfl⟩) 1
    obtain ⟨b, hb⟩ := hsub _ (mem_iUnion.2 ⟨0, t, rfl⟩) Complex.I
    have := hdet t a b
    rw [h0, zero_mul] at this
    simp only [B, ha, hb, map_one, one_mul, Complex.I_im, mul_one] at this
    linarith [hn t]
  refine ⟨fun t => n t / q t, ?_, fun t => div_ne_zero (hn t).ne' (hq t), fun t a b => ?_⟩
  · have hw : Continuous w := (K.contDiff 0).continuous_deriv (by simp)
    have hD : Continuous fun t => fderiv ℝ Φ (K 0 t) :=
      (hΦ.continuous_fderiv (by simp)).comp (K.contDiff 0).continuous
    have hwi : ∀ i, Continuous fun t => w t i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw
    have hBc : ∀ a b, Continuous fun t => B t a b := fun a b =>
      Complex.continuous_im.comp ((Complex.continuous_conj.comp
        (hD.clm_apply continuous_const)).mul (hD.clm_apply continuous_const))
    exact ((((hwi 0).pow 2).add ((hwi 1).pow 2)).add ((hwi 2).pow 2)).div
      ((((hwi 0).mul (hBc _ _)).add ((hwi 1).mul (hBc _ _))).add ((hwi 2).mul (hBc _ _))) hq
  · change (Matrix.of ![a.ofLp, b.ofLp, (w t).ofLp]).det = n t / q t * B t a b
    rw [div_mul_eq_mul_div, hdet, mul_div_cancel_left₀ _ (hq t)]

/-- **A Seifert surface as a whole ray level.**  A smooth complex function on `ℝ³` that vanishes
exactly and regularly on the knot and is `1` far away becomes, after a change of phase `g` with
compact support, one whose value set `ℝ_{<0}` is an oriented surface of the knot off the knot;
along the normal or along its negative the imaginary part of its negative increases. -/
theorem exists_shift_rayLevel (hΦ : ContDiff ℝ ∞ Φ) (hzero : ∀ x, Φ x = 0 ↔ x ∈ K.carrier)
    (hfar : ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → Φ x = 1)
    (hsub : ∀ p ∈ K.carrier, Function.Surjective (fderiv ℝ Φ p)) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ) (σ : ℝ), IsSeifertMatrix.IsOrientedSurface K F ν ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      K.carrier ∪ rayLevel (fun x => Complex.exp (g x * Complex.I) * Φ x) (-1) = F ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ p ∈ F, 0 < σ * fderiv ℝ (fun x => (-(Complex.exp (g x * Complex.I) * Φ x)).im) p (ν p) := by
  obtain ⟨μ, hμc, hμ0, hμ⟩ := exists_orientation_factor hΦ hzero hsub
  have h := (isPreconnected_univ.image μ hμc.continuousOn).ordConnected.out
  by_cases hpos : 0 < μ 0
  · have hall : ∀ t, 0 < μ t := fun t => by
      by_contra hlt
      obtain ⟨s, -, hs⟩ := h ⟨t, trivial, rfl⟩ ⟨0, trivial, rfl⟩ ⟨not_lt.1 hlt, hpos.le⟩
      exact hμ0 s hs
    obtain ⟨F, ν, g, hF, hg, hgs, hlev, hν⟩ := exists_shift_rayLevel_of_orientation hΦ hzero hfar
      fun i t => ⟨μ t, hall t, fun a b => by rw [Subsingleton.elim i 0]; exact hμ t a b⟩
    exact ⟨F, ν, g, 1, hF, hg, hgs, hlev, Or.inl rfl, fun p hp => by rw [one_mul]; exact hν p hp⟩
  · have hall : ∀ t, μ t < 0 := fun t => by
      by_contra hle
      obtain ⟨s, -, hs⟩ := h ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩ ⟨not_lt.1 hpos, not_lt.1 hle⟩
      exact hμ0 s hs
    obtain ⟨F, ν, g, hF, hg, hgs, hlev, hν⟩ := exists_shift_rayLevel_of_orientation
      (Φ := fun x => conj (Φ x)) (Complex.conjCLE.contDiff.comp hΦ)
      (fun x => by rw [map_eq_zero]; exact hzero x)
      (let ⟨R, hR⟩ := hfar; ⟨R, fun x hx => by simp [hR x hx]⟩)
      fun i t => ⟨-μ t, neg_pos.2 (hall t), fun a b => by
        have hd : ∀ w, fderiv ℝ (fun x => conj (Φ x)) (K 0 t) w =
            conj (fderiv ℝ Φ (K 0 t) w) := fun w => by
          rw [show fderiv ℝ (fun x => conj (Φ x)) (K 0 t) = _ from
            (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp _
              (hΦ.differentiable (by simp) (K 0 t)).hasFDerivAt).fderiv]
          rfl
        rw [Subsingleton.elim i 0, hμ t a b, hd, hd]
        rw [show conj (conj (fderiv ℝ Φ (K 0 t) a)) * conj (fderiv ℝ Φ (K 0 t) b) =
          conj (conj (fderiv ℝ Φ (K 0 t) a) * fderiv ℝ Φ (K 0 t) b) by simp, Complex.conj_im]
        ring⟩
    have hconj : ∀ x, Complex.exp ((-g x : ℝ) * Complex.I) * Φ x =
        conj (Complex.exp ((g x : ℝ) * Complex.I) * conj (Φ x)) := fun x => by
      rw [map_mul, ← Complex.exp_conj, Complex.conj_conj]
      simp
    refine ⟨F, ν, fun x => -g x, -1, hF, hg.neg, hgs.neg, ?_, Or.inr rfl, fun p hp => ?_⟩
    · rw [← hlev]
      congr 1
      ext x
      simp only [rayLevel, mem_ofPred_eq, hconj]
      refine exists_congr fun r => and_congr_right fun _ => ?_
      conv_rhs => rw [← (starRingEnd ℂ).injective.eq_iff]
      simp
    · refine lt_of_lt_of_eq (hν p hp) ?_
      rw [show (fun x => (-(Complex.exp (((-g x : ℝ) : ℂ) * Complex.I) * Φ x)).im) =
        fun x => -(-(Complex.exp ((g x : ℝ) * Complex.I) * conj (Φ x))).im from
          funext fun x => by rw [hconj]; simp; ring, fderiv_fun_neg]
      simp

end Knot

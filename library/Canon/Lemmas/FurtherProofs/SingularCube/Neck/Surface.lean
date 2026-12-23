/-
A hypersurface in the line times a solid torus with a tongue.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue

/-!
# The odd neck in coordinates

In the line times a solid torus lies the product of the circle with a 2-sphere, as the boundary of a
neighbourhood of the core at the time zero.  Here it is changed near one point, so that its inside
reaches a ball at the end of a tongue: the distance from the core is multiplied by a function which
is one away from the tongue.

## Main definitions

* `FurtherProofs.SingularCube.IsNeckPoint ε x u`: coordinates of the neck near the ball.
* `FurtherProofs.SingularCube.IsNeckMap K ε j F`: the neck and its equation.

## Main result

* `FurtherProofs.SingularCube.exists_isNeckMap`: the neck exists.
-/

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The point `u` has the coordinates `x`: a height and two angles. -/
def IsNeckPoint (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : Circle × S2) : Prop :=
  u.1 = Circle.exp (ε * x 1) ∧ u.2.1 0 = ε * x 0 ∧
    ∃ r : ℝ, 0 < r ∧ (⟨u.2.1 1, u.2.1 2⟩ : ℂ) = -(r * Complex.exp (ε * x 2 * Complex.I))

/-- The angles of a point near the ball. -/
theorem IsNeckPoint.arg_eq {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {u : Circle × S2}
    (h : IsNeckPoint ε x u) (hx : ∀ i, |ε * x i| < Real.pi) :
    (u.1 : ℂ).arg = ε * x 1 ∧ (-⟨u.2.1 1, u.2.1 2⟩ : ℂ).arg = ε * x 2 := by
  obtain ⟨h1, -, r, hr, h3⟩ := h
  constructor
  · rw [h1, Circle.arg_exp (abs_lt.1 (hx 1)).1 (abs_lt.1 (hx 1)).2.le]
  · rw [h3, neg_neg, ← Complex.ofReal_mul, Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨(abs_lt.1 (hx 2)).1, (abs_lt.1 (hx 2)).2.le⟩

/-- The coordinates of a point near the ball are unique. -/
theorem IsNeckPoint.eq {ε : ℝ} (hε : ε ≠ 0) {x y : EuclideanSpace ℝ (Fin 3)} {u : Circle × S2}
    (hx : IsNeckPoint ε x u) (hy : IsNeckPoint ε y u) (hx' : ∀ i, |ε * x i| < Real.pi)
    (hy' : ∀ i, |ε * y i| < Real.pi) : x = y := by
  ext i
  refine mul_left_cancel₀ hε ?_
  fin_cases i
  · exact hx.2.1.symm.trans hy.2.1
  · exact (hx.arg_eq hx').1.symm.trans (hy.arg_eq hy').1
  · exact (hx.arg_eq hx').2.symm.trans (hy.arg_eq hy').2

/-- The map `j` embeds the odd neck as the zeros of `F`. -/
structure IsNeckMap (K ε : ℝ) (j : Circle × S2 → ℝ × (Circle × ℂ)) (F : ℝ × (Circle × ℂ) → ℝ) :
    Prop where
  contMDiff : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ j
  injective : Injective j
  injective_mfderiv (u : Circle × S2) :
    Injective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) j u)
  contMDiff_equation : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞ F
  preimage_zero : F ⁻¹' {0} = range j
  mfderiv_ne_zero (u : Circle × S2) :
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) F (j u) ≠ 0
  /-- The height is the time, and the angles are kept. -/
  apply (u : Circle × S2) : (j u).1 = u.2.1 0 / ε ∧ (j u).2.1 = u.1 ∧
    ∃ c : ℝ, 0 < c ∧ (j u).2.2 = c * ⟨u.2.1 1, u.2.1 2⟩ ∧ (1 / 2 ≤ |u.2.1 0| → c = 1)
  /-- The neck near the ball. -/
  apply_of_isNeckPoint (u : Circle × S2) (x : EuclideanSpace ℝ (Fin 3)) : IsNeckPoint ε x u →
    ‖x‖ ≤ 5 → j u = (x 0, tonguePoint ε !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2])
  /-- The inside lies near the core and in the tongue. -/
  of_nonpos (p : ℝ × (Circle × ℂ)) : F p ≤ 0 → |p.1| ≤ 1 / ε ∧ (‖p.2.2‖ ≤ 1 ∨
    ∃ (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ), p = (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∧
      -1 ≤ 2 * ε * y ∧ K * y ≤ 9 - ‖x‖ ^ 2)
  /-- The inside is largest at the time zero. -/
  nonpos_zero (t : ℝ) (x : Circle × ℂ) : F (t, x) ≤ 0 → F (0, x) ≤ 0
  /-- A neighbourhood of the core lies inside. -/
  neg_of_sq_lt (p : ℝ × (Circle × ℂ)) : (ε * p.1) ^ 2 + ‖p.2.2‖ ^ 2 < 1 → F p < 0
  /-- A part of the tongue lies inside. -/
  neg_of_lt (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ) : ‖x‖ ≤ 3 → K * y < 9 - ‖x‖ ^ 2 →
    F (x 0, tonguePoint ε !₂[x 1, y, x 2]) < 0
  /-- Near the ball the neck is transverse to the line, but for the time zero. -/
  mul_deriv_pos (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ < 5 → x 0 ≠ 0 →
    0 < x 0 * deriv (fun t => F (t, tonguePoint ε !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2])) (x 0)

/-- The logarithm of the distance of the neck from the core, near the ball. -/
private def neckLog (ε K : ℝ) (p : ℝ × (ℂ × ℂ)) : ℝ :=
  1 / 2 + (9 * ε ^ 2 - ((ε * p.1) ^ 2 + p.2.1.arg ^ 2 + (-p.2.2).arg ^ 2)) / (ε * K)

/-- The logarithm of the factor by which the neck is further away from the core than the round
one. -/
private def neckShift (ε K : ℝ) (p : ℝ × (ℂ × ℂ)) : ℝ :=
  Real.smoothTransition (4 * neckLog ε K p) *
    (neckLog ε K p - Real.log (1 - (ε * p.1) ^ 2) / 2)

/-- The shift, cut off near the core. -/
private def neckBump (ε K : ℝ) (p : ℝ × (ℂ × ℂ)) : ℝ :=
  Real.smoothTransition (4 * ‖p.2.2‖ ^ 2 - 1) * neckShift ε K p

private theorem neckShift_eq_zero {ε K : ℝ} {p : ℝ × (ℂ × ℂ)} (h : neckLog ε K p ≤ 0) :
    neckShift ε K p = 0 := by
  rw [neckShift, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The shift depends on the direction from the core alone. -/
private theorem neckShift_smul {ε K : ℝ} {t : ℝ} {v z : ℂ} {c : ℝ} (hc : 0 < c) :
    neckShift ε K (t, (v, c * z)) = neckShift ε K (t, (v, z)) := by
  simp only [neckShift, neckLog, ← mul_neg, Complex.arg_real_mul _ hc]

/-- The argument is smooth at a point or large near it. -/
private theorem mem_slitPlane_or {v : ℂ} (hv : v ≠ 0) :
    v ∈ Complex.slitPlane ∨ ∀ᶠ w in 𝓝 v, 1 < w.arg ^ 2 := by
  rcases le_or_gt 0 v.re with h | h
  · refine .inl (Complex.mem_slitPlane_iff.2 ?_)
    rcases h.eq_or_lt with h' | h'
    · exact .inr fun h1 => hv (Complex.ext h'.symm h1)
    · exact .inl h'
  · refine .inr ((Complex.continuous_re.continuousAt.eventually_lt continuousAt_const h).mono
      fun w hw => ?_)
    have h1 := mt Complex.abs_arg_le_pi_div_two_iff.1 hw.not_ge
    rw [one_lt_sq_iff_one_lt_abs]
    linarith [Real.one_le_pi_div_two]

section

variable {ε K : ℝ} (hK : 0 < K) (hK' : K ≤ 1) (hε : 0 < ε) (hεK : ε ≤ K / 64) {p : ℝ × (ℂ × ℂ)}

include hK hK' hε hεK

private theorem neckLog_nonpos
    (h : 1 / 4 ≤ (ε * p.1) ^ 2 + p.2.1.arg ^ 2 + (-p.2.2).arg ^ 2) : neckLog ε K p ≤ 0 := by
  have h1 : ε ^ 2 ≤ ε * K := by nlinarith
  have h2 : ε * K ≤ 1 / 64 := by nlinarith
  have h3 : (9 * ε ^ 2 - ((ε * p.1) ^ 2 + p.2.1.arg ^ 2 + (-p.2.2).arg ^ 2)) / (ε * K) ≤
      -(1 / 2) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [neckLog]
  linarith

private theorem sq_lt_of_neckShift_ne (h : neckShift ε K p ≠ 0) :
    0 < neckLog ε K p ∧ (ε * p.1) ^ 2 < 1 / 4 := by
  have h1 := lt_of_not_ge fun h1 => h (neckShift_eq_zero h1)
  refine ⟨h1, lt_of_not_ge fun h2 => h1.not_ge (neckLog_nonpos hK hK' hε hεK ?_)⟩
  linarith [sq_nonneg p.2.1.arg, sq_nonneg (-p.2.2).arg]

private theorem neckShift_nonneg : 0 ≤ neckShift ε K p := by
  by_cases h : neckShift ε K p = 0
  · exact h.ge
  · obtain ⟨h1, h2⟩ := sq_lt_of_neckShift_ne hK hK' hε hεK h
    have h3 : Real.log (1 - (ε * p.1) ^ 2) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith [sq_nonneg (ε * p.1)])
    exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)

private theorem contDiffAt_neckBump (hp : p.2.1 ≠ 0) : ContDiffAt ℝ ∞ (neckBump ε K) p := by
  have key (h : ∀ᶠ q in 𝓝 p, neckLog ε K q ≤ 0) : ContDiffAt ℝ ∞ (neckBump ε K) p :=
    (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h.mono fun q hq => by simp [neckBump, neckShift_eq_zero hq])
  have hc1 : ContinuousAt (fun q : ℝ × (ℂ × ℂ) => q.2.1) p := by fun_prop
  have hc2 : ContinuousAt (fun q : ℝ × (ℂ × ℂ) => -q.2.2) p := by fun_prop
  rcases mem_slitPlane_or hp with h1 | h1
  swap
  · refine key ((hc1.eventually h1).mono fun q hq => neckLog_nonpos hK hK' hε hεK ?_)
    linarith [sq_nonneg (ε * q.1), sq_nonneg (-q.2.2).arg]
  by_cases hz : p.2.2 = 0
  · have h2 : ∀ᶠ q : ℝ × (ℂ × ℂ) in 𝓝 p, 4 * ‖q.2.2‖ ^ 2 - 1 < 0 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [hz])
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h2.mono fun q hq => by
      simp [neckBump, Real.smoothTransition.zero_of_nonpos hq.le])
  rcases mem_slitPlane_or (neg_ne_zero.2 hz) with h2 | h2
  swap
  · refine key ((hc2.eventually h2).mono fun q hq => neckLog_nonpos hK hK' hε hεK ?_)
    linarith [sq_nonneg (ε * q.1), sq_nonneg q.2.1.arg]
  by_cases h3 : 1 / 4 < (ε * p.1) ^ 2
  · have h4 : ∀ᶠ q : ℝ × (ℂ × ℂ) in 𝓝 p, 1 / 4 < (ε * q.1) ^ 2 :=
      continuousAt_const.eventually_lt (by fun_prop) h3
    refine key (h4.mono fun q hq => neckLog_nonpos hK hK' hε hεK ?_)
    linarith [sq_nonneg q.2.1.arg, sq_nonneg (-q.2.2).arg]
  have ht : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (ε * q.1) ^ 2) p := by fun_prop
  have hz2 : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => q.2.2) p := by fun_prop
  have ha : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => q.2.1.arg) p :=
    (Manifold.contDiffAt_arg h1).comp p (contDiff_fst.comp contDiff_snd).contDiffAt
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => (-q.2.2).arg) p :=
    ContDiffAt.comp (g := Complex.arg) p (Manifold.contDiffAt_arg h2) hz2.neg
  have hw : ContDiffAt ℝ ∞ (neckLog ε K) p :=
    contDiffAt_const.add ((contDiffAt_const.sub ((ht.add (ha.pow 2)).add (hb.pow 2))).div_const _)
  have hl : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => Real.log (1 - (ε * q.1) ^ 2)) p :=
    (contDiffAt_const.sub ht).log (by linarith)
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × (ℂ × ℂ) => 4 * ‖q.2.2‖ ^ 2 - 1) p :=
    (contDiffAt_const.mul (hz2.norm_sq ℝ)).sub contDiffAt_const
  exact (Real.smoothTransition.contDiffAt.comp p hn).mul
    ((Real.smoothTransition.contDiffAt.comp p (contDiffAt_const.mul hw)).mul
      (hw.sub (hl.div_const 2)))

private theorem neckBump_eq (h : 3 / 4 ≤ (ε * p.1) ^ 2 + ‖p.2.2‖ ^ 2) :
    neckBump ε K p = neckShift ε K p := by
  by_cases h1 : neckShift ε K p = 0
  · simp [neckBump, h1]
  · have h2 := (sq_lt_of_neckShift_ne hK hK' hε hεK h1).2
    rw [neckBump, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

private theorem neckBump_nonneg : 0 ≤ neckBump ε K p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (neckShift_nonneg hK hK' hε hεK)

private theorem contMDiff_neckBump : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × (Circle × ℂ) => neckBump ε K (p.1, ((p.2.1 : ℂ), p.2.2)) := fun p =>
  (contDiffAt_neckBump hK hK' hε hεK (p := (p.1, ((p.2.1 : ℂ), p.2.2)))
    p.2.1.coe_ne_zero).contMDiffAt.comp p
      (contMDiff_fst.prodMk_space ((Manifold.contMDiff_circle_coe.comp
        (contMDiff_fst.comp contMDiff_snd)).prodMk_space (contMDiff_snd.comp contMDiff_snd)) p)

end

private theorem mfderiv_ne_zero_of_curve {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : M → ℝ} {γ : ℝ → M} {s d : ℝ} (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F (γ s))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s) (h : HasDerivAt (F ∘ γ) d s) (hd : d ≠ 0) :
    mfderiv I 𝓘(ℝ, ℝ) F (γ s) ≠ 0 := fun h0 => by
  have h1 := mfderiv_comp s hF hγ
  rw [h0, mfderiv_eq_fderiv] at h1
  have h2 := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h1
  have h3 : fderiv ℝ (F ∘ γ) s 1 = d := by rw [fderiv_apply_one_eq_deriv, h.deriv]
  exact hd (h3.symm.trans h2)

/-- The plane coordinate on the sphere. -/
private def planePart (n : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨n 1, n 2⟩

private theorem sq_add_sq (n : EuclideanSpace ℝ (Fin 3)) :
    n 0 ^ 2 + ‖planePart n‖ ^ 2 = ‖n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp [planePart]
  ring

/-- The neck. -/
private def neckMap (ε K : ℝ) (u : Circle × S2) : ℝ × (Circle × ℂ) :=
  (u.2.1 0 / ε, (u.1, Real.exp (neckBump ε K (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1))) *
    planePart u.2.1))

/-- A map which takes the neck to the round one. -/
private def neckRound (ε K : ℝ) (p : ℝ × (Circle × ℂ)) : Circle × EuclideanSpace ℝ (Fin 3) :=
  (p.2.1, !₂[ε * p.1, Real.exp (-neckBump ε K (p.1, ((p.2.1 : ℂ), p.2.2))) * p.2.2.re,
    Real.exp (-neckBump ε K (p.1, ((p.2.1 : ℂ), p.2.2))) * p.2.2.im])

private theorem planePart_neckRound {ε K : ℝ} (p : ℝ × (Circle × ℂ)) :
    planePart (neckRound ε K p).2 =
      Real.exp (-neckBump ε K (p.1, ((p.2.1 : ℂ), p.2.2))) * p.2.2 :=
  Complex.ext (by simp [planePart, neckRound, -Complex.ofReal_exp])
    (by simp [planePart, neckRound, -Complex.ofReal_exp])

/-- The equation of the neck. -/
private def neckEquation (ε K : ℝ) (p : ℝ × (Circle × ℂ)) : ℝ :=
  ‖(neckRound ε K p).2‖ ^ 2 - 1

private theorem neckEquation_apply {ε K t : ℝ} {v : Circle} {z : ℂ} : neckEquation ε K (t, (v, z)) =
    (ε * t) ^ 2 + (Real.exp (-neckBump ε K (t, ((v : ℂ), z))) * ‖z‖) ^ 2 - 1 := by
  rw [neckEquation, ← sq_add_sq, planePart_neckRound, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp]
  rfl

section

variable {ε K : ℝ} (hK : 0 < K) (hK' : K ≤ 1) (hε : 0 < ε) (hεK : ε ≤ K / 64)

include hK hK' hε hεK

private theorem neckBump_neckMap (u : Circle × S2) :
    neckBump ε K (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1)) =
      neckShift ε K (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1)) ∧
    neckBump ε K ((neckMap ε K u).1, (((neckMap ε K u).2.1 : ℂ), (neckMap ε K u).2.2)) =
      neckShift ε K (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1)) := by
  have h1 : (ε * (u.2.1 0 / ε)) ^ 2 + ‖planePart u.2.1‖ ^ 2 = 1 := by
    rw [mul_div_cancel₀ _ hε.ne', sq_add_sq, norm_eq_of_mem_sphere, one_pow]
  refine ⟨neckBump_eq hK hK' hε hεK (by simp only; linarith), ?_⟩
  rw [neckBump_eq hK hK' hε hεK]
  · exact neckShift_smul (Real.exp_pos _)
  · simp only [neckMap, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have h2 := Real.one_le_exp (neckBump_nonneg hK hK' hε hεK
      (p := (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1))))
    linarith [pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_left (norm_nonneg (planePart u.2.1)) h2) 2]

/-- The neck becomes the round one. -/
private theorem neckRound_neckMap (u : Circle × S2) :
    neckRound ε K (neckMap ε K u) = (u.1, u.2.1) := by
  obtain ⟨h1, h2⟩ := neckBump_neckMap hK hK' hε hεK u
  rw [neckRound, h2, ← h1]
  refine Prod.ext rfl (PiLp.ext fun i => ?_)
  fin_cases i
  · exact mul_div_cancel₀ _ hε.ne'
  · simp [neckMap, planePart, ← mul_assoc, ← Real.exp_add, -Complex.ofReal_exp]
  · simp [neckMap, planePart, ← mul_assoc, ← Real.exp_add, -Complex.ofReal_exp]

private theorem contMDiff_neckRound : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (neckRound ε K) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) =>
      !₂[ε * q.2.1, Real.exp (-q.1) * q.2.2.re, Real.exp (-q.1) * q.2.2.im] := by
    have hre : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.re :=
      Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    have him : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => q.2.2.im :=
      Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul (contDiff_fst.comp contDiff_snd)
    · exact contDiff_fst.neg.exp.mul hre
    · exact contDiff_fst.neg.exp.mul him
  exact (contMDiff_fst.comp contMDiff_snd).prodMk (h1.contMDiff.comp
    ((contMDiff_neckBump hK hK' hε hεK).prodMk_space
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))))

private theorem contMDiff_neckEquation : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    𝓘(ℝ, ℝ) ∞ (neckEquation ε K) :=
  ((contDiff_id.norm_sq ℝ).sub contDiff_const).contMDiff.comp
    (contMDiff_snd.comp (contMDiff_neckRound hK hK' hε hεK))

private theorem contMDiff_neckMap : ContMDiff ((𝓡 1).prod (𝓡 2))
    (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ (neckMap ε K) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hs : ContMDiff ((𝓡 1).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun u : Circle × S2 => u.2.1 := contMDiff_coe_sphere.comp contMDiff_snd
  have h0 : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => n 0 / ε := by fun_prop
  have h1 : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => (n 1, n 2) := by fun_prop
  have h2 : ContDiff ℝ ∞ planePart := Complex.equivRealProdCLM.symm.contDiff.comp h1
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℂ => Real.exp q.1 * q.2 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst.exp).mul contDiff_snd
  exact (h0.contMDiff.comp hs).prodMk (contMDiff_fst.prodMk (h3.contMDiff.comp
    (((contMDiff_neckBump hK hK' hε hεK).comp ((h0.contMDiff.comp hs).prodMk
      (contMDiff_fst.prodMk (h2.contMDiff.comp hs)))).prodMk_space (h2.contMDiff.comp hs))))

/-- The derivative of the neck is injective. -/
private theorem injective_mfderiv_neckMap (u : Circle × S2) :
    Injective (mfderiv ((𝓡 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (neckMap ε K) u) := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h1 : neckRound ε K ∘ neckMap ε K = Prod.map id Subtype.val :=
    funext fun u => neckRound_neckMap hK hK' hε hεK u
  have h2 := mfderiv_comp u
    ((contMDiff_neckRound hK hK' hε hεK).mdifferentiableAt (by simp))
    ((contMDiff_neckMap hK hK' hε hεK).mdifferentiableAt (by simp))
  rw [h1, mfderiv_prodMap mdifferentiableAt_id
    ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero), mfderiv_id] at h2
  have h3 := injective_mvfderiv_subtypeVal_sphere (n := 2) u.2
  refine Injective.of_comp (f := mfderiv ((𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))))
    ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (neckRound ε K) (neckMap ε K u)) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h2]
  exact injective_id.prodMap h3

/-- On the neck the shift is not cut off. -/
private theorem neckBump_eq_of_eq_zero {t : ℝ} {v z : ℂ}
    (h : (ε * t) ^ 2 + (Real.exp (-neckBump ε K (t, (v, z))) * ‖z‖) ^ 2 - 1 = 0) :
    neckBump ε K (t, (v, z)) = neckShift ε K (t, (v, z)) ∧ 1 ≤ (ε * t) ^ 2 + ‖z‖ ^ 2 := by
  have h1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (neckBump_nonneg hK hK' hε hεK (p := (t, (v, z)))))
  have h2 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg z) h1) 2
  exact ⟨neckBump_eq hK hK' hε hεK (by simp only; linarith), by linarith⟩

/-- The derivative of the equation does not vanish on the neck. -/
private theorem mfderiv_neckEquation_ne_zero {p : ℝ × (Circle × ℂ)} (hp : neckEquation ε K p = 0) :
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ) (neckEquation ε K) p ≠ 0 := by
  obtain ⟨t, v, z⟩ := p
  have hF := (contMDiff_neckEquation hK hK' hε hεK).mdifferentiableAt (x := (t, (v, z))) (by simp)
  rw [neckEquation_apply] at hp
  obtain ⟨h1, h2⟩ := neckBump_eq_of_eq_zero hK hK' hε hεK hp
  by_cases h : (ε * t) ^ 2 < 1 / 2
  · let γ : ℝ → ℝ × (Circle × ℂ) := fun s => (t, (v, (s : ℂ) * z))
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 1 γ :=
      contMDiff_const.prodMk (contMDiff_const.prodMk
        (Complex.ofRealCLM.contDiff.mul contDiff_const).contMDiff)
    have h3 : γ 1 = (t, (v, z)) := by simp [γ]
    rw [← h3] at hF ⊢
    refine mfderiv_ne_zero_of_curve hF (hγ.mdifferentiableAt one_ne_zero)
      (d := 2 * (1 - (ε * t) ^ 2)) ?_ (by linarith)
    have h4 : ∀ᶠ s : ℝ in 𝓝 1, 3 / 4 < (ε * t) ^ 2 + ‖(s : ℂ) * z‖ ^ 2 :=
      continuousAt_const.eventually_lt (by fun_prop)
        (by rw [Complex.ofReal_one, one_mul]; linarith)
    have h5 : HasDerivAt (fun s : ℝ => (ε * t) ^ 2 + s ^ 2 * (1 - (ε * t) ^ 2) - 1)
        (2 * (1 - (ε * t) ^ 2)) 1 := by
      simpa using (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (1 - (ε * t) ^ 2)).const_add
        ((ε * t) ^ 2)).sub_const 1
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [h4, eventually_gt_nhds one_pos] with s hs hs0
    have h6 := neckBump_eq hK hK' hε hεK (p := (t, ((v : ℂ), (s : ℂ) * z))) hs.le
    rw [neckShift_smul hs0, ← h1] at h6
    simp only [comp_apply, neckEquation_apply, γ, h6, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs] at hp ⊢
    linear_combination s ^ 2 * hp
  · let γ : ℝ → ℝ × (Circle × ℂ) := fun s => (s * t, (v, z))
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 1 γ :=
      (contDiff_id.mul contDiff_const).contMDiff.prodMk contMDiff_const
    have h3 : γ 1 = (t, (v, z)) := by simp [γ]
    rw [← h3] at hF ⊢
    refine mfderiv_ne_zero_of_curve hF (hγ.mdifferentiableAt one_ne_zero)
      (d := 2 * (ε * t) ^ 2) ?_ (by linarith)
    have h4 : ∀ᶠ s : ℝ in 𝓝 1, 1 / 4 < (ε * (s * t)) ^ 2 :=
      continuousAt_const.eventually_lt (by fun_prop) (by rw [one_mul]; linarith)
    have h5 : HasDerivAt (fun s : ℝ => s ^ 2 * (ε * t) ^ 2 + ‖z‖ ^ 2 - 1)
        (2 * (ε * t) ^ 2) 1 := by
      simpa using (((hasDerivAt_pow 2 (1 : ℝ)).mul_const ((ε * t) ^ 2)).add_const
        (‖z‖ ^ 2)).sub_const 1
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [h4] with s hs
    have h6 : neckBump ε K (s * t, ((v : ℂ), z)) = 0 := by
      rw [neckBump, neckShift_eq_zero (neckLog_nonpos hK hK' hε hεK ?_), mul_zero]
      linarith [sq_nonneg (v : ℂ).arg, sq_nonneg (-z).arg]
    simp only [comp_apply, neckEquation_apply, γ, h6, neg_zero, Real.exp_zero, one_mul]
    ring

/-- The neck is the zero set of its equation. -/
private theorem preimage_neckEquation : neckEquation ε K ⁻¹' {0} = range (neckMap ε K) := by
  ext p
  constructor
  · obtain ⟨t, v, z⟩ := p
    intro hp
    have h0 : ‖(neckRound ε K (t, (v, z))).2‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 hp)
    refine ⟨(v, ⟨_, mem_sphere_zero_iff_norm.2 h0⟩), ?_⟩
    have h2 := planePart_neckRound (ε := ε) (K := K) (t, (v, z))
    have h4 := (neckBump_neckMap hK hK' hε hεK (v, ⟨_, mem_sphere_zero_iff_norm.2 h0⟩)).1
    have h5 : (neckRound ε K (t, (v, z))).2 0 / ε = t := mul_div_cancel_left₀ _ hε.ne'
    rw [mem_preimage, mem_singleton_iff, neckEquation_apply] at hp
    simp only [h5, h2, neckShift_smul (Real.exp_pos _),
      ← (neckBump_eq_of_eq_zero hK hK' hε hεK hp).1] at h4
    simp only [neckMap, h5, h2, h4]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  · rintro ⟨u, rfl⟩
    simp [neckEquation, neckRound_neckMap hK hK' hε hεK]

/-- The neck in coordinates near the ball. -/
private theorem neckMap_eq_tonguePoint {u : Circle × S2} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNeckPoint ε x u) (hx : ‖x‖ ≤ 5) :
    neckMap ε K u = (x 0, tonguePoint ε !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2]) := by
  obtain ⟨h4, h5⟩ := h.arg_eq fun i => by
    rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
    nlinarith [norm_nonneg (x i), (PiLp.norm_apply_le x i).trans hx, Real.two_le_pi]
  obtain ⟨h1, h2, r, hr, h3⟩ := h
  have h6 : u.2.1 0 / ε = x 0 := by rw [h2, mul_div_cancel_left₀ _ hε.ne']
  have h7 : neckLog ε K (u.2.1 0 / ε, ((u.1 : ℂ), planePart u.2.1)) =
      1 / 2 + ε * ((9 - ‖x‖ ^ 2) / K) := by
    rw [neckLog, h4, planePart, h5, h6, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
  have h8 := (neckBump_neckMap hK hK' hε hεK u).1
  have h9 : ‖x‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg x]
  have h10 : -(1 / 4) ≤ ε * ((9 - ‖x‖ ^ 2) / K) := by
    rw [← mul_div_assoc, le_div_iff₀ hK]
    nlinarith
  have h11 : Real.smoothTransition (4 * (1 / 2 + ε * ((9 - ‖x‖ ^ 2) / K))) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h12 : Real.log (1 - (ε * (u.2.1 0 / ε)) ^ 2) / 2 = Real.log r := by
    have h := sq_add_sq u.2.1
    rw [norm_eq_of_mem_sphere, planePart, h3, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs,
      one_pow] at h
    rw [mul_div_cancel₀ _ hε.ne', ← eq_sub_of_add_eq' h, Real.log_pow]
    ring
  rw [neckShift, h7, h11, one_mul, h12] at h8
  refine Prod.ext h6 (Prod.ext h1 ?_)
  simp only [neckMap, tonguePoint, h8]
  rw [planePart, h3, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hr, mul_neg,
    ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel_right₀ hr.ne', Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The inside of the neck. -/
private theorem inside_neckEquation {p : ℝ × (Circle × ℂ)} (hp : neckEquation ε K p ≤ 0) :
    |p.1| ≤ 1 / ε ∧ (‖p.2.2‖ ≤ 1 ∨ ∃ (x : EuclideanSpace ℝ (Fin 3)) (y : ℝ),
      p = (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∧ -1 ≤ 2 * ε * y ∧ K * y ≤ 9 - ‖x‖ ^ 2) := by
  obtain ⟨t, v, z⟩ := p
  rw [neckEquation_apply] at hp
  have h1 : |ε * t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg (Real.exp (-neckBump ε K (t, ((v : ℂ), z))) * ‖z‖)]
  refine ⟨by rwa [le_div_iff₀' hε, ← abs_of_pos hε, ← abs_mul], ?_⟩
  refine (le_or_gt ‖z‖ 1).imp id fun hz => ?_
  have h2 := neckBump_eq hK hK' hε hεK (p := (t, ((v : ℂ), z)))
    (by simp only; nlinarith [sq_nonneg (ε * t)])
  have h3 : neckShift ε K (t, ((v : ℂ), z)) ≠ 0 := fun h => by
    rw [h2, h, neg_zero, Real.exp_zero, one_mul] at hp
    nlinarith [sq_nonneg (ε * t)]
  obtain ⟨h4, h5⟩ := sq_lt_of_neckShift_ne hK hK' hε hεK h3
  have h6 : Real.log ‖z‖ ≤ neckLog ε K (t, ((v : ℂ), z)) := by
    have h7 := Real.log_le_log (by positivity) (le_sub_iff_add_le'.2 (sub_nonpos.1 hp))
    have h8 : Real.log (1 - (ε * t) ^ 2) ≤ 0 :=
      Real.log_nonpos (by simp only at h5; linarith) (by linarith [sq_nonneg (ε * t)])
    rw [Real.log_pow, Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp, h2,
      neckShift, Nat.cast_ofNat] at h7
    have h9 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one
      (4 * neckLog ε K (t, ((v : ℂ), z)))))
      (by linarith : 0 ≤ neckLog ε K (t, ((v : ℂ), z)) - Real.log (1 - (ε * t) ^ 2) / 2)
    linarith
  refine ⟨!₂[t, (v : ℂ).arg / ε, (-z).arg / ε], (Real.log ‖z‖ - 1 / 2) / ε, ?_, ?_, ?_⟩
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [tonguePoint, mul_div_cancel₀ _ hε.ne']
    · have h7 : Complex.log (-z) = 1 / 2 + ε * (((Real.log ‖z‖ - 1 / 2) / ε : ℝ) +
          ((-z).arg / ε : ℝ) * Complex.I) := by
        have := Complex.ofReal_ne_zero.2 hε.ne'
        rw [Complex.log, norm_neg]
        push_cast
        field_simp
        ring
      have h8 : -z ≠ 0 := neg_ne_zero.2 (norm_pos_iff.1 (one_pos.trans hz))
      change z = -Complex.exp (1 / 2 + ε * (((Real.log ‖z‖ - 1 / 2) / ε : ℝ) +
        ((-z).arg / ε : ℝ) * Complex.I))
      rw [← h7, Complex.exp_log h8, neg_neg]
  · have h7 := Real.log_pos hz
    field_simp
    linarith
  · have h7 : (Real.log ‖z‖ - 1 / 2) * (ε * K) ≤
        9 * ε ^ 2 - ((ε * t) ^ 2 + (v : ℂ).arg ^ 2 + (-z).arg ^ 2) :=
      (le_div_iff₀ (by positivity)).1 (sub_le_iff_le_add'.2 h6)
    calc K * ((Real.log ‖z‖ - 1 / 2) / ε)
      _ = (Real.log ‖z‖ - 1 / 2) * (ε * K) / ε ^ 2 := by field_simp
      _ ≤ (9 * ε ^ 2 - ((ε * t) ^ 2 + (v : ℂ).arg ^ 2 + (-z).arg ^ 2)) / ε ^ 2 := by gcongr
      _ = 9 - (t ^ 2 + ((v : ℂ).arg / ε) ^ 2 + ((-z).arg / ε) ^ 2) := by field_simp
      _ = _ := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

private theorem neckEquation_le (t : ℝ) (v : Circle) (z : ℂ) :
    neckEquation ε K (t, (v, z)) ≤ (ε * t) ^ 2 + ‖z‖ ^ 2 - 1 := by
  rw [neckEquation_apply]
  have h1 := Real.exp_le_one_iff.2
    (neg_nonpos.2 (neckBump_nonneg hK hK' hε hεK (p := (t, ((v : ℂ), z)))))
  linarith [pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg z) h1) 2]

/-- The inside is largest at the time zero. -/
private theorem neckEquation_zero_nonpos {t : ℝ} {x : Circle × ℂ}
    (h : neckEquation ε K (t, x) ≤ 0) : neckEquation ε K (0, x) ≤ 0 := by
  obtain ⟨v, z⟩ := x
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have h1 := neckEquation_le hK hK' hε hεK 0 v z
    rw [mul_zero] at h1
    linarith [pow_le_one₀ (norm_nonneg z) hz (n := 2)]
  have hz2 := one_lt_pow₀ hz two_ne_zero
  have h1 (s : ℝ) := neckBump_eq hK hK' hε hεK (p := (s, ((v : ℂ), z)))
    (by simp only; linarith [sq_nonneg (ε * s)])
  rw [neckEquation_apply, h1] at h ⊢
  have h2 : neckShift ε K (t, ((v : ℂ), z)) ≠ 0 := fun h2 => by
    rw [h2, neg_zero, Real.exp_zero, one_mul] at h
    linarith [sq_nonneg (ε * t)]
  obtain ⟨h3, h4⟩ := sq_lt_of_neckShift_ne hK hK' hε hεK h2
  have h5 : Real.log (1 - (ε * t) ^ 2) ≤ 0 :=
    Real.log_nonpos (by simp only at h4; linarith) (by linarith [sq_nonneg (ε * t)])
  have h6 := Real.log_le_log (by positivity) (le_sub_iff_add_le'.2 (sub_nonpos.1 h))
  rw [Real.log_pow, Real.log_mul (Real.exp_ne_zero _) (by linarith), Real.log_exp, neckShift,
    Nat.cast_ofNat] at h6
  have h7 : neckLog ε K (t, ((v : ℂ), z)) ≤ neckLog ε K (0, ((v : ℂ), z)) := by
    have h7 : neckLog ε K (0, ((v : ℂ), z)) - neckLog ε K (t, ((v : ℂ), z)) =
        (ε * t) ^ 2 / (ε * K) := by
      simp only [neckLog]
      ring
    exact sub_nonneg.1 (h7 ▸ by positivity)
  have h8 : Real.log ‖z‖ ≤ neckShift ε K (0, ((v : ℂ), z)) := by
    have h8 := mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one
      (4 * neckLog ε K (t, ((v : ℂ), z))))) (neg_nonneg.2 h5)
    have h9 := mul_le_mul (Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h7
      (by norm_num : (0 : ℝ) ≤ 4))) h7 h3.le (Real.smoothTransition.nonneg _)
    rw [neckShift, mul_zero, zero_pow two_ne_zero, sub_zero, Real.log_one, zero_div, sub_zero]
    linarith
  have h9 : Real.exp (-neckShift ε K (0, ((v : ℂ), z))) * ‖z‖ ≤ 1 := by
    have h9 := Real.exp_le_one_iff.2 (sub_nonpos.2 h8)
    rwa [sub_eq_neg_add, Real.exp_add, Real.exp_log (by linarith)] at h9
  rw [mul_zero]
  linarith [pow_le_one₀ (by positivity) h9 (n := 2)]

/-- The equation in the tongue. -/
private theorem neckEquation_tonguePoint {x : EuclideanSpace ℝ (Fin 3)} {y : ℝ} (hx : ‖x‖ ≤ 5)
    (h : 1 ≤ (ε * x 0) ^ 2 + ‖(tonguePoint ε !₂[x 1, y, x 2]).2‖ ^ 2) :
    neckEquation ε K (x 0, tonguePoint ε !₂[x 1, y, x 2]) =
      (1 - (ε * x 0) ^ 2) * (Real.exp (2 * (ε * (y - (9 - ‖x‖ ^ 2) / K))) - 1) := by
  have hεx (i : Fin 3) : |ε * x i| < 1 := by
    rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
    nlinarith [norm_nonneg (x i), (PiLp.norm_apply_le x i).trans hx]
  have hpi := Real.two_le_pi
  have h0 := abs_lt.1 (hεx 0)
  have h1 := abs_lt.1 (hεx 1)
  have h2 := abs_lt.1 (hεx 2)
  set v : Circle := Circle.exp (ε * x 1) with hv
  set w : ℂ := 1 / 2 + ε * (y + x 2 * Complex.I) with hw
  have hwi : w.im = ε * x 2 := by simp [hw]
  have hwr : w.re = 1 / 2 + ε * y := by simp [hw]
  have h3 : (v : ℂ).arg = ε * x 1 := Circle.arg_exp (by linarith) (by linarith)
  have h4 : (- -Complex.exp w).arg = ε * x 2 := by
    rw [neg_neg, ← Complex.log_im, Complex.log_exp (by linarith) (by linarith), hwi]
  change 1 ≤ (ε * x 0) ^ 2 + ‖-Complex.exp w‖ ^ 2 at h
  change neckEquation ε K (x 0, (v, -Complex.exp w)) = _
  have h6 := neckBump_eq hK hK' hε hεK (p := (x 0, ((v : ℂ), -Complex.exp w))) (by linarith)
  have h7 : neckLog ε K (x 0, ((v : ℂ), -Complex.exp w)) = 1 / 2 + ε * ((9 - ‖x‖ ^ 2) / K) := by
    rw [neckLog, h3, h4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    field_simp
  have hx2 : ‖x‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg x]
  have h8 : -(1 / 4) ≤ ε * ((9 - ‖x‖ ^ 2) / K) := by
    rw [← mul_div_assoc, le_div_iff₀ hK]
    nlinarith
  have h9 : 0 < 1 - (ε * x 0) ^ 2 := by nlinarith
  rw [neckShift, Real.smoothTransition.one_of_one_le (by linarith), one_mul, h7] at h6
  have h11 (a : ℝ) : Real.exp (-(1 / 2 + a - Real.log (1 - (ε * x 0) ^ 2) / 2) +
      (1 / 2 + ε * y)) ^ 2 = (1 - (ε * x 0) ^ 2) * Real.exp (2 * (ε * y - a)) := by
    rw [← Real.exp_log h9, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_log h9]
    congr 1
    push_cast
    ring
  rw [neckEquation_apply, h6, norm_neg, Complex.norm_exp, hwr, ← Real.exp_add, h11, mul_sub ε]
  ring

/-- A part of the tongue lies inside. -/
private theorem neckEquation_tonguePoint_neg {x : EuclideanSpace ℝ (Fin 3)} {y : ℝ} (hx : ‖x‖ ≤ 3)
    (hy : K * y < 9 - ‖x‖ ^ 2) : neckEquation ε K (x 0, tonguePoint ε !₂[x 1, y, x 2]) < 0 := by
  rcases lt_or_ge ((ε * x 0) ^ 2 + ‖(tonguePoint ε !₂[x 1, y, x 2]).2‖ ^ 2) 1 with h | h
  · linarith [neckEquation_le hK hK' hε hεK (x 0) (tonguePoint ε !₂[x 1, y, x 2]).1
      (tonguePoint ε !₂[x 1, y, x 2]).2]
  have h1 : |ε * x 0| < 1 := by
    rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
    nlinarith [norm_nonneg (x 0), (PiLp.norm_apply_le x 0).trans hx]
  have h2 : ε * (y - (9 - ‖x‖ ^ 2) / K) < 0 :=
    mul_neg_of_pos_of_neg hε (sub_neg.2 ((lt_div_iff₀' hK).2 hy))
  rw [neckEquation_tonguePoint hK hK' hε hεK (by linarith) h]
  exact mul_neg_of_pos_of_neg (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h1))
    (sub_neg.2 (Real.exp_lt_one_iff.2 (by linarith)))

/-- Near the ball the neck is transverse to the line, but for the time zero. -/
private theorem mul_deriv_neckEquation_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 5)
    (h0 : x 0 ≠ 0) : 0 < x 0 * deriv (fun t => neckEquation ε K
      (t, tonguePoint ε !₂[x 1, (9 - ‖x‖ ^ 2) / K, x 2])) (x 0) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (9 - ‖x‖ ^ 2) / K := ⟨_, rfl⟩
  have hx2 : ‖x‖ ^ 2 < 25 := by nlinarith [norm_nonneg x]
  have hxs (t : ℝ) : ‖!₂[t, x 1, x 2]‖ ^ 2 = t ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]
    rfl
  have hx0 : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]
  have hyε : 0 ≤ 1 / 2 + ε * y := by
    have h1 : -(1 / 4) ≤ ε * ((9 - ‖x‖ ^ 2) / K) := by
      rw [← mul_div_assoc, le_div_iff₀ hK]
      nlinarith
    rw [hy]
    linarith
  have h1 : (fun t => neckEquation ε K (t, tonguePoint ε !₂[x 1, y, x 2])) =ᶠ[𝓝 (x 0)]
      fun t => (1 - (ε * t) ^ 2) *
        (Real.exp (2 * (ε * (y - (9 - (t ^ 2 + (x 1 ^ 2 + x 2 ^ 2))) / K))) - 1) := by
    have h2 : ∀ᶠ t in 𝓝 (x 0), t ^ 2 + (x 1 ^ 2 + x 2 ^ 2) < 25 :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (hx0 ▸ hx2)
    filter_upwards [h2] with t ht
    rw [← hxs] at ht ⊢
    refine neckEquation_tonguePoint hK hK' hε hεK (x := !₂[t, x 1, x 2]) (y := y)
      (le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith))) ?_
    have h3 : ‖(tonguePoint ε !₂[x 1, y, x 2]).2‖ = Real.exp (1 / 2 + ε * y) := by
      rw [← tonguePoint_smul, norm_tonguePoint]
      rfl
    have h4 := one_le_pow₀ (Real.one_le_exp hyε) (n := 2)
    show 1 ≤ (ε * t) ^ 2 + ‖(tonguePoint ε !₂[x 1, y, x 2]).2‖ ^ 2
    rw [h3]
    linarith [sq_nonneg (ε * t)]
  have h2 := ((((((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2 + x 2 ^ 2)).const_sub 9).div_const
    K).const_sub y).const_mul ε).const_mul 2
  have h3 := (((hasDerivAt_id (x 0)).const_mul ε).pow 2).const_sub 1
  have h4 : 0 < 1 - (ε * x 0) ^ 2 := by
    have h5 : |ε * x 0| < 1 := by
      rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
      nlinarith [norm_nonneg (x 0), PiLp.norm_apply_le x 0]
    exact sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 h5)
  rw [← hy, h1.deriv_eq]
  refine lt_of_lt_of_eq ?_ (congrArg (x 0 * ·) (h3.mul (h2.exp.sub_const 1)).deriv).symm
  have h5 : 0 < (1 - (ε * x 0) ^ 2) * (4 * ε * x 0 ^ 2 / K) := by positivity
  simp only [← hx0, ← hy, sub_self, mul_zero, Real.exp_zero, zero_add, one_mul, Pi.pow_apply, id]
  convert h5 using 1
  ring

end

/-- **The neck in coordinates.**  The map `j` embeds the product of the circle with the 2-sphere as
the zeros of `F`.  The height in the sphere is the time, and the angles are kept.  The third
coordinate of the tongue is a quadratic function of the coordinates of the neck near the ball. -/
theorem exists_isNeckMap {K : ℝ} (hK : 0 < K) (hK' : K ≤ 1) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ (j : Circle × S2 → ℝ × (Circle × ℂ)) (F : ℝ × (Circle × ℂ) → ℝ), IsNeckMap K ε j F := by
  refine ⟨K / 64, by positivity, fun ε hε hεK => ⟨neckMap ε K, neckEquation ε K,
    contMDiff_neckMap hK hK' hε hεK, ?_, injective_mfderiv_neckMap hK hK' hε hεK,
    contMDiff_neckEquation hK hK' hε hεK, preimage_neckEquation hK hK' hε hεK, fun u => ?_,
    fun u => ⟨rfl, rfl, _, Real.exp_pos _, rfl, fun hu => ?_⟩,
    fun u x => neckMap_eq_tonguePoint hK hK' hε hεK, fun p => inside_neckEquation hK hK' hε hεK,
    fun _ _ => neckEquation_zero_nonpos hK hK' hε hεK,
    fun p hp => (neckEquation_le hK hK' hε hεK p.1 p.2.1 p.2.2).trans_lt (by linarith),
    fun _ _ => neckEquation_tonguePoint_neg hK hK' hε hεK,
    fun _ => mul_deriv_neckEquation_pos hK hK' hε hεK⟩⟩
  · intro u u' h
    have h1 := congrArg (neckRound ε K) h
    rw [neckRound_neckMap hK hK' hε hεK, neckRound_neckMap hK hK' hε hεK] at h1
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)
  · refine mfderiv_neckEquation_ne_zero hK hK' hε hεK ?_
    have h1 : neckMap ε K u ∈ neckEquation ε K ⁻¹' {0} := by
      rw [preimage_neckEquation hK hK' hε hεK]
      exact mem_range_self u
    exact h1
  · rw [(neckBump_neckMap hK hK' hε hεK u).1, neckShift_eq_zero, Real.exp_zero]
    refine neckLog_nonpos hK hK' hε hεK ?_
    simp only [mul_div_cancel₀ _ hε.ne']
    have h1 := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).2 hu
    rw [sq_abs] at h1
    linarith [sq_nonneg (u.1 : ℂ).arg, sq_nonneg (-planePart u.2.1).arg]

end FurtherProofs.SingularCube

/-
Linking numbers on the band with half a twist.
-/
import Canon.Lemmas.Knot.HalfTwistBand
import Canon.Lemmas.Knot.TwoSidedPushOff
import Canon.Lemmas.Knot.BoundaryPushOff

/-!
# Linking numbers on the band with half a twist

* `Knot.curveLinkingNumber_unknotCurve_halfTwistCurve`: the core has linking number `-1` with
  every curve going twice along it at distance `ε ≤ 1` with half a twist a turn.
* `Knot.curveLinkingNumber_halfTwist_push`: so the two-sided push-off of the core, run twice,
  has linking number `-2` with it.
* `Knot.eventually_curveLinkingNumber_halfTwistKnot`: the boundary knot has linking number `-2`
  with every push-off into the band.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Knot

/-- For `0 < ε ≤ 1` the curve `halfTwistCurve ε u` does not meet the plane unit circle. -/
theorem unknotCurve_ne_halfTwistCurve {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (u s t : ℝ) :
    unknotCurve s ≠ halfTwistCurve ε u t := by
  intro h
  have hr := congrArg axisDist h
  rw [axisDist_halfTwistCurve h0.le h1, axisDist, show unknotCurve s 0 ^ 2 + unknotCurve s 1 ^ 2 = 1
    from Real.cos_sq_add_sin_sq s, Real.sqrt_one] at hr
  have hc : ε * Real.cos (t + u) = 0 := by linarith
  have hz : (0 : ℝ) = ε * Real.sin (t + u) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have := Real.cos_sq_add_sin_sq (t + u)
  have hc' := (mul_eq_zero.1 hc).resolve_left h0.ne'
  have hs' := (mul_eq_zero.1 hz.symm).resolve_left h0.ne'
  rw [hc', hs'] at this
  norm_num at this

/-- The straight-line homotopy from the vertical circle through the centre of the plane unit
circle (`a = 0`) to `halfTwistCurve 1 0` (`a = 1`). -/
def halfTwistHomotopy (a t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + Real.cos t) * (1 - a + a * Real.cos (2 * t)),
    a * (1 + Real.cos t) * Real.sin (2 * t), Real.sin t]

/-- No curve of the homotopy meets the plane unit circle. -/
theorem unknotCurve_ne_halfTwistHomotopy (a s t : ℝ) :
    unknotCurve s ≠ halfTwistHomotopy a t := by
  intro h
  have e0 : Real.cos s = (1 + Real.cos t) * (1 - a + a * Real.cos (2 * t)) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 : Real.sin s = a * (1 + Real.cos t) * Real.sin (2 * t) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 : (0 : ℝ) = Real.sin t := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  rw [Real.cos_two_mul', ← e2] at e0
  rw [Real.sin_two_mul, ← e2] at e1
  have hc := Real.cos_sq_add_sin_sq t
  rw [← e2] at hc
  have hs := Real.cos_sq_add_sin_sq s
  rw [e0, e1] at hs
  have h3 : (1 + Real.cos t) ^ 2 = 1 := by
    have : Real.cos t ^ 2 = 1 := by linarith
    rw [this] at hs
    linear_combination hs
  have h4 : Real.cos t = -1 / 2 := by
    linear_combination (h3 - hc) / 2
  rw [h4] at hc
  norm_num at hc

/-- The core has linking integral `-4π` with the curves `halfTwistCurve ε u`, `0 < ε ≤ 1`. -/
theorem linkingIntegral_unknotCurve_halfTwistCurve {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (u : ℝ) :
    linkingIntegral unknotCurve (halfTwistCurve ε u) = -(4 * Real.pi) := by
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => unknotCurve p.2 :=
    (contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out
  have hσ : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hσ' : ∀ r : ℝ, Real.smoothTransition r ∈ Set.Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun r t => halfTwistCurve (ε + Real.smoothTransition r * (1 - ε))
      ((1 - Real.smoothTransition r) * u) t) hu
    (contDiff_halfTwistCurve (contDiff_const.add (hσ.mul contDiff_const))
      ((contDiff_const.sub hσ).mul contDiff_const) contDiff_snd)
    (fun _ => periodic_unknotCurve) (fun r => periodic_halfTwistCurve _ _)
    (fun r s t => unknotCurve_ne_halfTwistCurve (by nlinarith [(hσ' r).1, (hσ' r).2])
      (by nlinarith [(hσ' r).1, (hσ' r).2]) _ s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel, sub_zero, sub_self] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun a t => halfTwistHomotopy a t) hu (by
      have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
      have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => 2 * p.2 := contDiff_const.mul contDiff_snd
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · exact (contDiff_const.add hc).mul ((contDiff_const.sub contDiff_fst).add
          (contDiff_fst.mul (Real.contDiff_cos.comp h2)))
      · exact (contDiff_fst.mul (contDiff_const.add hc)).mul (Real.contDiff_sin.comp h2)
      · exact Real.contDiff_sin.comp contDiff_snd)
    (fun _ => periodic_unknotCurve)
    (fun a t => by
      have e : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
      simp [halfTwistHomotopy, e])
    (fun a s t => unknotCurve_ne_halfTwistHomotopy a s t) 1 0
  have e1 : (fun t => halfTwistHomotopy 1 t) = halfTwistCurve 1 0 := by
    funext t
    simp [halfTwistHomotopy, halfTwistCurve]
  have e0 : (fun t => halfTwistHomotopy 0 t) = xzCircle 1 := by
    funext t
    simp [halfTwistHomotopy, xzCircle]
  rw [e1, e0] at k2
  rw [k1, k2]
  have k3 := linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)
  rwa [hopfCurve_zero, hopfCurve_one] at k3

/-- The core has linking number `-1` with the curves `halfTwistCurve ε u`, `0 < ε ≤ 1`. -/
theorem curveLinkingNumber_unknotCurve_halfTwistCurve {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (u : ℝ) :
    curveLinkingNumber unknotCurve (halfTwistCurve ε u) = -1 :=
  Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
    (by rw [linkingIntegral_unknotCurve_halfTwistCurve h0 h1]; push_cast; ring)

/-- The two curves that run twice along the core of the band at distance `ε` along its normal
field have linking numbers with the core that add up to `-2`. -/
theorem curveLinkingNumber_halfTwist_push {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    curveLinkingNumber unknotCurve (fun t => unknotCurve (2 * t) + ε • halfTwistNormal (2 * t)) +
      curveLinkingNumber unknotCurve
        (fun t => unknotCurve (2 * t) - ε • halfTwistNormal (2 * t)) = -2 := by
  have e1 : (fun t => unknotCurve (2 * t) + ε • halfTwistNormal (2 * t)) =
      halfTwistCurve ε (Real.pi / 2) := by
    funext t
    ext j
    fin_cases j <;>
      simp [halfTwistCurve, halfTwistNormal, unknotCurve, Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two] <;> ring
  have e2 : (fun t => unknotCurve (2 * t) - ε • halfTwistNormal (2 * t)) =
      halfTwistCurve ε (-(Real.pi / 2)) := by
    funext t
    have hc : Real.cos (t + -(Real.pi / 2)) = Real.sin t := by
      rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    have hs : Real.sin (t + -(Real.pi / 2)) = -Real.cos t := by
      rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two]
    ext j
    fin_cases j <;> simp [halfTwistCurve, halfTwistNormal, unknotCurve, hc, hs] <;> ring
  rw [e1, e2, curveLinkingNumber_unknotCurve_halfTwistCurve h0 h1,
    curveLinkingNumber_unknotCurve_halfTwistCurve h0 h1]
  norm_num

/-- The field along the boundary knot of the band pointing straight at the core. -/
def halfTwistInward (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(Real.cos t * Real.cos (2 * t)), -(Real.cos t * Real.sin (2 * t)), -Real.sin t]

/-- Moving the boundary knot by `ε` along `halfTwistInward` gives the parallel curve at distance
`1/2 - ε` from the core. -/
theorem halfTwistKnot_add_smul_inward (ε : ℝ) (i : Fin 1) (t : ℝ) :
    halfTwistKnot i t + ε • halfTwistInward t = halfTwistCurve (1 / 2 - ε) 0 t := by
  rw [halfTwistKnot_apply]
  ext j
  fin_cases j <;> simp [halfTwistCurve, halfTwistInward] <;> ring

/-- The inward field is smooth. -/
theorem contDiff_halfTwistInward : ContDiff ℝ ∞ halfTwistInward := by
  have h : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact (Real.contDiff_cos.mul (Real.contDiff_cos.comp h)).neg
  · exact (Real.contDiff_cos.mul (Real.contDiff_sin.comp h)).neg
  · exact Real.contDiff_sin.neg

/-- The inward field has period `2π`. -/
theorem periodic_halfTwistInward : Function.Periodic halfTwistInward (2 * Real.pi) := by
  intro t
  have e : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  simp [halfTwistInward, e]

/-- The inward field lies in the positive tangent cone of the band. -/
theorem halfTwistInward_mem (i : Fin 1) (t : ℝ) :
    halfTwistInward t ∈ posTangentConeAt halfTwistBand (halfTwistKnot i t) := by
  refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  rw [halfTwistKnot_add_smul_inward]
  exact halfTwistCurve_mem (by linarith [hε.2]) (by linarith [hε.1]) t

/-- At the boundary knot the differential of `bandEdge` is `1` on the inward field. -/
theorem fderiv_bandEdge_halfTwistInward (i : Fin 1) (t : ℝ) :
    fderiv ℝ bandEdge (halfTwistKnot i t) (halfTwistInward t) = 1 := by
  have hr : axisDist (halfTwistCurve (1 / 2) 0 t) = 1 + 1 / 2 * Real.cos t := by
    simpa using axisDist_halfTwistCurve (ε := 1 / 2) (by norm_num) (by norm_num) 0 t
  have hpos := (halfTwistCurve_mem (s := 1 / 2) (by norm_num) le_rfl t).1
  have hR : (1 + 1 / 2 * Real.cos t) ≠ 0 := by linarith [Real.neg_one_le_cos t]
  rw [halfTwistKnot_apply, fderiv_bandEdge_apply hpos, hr]
  simp only [halfTwistCurve, halfTwistInward, add_zero]
  show 2 * ((1 + 1 / 2 * Real.cos t) * Real.cos (2 * t) * -(Real.cos t * Real.cos (2 * t)) +
      (1 + 1 / 2 * Real.cos t) * Real.sin (2 * t) * -(Real.cos t * Real.sin (2 * t))) /
      (1 + 1 / 2 * Real.cos t) -
    2 * ((1 + 1 / 2 * Real.cos t) * Real.cos (2 * t) * -(Real.cos t * Real.cos (2 * t)) +
      (1 + 1 / 2 * Real.cos t) * Real.sin (2 * t) * -(Real.cos t * Real.sin (2 * t)) +
      1 / 2 * Real.sin t * -Real.sin t) = 1
  have hxy : (1 + 1 / 2 * Real.cos t) * Real.cos (2 * t) * -(Real.cos t * Real.cos (2 * t)) +
      (1 + 1 / 2 * Real.cos t) * Real.sin (2 * t) * -(Real.cos t * Real.sin (2 * t)) =
      -((1 + 1 / 2 * Real.cos t) * Real.cos t) := by
    linear_combination -((1 + 1 / 2 * Real.cos t) * Real.cos t) * Real.cos_sq_add_sin_sq (2 * t)
  have hdiv : 2 * -((1 + 1 / 2 * Real.cos t) * Real.cos t) / (1 + 1 / 2 * Real.cos t) =
      -(2 * Real.cos t) := by
    rw [div_eq_iff hR]; ring
  rw [hxy, hdiv]
  linear_combination Real.cos_sq_add_sin_sq t

/-- The inward field is nowhere a multiple of the velocity of the knot. -/
theorem halfTwistInward_ne_smul (i : Fin 1) (t c : ℝ) :
    halfTwistInward t ≠ c • deriv (halfTwistKnot i) t := by
  intro h
  have h1 := fderiv_bandEdge_halfTwistInward i t
  have hd : fderiv ℝ bandEdge (halfTwistKnot i t) (deriv (halfTwistKnot i) t) = 0 := by
    have hc : ∀ s, bandEdge (halfTwistKnot i s) = 0 := fun s => by
      rw [halfTwistKnot_apply, bandEdge_halfTwistCurve (by norm_num) (by norm_num)]
      norm_num
    have hK : DifferentiableAt ℝ (fun s => halfTwistKnot i s) t :=
      ((contDiff_halfTwistCurve (n := (∞ : WithTop ℕ∞)) (f := fun _ => (1 / 2 : ℝ))
        (g := fun _ => (0 : ℝ)) contDiff_const contDiff_const contDiff_id).differentiable
        (by simp)) t
    have h2 := (differentiableAt_bandEdge
      (halfTwistCurve_mem (s := 1 / 2) (by norm_num) le_rfl t).1).hasFDerivAt.comp_hasDerivAt t
      hK.hasDerivAt
    exact h2.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hc))
  rw [h, map_smul, hd, smul_zero] at h1
  exact zero_ne_one h1

/-- A vector of the positive tangent cone of the band at a point of its boundary knot that is not
a multiple of the velocity of the knot has positive `bandEdge`-derivative. -/
theorem fderiv_bandEdge_pos_of_mem {i : Fin 1} {t : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ posTangentConeAt halfTwistBand (halfTwistKnot i t))
    (hne : ∀ c : ℝ, v ≠ c • deriv (halfTwistKnot i) t) :
    0 < fderiv ℝ bandEdge (halfTwistKnot i t) v := by
  rw [halfTwistKnot_apply] at hv ⊢
  set R : ℝ := 1 + Real.cos t / 2 with hR
  have hR0 : 0 < R := by linarith [Real.neg_one_le_cos t]
  have hmem := halfTwistCurve_mem (s := 1 / 2) (by norm_num) le_rfl t
  set p := halfTwistCurve (1 / 2) 0 t with hp
  have hpos := hmem.1
  have hr : axisDist p = R := by
    have := axisDist_halfTwistCurve (ε := 1 / 2) (by norm_num) (by norm_num) 0 t
    rw [add_zero] at this
    rw [hp, this, hR]
    ring
  have e0 : p 0 = R * Real.cos (2 * t) := by
    show (1 + 1 / 2 * Real.cos (t + 0)) * Real.cos (2 * t) = _
    rw [add_zero, hR]; ring
  have e1 : p 1 = R * Real.sin (2 * t) := by
    show (1 + 1 / 2 * Real.cos (t + 0)) * Real.sin (2 * t) = _
    rw [add_zero, hR]; ring
  have e2 : p 2 = Real.sin t / 2 := by
    show 1 / 2 * Real.sin (t + 0) = _
    rw [add_zero]; ring
  have hE0 : bandEdge p = 0 := by
    rw [hp, bandEdge_halfTwistCurve (by norm_num) (by norm_num)]; norm_num
  refine lt_of_le_of_ne (fderiv_nonneg_of_mem_posTangentConeAt
    (differentiableAt_bandEdge hpos).hasFDerivAt hE0 (fun x hx => hx.2.2.2) hv) fun hzero => ?_
  obtain ⟨D₁, hD₁, h₁⟩ := hasFDerivAt_halfTwistLevel hpos
  obtain ⟨D₂, hD₂, h₂⟩ := hasFDerivAt_halfTwistCoLevel hpos
  have hH := fderiv_eq_zero_of_mem_tangentConeAt
    ((hD₁.const_mul (Real.sin t)).sub (hD₂.const_mul (Real.cos t)))
    (eventually_mem_nhdsWithin.mono fun x hx => by
      simp [hx.2.1, hx.2.2.1, hmem.2.1, hmem.2.2.1])
    (posTangentConeAt_subset_tangentConeAt hv)
  have hdr : fderiv ℝ axisDist p v = Real.cos (2 * t) * v 0 + Real.sin (2 * t) * v 1 := by
    rw [fderiv_axisDist_apply hpos, hr, e0, e1]
    field_simp
  simp only [sub_apply, smul_apply, smul_eq_mul, h₁, h₂,
    hdr, hr, e0, e1, e2] at hH
  rw [fderiv_bandEdge_apply hpos, hr, e0, e1, e2] at hzero
  set a := Real.cos (2 * t) * v 0 + Real.sin (2 * t) * v 1 with ha
  set q := -Real.sin (2 * t) * v 0 + Real.cos (2 * t) * v 1 with hq
  have hC := Real.cos_sq_add_sin_sq (2 * t)
  have hT := Real.cos_sq_add_sin_sq t
  have hv0 : v 0 = Real.cos (2 * t) * a - Real.sin (2 * t) * q := by
    rw [ha, hq]; linear_combination -(v 0) * hC
  have hv1 : v 1 = Real.sin (2 * t) * a + Real.cos (2 * t) * q := by
    rw [ha, hq]; linear_combination -(v 1) * hC
  have hA : Real.cos t * a + Real.sin t * v 2 = 0 := by
    field_simp at hzero
    rw [hR] at hzero
    rw [ha]
    linear_combination hzero
  rw [hv0, hv1, Real.cos_two_mul', Real.sin_two_mul] at hH
  have hB : q / 2 + 2 * R * (Real.sin t * a - Real.cos t * v 2) = 0 := by
    linear_combination -hH + (-(q / 2) * (Real.cos t ^ 2 + Real.sin t ^ 2 + 1) -
      Real.sin t * a * (R - 1 + R) + Real.sin t * Real.cos t * a / 2 +
      R * Real.cos t * v 2) * hT
  refine hne (q / (2 * R)) ?_
  rw [show deriv (halfTwistKnot i) t = _ from (hasDerivAt_halfTwistCurve_half t).deriv, ← hR]
  have hqa : a = -(q * Real.sin t) / (4 * R) := by
    field_simp
    linear_combination 2 * Real.sin t * hB + 4 * R * Real.cos t * hA - 4 * R * a * hT
  have hqz : v 2 = q * Real.cos t / (4 * R) := by
    field_simp
    linear_combination -2 * Real.cos t * hB + 4 * R * Real.sin t * hA - 4 * R * v 2 * hT
  ext j
  fin_cases j
  · show v 0 = q / (2 * R) *
      (-(Real.sin t / 2) * Real.cos (2 * t) - R * (2 * Real.sin (2 * t)))
    rw [hv0, hqa]
    field_simp
    ring
  · show v 1 = q / (2 * R) *
      (-(Real.sin t / 2) * Real.sin (2 * t) + R * (2 * Real.cos (2 * t)))
    rw [hv1, hqa]
    field_simp
    ring
  · show v 2 = q / (2 * R) * (Real.cos t / 2)
    rw [hqz]
    field_simp
    ring

/-- Two parallel curves of the band do not meet. -/
theorem halfTwistCurve_ne {ε ε' : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (h0' : 0 ≤ ε') (h1' : ε' ≤ 1)
    (h : ε ≠ ε') (u u' s t : ℝ) : halfTwistCurve ε u s ≠ halfTwistCurve ε' u' t := fun e => by
  have := congrArg bandEdge e
  rw [bandEdge_halfTwistCurve h0 h1, bandEdge_halfTwistCurve h0' h1'] at this
  exact h (by nlinarith)

/-- The boundary knot of the band has linking number `-2` with the parallel curve at distance
`r < 1/2` from the core. -/
theorem curveLinkingNumber_halfTwistKnot_parallel {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 2) :
    curveLinkingNumber (halfTwistCurve (1 / 2) 0) (halfTwistCurve r 0) = -2 := by
  have hc : ∀ ε : ℝ, ContDiff ℝ 2 (halfTwistCurve ε 0) := fun ε =>
    contDiff_halfTwistCurve contDiff_const contDiff_const contDiff_id
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => halfTwistCurve (1 / 2) 0 s)
    (g₂ := fun u t => halfTwistCurve ((1 - Real.smoothTransition u) * r) 0 t)
    (contDiff_halfTwistCurve contDiff_const contDiff_const contDiff_snd)
    (contDiff_halfTwistCurve ((contDiff_const.sub
      (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_const) contDiff_const
      contDiff_snd)
    (fun _ => periodic_halfTwistCurve _ _) (fun u => periodic_halfTwistCurve _ _)
    (fun u s t => halfTwistCurve_ne (by norm_num) (by norm_num)
      (mul_nonneg (by linarith [(hσ u).2]) h0) (by nlinarith [(hσ u).1, (hσ u).2])
      (by nlinarith [(hσ u).1, (hσ u).2]) _ _ s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul, sub_self,
    zero_mul] at key
  have e : (fun t => halfTwistCurve 0 0 t) = fun t => unknotCurve (2 * t) := by
    funext t
    ext j
    fin_cases j <;> simp [halfTwistCurve, unknotCurve]
  rw [e] at key
  have hcurve : curveLinkingNumber (halfTwistCurve (1 / 2) 0) (halfTwistCurve r 0) =
      curveLinkingNumber (halfTwistCurve (1 / 2) 0) fun t => unknotCurve (2 * t) := by
    unfold curveLinkingNumber
    rw [key]
  have hne : ∀ s t, halfTwistCurve (1 / 2) 0 s ≠ unknotCurve t := fun s t h =>
    unknotCurve_ne_halfTwistCurve (by norm_num) (by norm_num) 0 t s h.symm
  have hu : ContDiff ℝ 1 unknotCurve := contDiff_unknotCurve.of_le (by simp)
  rw [hcurve, curveLinkingNumber_comp_two_mul ((hc _).of_le (by norm_num)) hu
    (periodic_halfTwistCurve _ _) periodic_unknotCurve hne]
  have hsymm : curveLinkingNumber (halfTwistCurve (1 / 2) 0) unknotCurve =
      curveLinkingNumber unknotCurve (halfTwistCurve (1 / 2) 0) := by
    unfold curveLinkingNumber
    rw [linkingIntegral_symm ((hc _).of_le (by norm_num)) hu hne]
  rw [hsymm, curveLinkingNumber_unknotCurve_halfTwistCurve (by norm_num) (by norm_num)]
  norm_num

/-- Every push-off of the boundary knot into the band has linking number `-2` with the knot. -/
theorem eventually_curveLinkingNumber_halfTwistKnot {v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ContDiff ℝ ∞ v) (hp : Function.Periodic v (2 * Real.pi)) (i : Fin 1)
    (hmem : ∀ t, v t ∈ posTangentConeAt halfTwistBand (halfTwistKnot i t))
    (hne : ∀ t, ∀ c : ℝ, v t ≠ c • deriv (halfTwistKnot i) t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber (halfTwistKnot i) (fun t => halfTwistKnot i t + ε • v t) = -2 := by
  have hK : ContDiff ℝ ∞ fun t => halfTwistKnot i t :=
    contDiff_halfTwistCurve (f := fun _ => (1 / 2 : ℝ)) (g := fun _ => (0 : ℝ)) contDiff_const
      contDiff_const contDiff_id
  have h0 : ∀ t, bandEdge (halfTwistKnot i t) = 0 := fun t => by
    rw [halfTwistKnot_apply, bandEdge_halfTwistCurve (by norm_num) (by norm_num)]
    norm_num
  have hU : ∀ t, halfTwistKnot i t ∈ offAxisSet := fun t =>
    (halfTwistCurve_mem (by norm_num) le_rfl t).1
  filter_upwards [eventually_curveLinkingNumber_eq_of_fderiv_pos isOpen_offAxisSet
    contDiffOn_bandEdge hK hK hv contDiff_halfTwistInward
    (periodic_halfTwistCurve _ _) (periodic_halfTwistCurve _ _) hp periodic_halfTwistInward h0 hU
    h0 (fun t => fderiv_bandEdge_pos_of_mem (hmem t) (hne t))
    (fun t => by rw [fderiv_bandEdge_halfTwistInward]; exact one_pos),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε hε'
  rw [hε]
  simp only [halfTwistKnot_add_smul_inward]
  exact curveLinkingNumber_halfTwistKnot_parallel (by linarith [hε'.2]) (by linarith [hε'.1])

end Knot

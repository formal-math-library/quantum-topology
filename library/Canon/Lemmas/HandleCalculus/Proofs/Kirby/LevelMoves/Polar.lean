/-
Coordinates about a circle in space, polar in the plane along the circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Solid
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# Polar coordinates about a circle in space

For coordinates `G` about a circle a point `ζ` of the punctured plane gives the point at the
angle of `ζ` along the circle and at the distance `‖ζ‖` from it, turned by a further angle about
the circle.  These are the coordinates near the new core after a surgery on the circle.

## Main definitions

* `HandleCalculus.polarTube`: these coordinates; `HandleCalculus.polarDomain`: where they hold.
* `HandleCalculus.polarLift`: their smooth angle near a point.

## Main results

* `HandleCalculus.polarTube_eq_imp`, `HandleCalculus.injective_fderiv_polarTube`
* `HandleCalculus.exists_sign_polarTube`: their orientation is constant.
* `HandleCalculus.uncurry_nearArc`, `HandleCalculus.uncurry_farArc`: the arcs of an exchange.
-/

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology
open Canon (IsEmbeddedNear unitPoint tubeNormal nearArc farArc arcBend)
open Canon.Link (frameDet)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Coordinates about a circle, polar in the plane along it. -/
def polarTube (G : ℝ → ℂ → E3) (q : ℝ × ℂ) : E3 :=
  G (q.2.arg / (2 * π)) (‖q.2‖ • unitPoint q.1)

/-- The points of the coordinates within the radius three of the circle, off it. -/
def polarDomain : Set (ℝ × ℂ) := {q | q.2 ≠ 0 ∧ ‖q.2‖ < 3}

/-- The determinant of three vectors is continuous. -/
theorem continuous_frameDet :
    Continuous fun v : E3 × E3 × E3 => frameDet v.1 v.2.1 v.2.2 := by
  have h : ∀ k : Fin 3, Continuous fun v : E3 => v k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have h1 : ∀ k : Fin 3, Continuous fun v : E3 × E3 × E3 => v.1 k := fun k =>
    (h k).comp continuous_fst
  have h2 : ∀ k : Fin 3, Continuous fun v : E3 × E3 × E3 => v.2.1 k := fun k =>
    (h k).comp (continuous_fst.comp continuous_snd)
  have h3 : ∀ k : Fin 3, Continuous fun v : E3 × E3 × E3 => v.2.2 k := fun k =>
    (h k).comp (continuous_snd.comp continuous_snd)
  simp [frameDet, Matrix.det_fin_three]
  fun_prop (disch := assumption)

theorem norm_smul_unitPoint (r t : ℝ) : ‖r • unitPoint t‖ = |r| := by
  rw [norm_smul, Canon.norm_unitPoint, mul_one, Real.norm_eq_abs]

variable {G : ℝ → ℂ → E3}

/-- A map of period one takes angles with the same point of the circle alike. -/
theorem apply_turn_eq {α : Type*} {G : ℝ → ℂ → α} (hG : ∀ x w, G (x + 1) w = G x w) {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) (w : ℂ) : G (a / (2 * π)) w = G (b / (2 * π)) w := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  rw [hk, show (b + k * (2 * π)) / (2 * π) = b / (2 * π) + k * 1 by field_simp]
  exact Function.Periodic.int_mul (f := fun x => G x w) (fun x => hG x w) k _

/-- Near a point of the plane the coordinates go through a smooth angle. -/
def polarLift (z₀ : ℂ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (Cerf.angleNear z₀ q.2 / (2 * π), ‖q.2‖ • unitPoint q.1)

theorem contDiffAt_polarLift {q : ℝ × ℂ} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ (polarLift q.2) q :=
  (((Cerf.contDiffAt_angleNear hq).comp q contDiffAt_snd).div_const _).prodMk
    ((contDiffAt_snd.norm ℝ hq).smul (Canon.contDiff_unitPoint.contDiffAt.comp q contDiffAt_fst))

theorem polarTube_eventuallyEq (hG : ∀ x w, G (x + 1) w = G x w) {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    polarTube G =ᶠ[𝓝 q] uncurry G ∘ polarLift q.2 := by
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with p hp
  exact (apply_turn_eq hG (Cerf.circleExp_angleNear hq hp) _).symm

/-- The coordinates are smooth off the circle. -/
theorem contDiffAt_polarTube (hG : ContDiff ℝ ∞ (uncurry G)) (hp : ∀ x w, G (x + 1) w = G x w)
    {q : ℝ × ℂ} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ (polarTube G) q :=
  (hG.contDiffAt.comp q (contDiffAt_polarLift hq)).congr_of_eventuallyEq
    (polarTube_eventuallyEq hp hq)

/-- **The coordinates separate points** up to the turns about the circle. -/
theorem polarTube_eq_imp (hG : IsEmbeddedNear G {p | ‖p.2‖ < 3}) {q q' : ℝ × ℂ}
    (hq : q ∈ polarDomain) (hq' : q' ∈ polarDomain) (h : polarTube G q = polarTube G q') :
    q.2 = q'.2 ∧ ∃ k : ℤ, q'.1 = q.1 + k := by
  have hn : ∀ p ∈ polarDomain,
      ‖((p.2.arg / (2 * π), ‖p.2‖ • unitPoint p.1) : ℝ × ℂ).2‖ < 3 := fun p hp => by
    show ‖‖p.2‖ • unitPoint p.1‖ < 3
    rw [norm_smul_unitPoint, abs_norm]
    exact hp.2
  obtain ⟨k, hk⟩ := hG.1 (q.2.arg / (2 * π), ‖q.2‖ • unitPoint q.1) (hn q hq)
    (q'.2.arg / (2 * π), ‖q'.2‖ • unitPoint q'.1) (hn q' hq') h
  simp only [Prod.mk.injEq, Prod.mk_add_mk, add_zero] at hk
  obtain ⟨h1, h2⟩ := hk
  have hr : ‖q'.2‖ = ‖q.2‖ := by
    have := congrArg norm h2
    rwa [norm_smul_unitPoint, norm_smul_unitPoint, abs_norm, abs_norm] at this
  have harg : q'.2.arg = q.2.arg + k * (2 * π) := by
    field_simp at h1
    linarith
  refine ⟨?_, ?_⟩
  · rw [← Complex.norm_mul_exp_arg_mul_I q.2, ← Complex.norm_mul_exp_arg_mul_I q'.2, hr,
      ← Circle.coe_exp, ← Circle.coe_exp, Circle.exp_eq_exp.2 ⟨k, harg⟩]
  · rw [hr] at h2
    exact exists_int_of_unitPoint_eq
      (smul_right_injective ℂ (norm_ne_zero_iff.2 hq.1) h2.symm)

/-- **The coordinates are immersed.** -/
theorem injective_fderiv_polarTube (hG : IsEmbeddedNear G {p | ‖p.2‖ < 3})
    (hs : ContDiff ℝ ∞ (uncurry G)) (hp : ∀ x w, G (x + 1) w = G x w) {q : ℝ × ℂ}
    (hq : q ∈ polarDomain) : Injective (fderiv ℝ (polarTube G) q) := by
  have hl := (contDiffAt_polarLift hq.1).differentiableAt (by simp)
  have hn : ‖(polarLift q.2 q).2‖ < 3 := by
    show ‖‖q.2‖ • unitPoint q.1‖ < 3
    rw [norm_smul_unitPoint, abs_norm]
    exact hq.2
  rw [(polarTube_eventuallyEq hp hq.1).fderiv_eq,
    fderiv_comp q (hs.differentiable (by simp) _) hl, ContinuousLinearMap.coe_comp]
  refine (hG.2 _ hn).comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  -- the point of the circle and the point of the plane are read off the lift
  set K : ℝ × ℂ → ℂ × ℂ :=
    fun p => ((‖p.2‖⁻¹ : ℝ) • p.2, ‖p.2‖ • unitPoint p.1) with hK
  have hp2 : (polarLift q.2 q).2 ≠ 0 := by
    show ‖q.2‖ • unitPoint q.1 ≠ 0
    exact smul_ne_zero (norm_ne_zero_iff.2 hq.1) fun e => by
      simpa [e] using Canon.norm_unitPoint q.1
  have hKd : DifferentiableAt ℝ K (polarLift q.2 q) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ‖p.2‖) (polarLift q.2 q) :=
      contDiffAt_snd.norm ℝ hp2
    exact (((h1.inv (norm_ne_zero_iff.2 hp2)).smul contDiffAt_snd).prodMk
      (h1.smul (Canon.contDiff_unitPoint.contDiffAt.comp _ contDiffAt_fst))).differentiableAt
        (by simp)
  have hKq : K ∘ polarLift q.2 =ᶠ[𝓝 q] fun p => (unitPoint p.1, p.2) := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq.1] with p hp0
    have hr : ‖‖p.2‖ • unitPoint p.1‖ = ‖p.2‖ := by rw [norm_smul_unitPoint, abs_norm]
    simp only [comp_apply, K, polarLift, hr]
    refine Prod.ext ?_ ?_
    · rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0), one_smul]
    · show ‖p.2‖ • unitPoint (Cerf.angleNear q.2 p.2 / (2 * π)) = p.2
      rw [unitPoint, mul_div_cancel₀ _ two_pi_pos.ne', Cerf.circleExp_angleNear hq.1 hp0,
        Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hu : HasDerivAt unitPoint (deriv unitPoint q.1) q.1 :=
    (Canon.contDiff_unitPoint.differentiable (by simp) _).hasDerivAt
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (unitPoint p.1, p.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv unitPoint q.1)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) q := by
    refine (HasFDerivAt.prodMk ?_ hasFDerivAt_snd)
    exact (hu.hasFDerivAt.comp q hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  have h0 := DFunLike.congr_fun (hKq.fderiv_eq.trans hd.fderiv) v
  rw [fderiv_comp q hKd hl, ContinuousLinearMap.comp_apply, hv, map_zero] at h0
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h0.symm
  refine Prod.ext ?_ h2
  refine (smul_eq_zero.1 h1).resolve_right ?_
  rw [(Canon.hasDerivAt_unitPoint q.1).deriv]
  refine mul_ne_zero (by simp [pi_ne_zero]) fun e => ?_
  simpa [e] using Canon.norm_unitPoint q.1

/-- **The orientation of the coordinates is constant.** -/
theorem exists_sign_polarTube (hG : IsEmbeddedNear G {p | ‖p.2‖ < 3})
    (hs : ContDiff ℝ ∞ (uncurry G)) (hp : ∀ x w, G (x + 1) w = G x w) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ q ∈ polarDomain,
      0 < e * frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
        (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) := by
  set d : ℝ × ℂ → ℝ := fun q => frameDet (fderiv ℝ (polarTube G) q (0, Complex.I))
    (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0))
  have hd : ∀ q ∈ polarDomain, d q ≠ 0 := fun q hq => by
    refine (Canon.Link.injective_frameMap_iff _ _ _).1 fun v w e => ?_
    have key : ∀ v : ℝ × ℂ, Canon.Link.frameMap (fderiv ℝ (polarTube G) q (0, Complex.I))
        (fderiv ℝ (polarTube G) q (0, 1)) (fderiv ℝ (polarTube G) q (1, 0)) v =
        fderiv ℝ (polarTube G) q (v.2.im, (⟨v.2.re, v.1⟩ : ℂ)) := fun v => by
      rw [show ((v.2.im, (⟨v.2.re, v.1⟩ : ℂ)) : ℝ × ℂ) = v.1 • ((0 : ℝ), Complex.I) +
        v.2.re • ((0 : ℝ), (1 : ℂ)) + v.2.im • ((1 : ℝ), (0 : ℂ)) by
          apply Prod.ext
          · simp
          · apply Complex.ext <;> simp, map_add, map_add, map_smul, map_smul, map_smul]
      rfl
    rw [key, key] at e
    have h := injective_fderiv_polarTube hG hs hp hq e
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
    obtain ⟨h3, h4⟩ := Complex.ext_iff.1 h2
    exact Prod.ext h4 (Complex.ext h3 h1)
  have hc : ContinuousOn d polarDomain := fun q hq => by
    have h : ∀ v, ContinuousAt (fun p => fderiv ℝ (polarTube G) p v) q := fun v =>
      (((contDiffAt_polarTube hs hp hq.1).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).continuousAt
    exact (continuous_frameDet.continuousAt.comp
      ((h _).prodMk ((h _).prodMk (h _)))).continuousWithinAt
  have hconn : IsPreconnected polarDomain := by
    have e : polarDomain = (fun p : ℝ × ℝ × ℝ =>
        ((p.1, p.2.1 * Complex.exp (p.2.2 * Complex.I)) : ℝ × ℂ)) ''
          (univ ×ˢ (Ioo (0 : ℝ) 3 ×ˢ univ)) := by
      ext ⟨t, z⟩
      refine ⟨fun hq => ⟨(t, ‖z‖, z.arg), ⟨mem_univ _, ⟨norm_pos_iff.2 hq.1, hq.2⟩, mem_univ _⟩,
        Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I z)⟩, ?_⟩
      rintro ⟨⟨t', r, θ⟩, ⟨-, hr, -⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _), ?_⟩
      simpa [Complex.norm_exp, abs_of_pos hr.1] using hr.2
    rw [e]
    exact (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image _
      (Continuous.continuousOn (by fun_prop))
  have h1 : ((0 : ℝ), (1 : ℂ)) ∈ polarDomain := ⟨one_ne_zero, by norm_num⟩
  rcases lt_or_gt_of_ne (hd _ h1) with h | h
  · refine ⟨-1, .inr rfl, fun q hq => ?_⟩
    by_contra hn
    obtain ⟨p, hp', hp0⟩ := hconn.intermediate_value h1 hq hc
      (show (0 : ℝ) ∈ Icc (d (0, 1)) (d q) from ⟨h.le, by
        change ¬0 < -1 * d q at hn
        linarith⟩)
    exact hd p hp' hp0
  · refine ⟨1, .inl rfl, fun q hq => ?_⟩
    by_contra hn
    obtain ⟨p, hp', hp0⟩ := hconn.intermediate_value hq h1 hc
      (show (0 : ℝ) ∈ Icc (d q) (d (0, 1)) from ⟨by
        change ¬0 < 1 * d q at hn
        linarith, h.le⟩)
    exact hd p hp' hp0

/-- At the zero turn the direction about the circle is the normal direction of `G`. -/
theorem fderiv_polarTube_turn (hs : ContDiff ℝ ∞ (uncurry G))
    (hp : ∀ x w, G (x + 1) w = G x w) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (polarTube G) (0, z) (1, 0) =
      (2 * π * ‖z‖) • tubeNormal G (z.arg / (2 * π), (‖z‖ : ℂ)) := by
  have hl := contDiffAt_polarLift (q := ((0 : ℝ), z)) hz
  have hd : HasDerivAt (fun t : ℝ => polarLift z (t, z))
      ((0 : ℝ), ‖z‖ • (2 * π : ℂ) * Complex.I) 0 := by
    refine HasDerivAt.prodMk (f₁ := fun _ : ℝ => Cerf.angleNear z z / (2 * π))
      (f₂ := fun t : ℝ => ‖z‖ • unitPoint t) (hasDerivAt_const _ _) ?_
    refine ((Canon.hasDerivAt_unitPoint (0 : ℝ)).const_smul ‖z‖).congr_deriv ?_
    rw [Canon.unitPoint_eq_exp]
    simp [mul_assoc]
  have h0 : polarLift z (0, z) = (z.arg / (2 * π), (‖z‖ : ℂ)) := by
    simp [polarLift, Cerf.angleNear, div_self hz, Canon.unitPoint_eq_exp]
  have h1 : fderiv ℝ (polarLift z) (0, z) (1, 0) = ((0 : ℝ), ‖z‖ • (2 * π : ℂ) * Complex.I) := by
    have h : HasDerivAt (polarLift z ∘ fun t : ℝ => (t, z))
        (fderiv ℝ (polarLift z) (0, z) (1, 0)) 0 :=
      (hl.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ z))
    exact h.unique hd
  rw [(polarTube_eventuallyEq hp (q := ((0 : ℝ), z)) hz).fderiv_eq,
    fderiv_comp _ (hs.differentiable (by simp) _) (hl.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, h1, h0, tubeNormal, ← map_smul]
  congr 1
  refine Prod.ext (by simp) ?_
  simp [Complex.real_smul]
  ring

/-- The nearer arc in these coordinates. -/
theorem uncurry_nearArc (y : ℝ) :
    uncurry G (nearArc y) = polarTube G (0, ⟨arcBend y, y⟩) ∧
      nearArc y = ((⟨arcBend y, y⟩ : ℂ).arg / (2 * π), (‖(⟨arcBend y, y⟩ : ℂ)‖ : ℂ)) := by
  refine ⟨?_, rfl⟩
  simp [polarTube, nearArc, Canon.arcTurn, Canon.arcRadius, uncurry, Canon.unitPoint_eq_exp]

/-- The further arc is the mirror of the nearer one. -/
theorem circleExp_farArc (y : ℝ) :
    Circle.exp (2 * π * (farArc y).1) = Circle.exp (⟨-arcBend y, y⟩ : ℂ).arg := by
  set z : ℂ := ⟨arcBend y, y⟩
  have hz : z ≠ 0 := Canon.arcPoint_ne_zero y
  have e : (⟨-arcBend y, y⟩ : ℂ) = -(starRingEnd ℂ z) := by apply Complex.ext <;> simp [z]
  refine Circle.ext ?_
  rw [Cerf.circleExp_arg (by rw [e]; simp [hz]), e, norm_neg, Complex.norm_conj, Circle.coe_exp]
  have hf : 2 * π * (farArc y).1 = π + -z.arg := by
    simp only [farArc, Canon.arcTurn, z]
    field_simp
    ring
  rw [hf]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_mul (z.arg : ℂ), Complex.exp_neg,
    ← Circle.coe_exp, Cerf.circleExp_arg hz, inv_div, neg_one_mul, neg_div]
  congr 1
  rw [div_eq_div_iff hz (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)),
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- The further arc in these coordinates. -/
theorem uncurry_farArc (hp : ∀ x w, G (x + 1) w = G x w) (y : ℝ) :
    uncurry G (farArc y) = polarTube G (0, ⟨-arcBend y, y⟩) := by
  set z : ℂ := ⟨-arcBend y, y⟩
  have h1 : G (farArc y).1 (farArc y).2 = G (z.arg / (2 * π)) (farArc y).2 := by
    have h := apply_turn_eq hp (circleExp_farArc y) (farArc y).2
    rwa [mul_div_cancel_left₀ _ two_pi_pos.ne'] at h
  show G (farArc y).1 (farArc y).2 = _
  rw [h1]
  have hr : ‖z‖ = Canon.arcRadius y := by
    simp [z, Canon.arcRadius, Complex.norm_def, Complex.normSq_apply]
  simp [polarTube, hr, farArc, Canon.unitPoint_eq_exp, z]

end HandleCalculus

end

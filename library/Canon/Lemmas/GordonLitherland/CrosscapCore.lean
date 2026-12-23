/-
The core of the model crosscap and its two-sided push-off.
-/
import Canon.Lemmas.GordonLitherland.CrosscapCurve
import Canon.Lemmas.GordonLitherland.CrosscapLinking
import Canon.Lemmas.Knot.SeifertMatrixBand

/-!
# The core of the model crosscap

The core of the band of the model crosscap is a plane closed curve round the hole.  The transversal
field across the band comes back with the opposite sign, and the closed curve made by pushing the
core along it, twice round, links the core once negatively.

## Main definitions

* `Knot.GordonLitherland.Crosscap.core`, `Knot.GordonLitherland.Crosscap.coreNormal`.

## Main results

* `Knot.GordonLitherland.Crosscap.linkingIntegral_core_coreNormal`.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland.Crosscap

/-- The core of the band. -/
def core (t : ℝ) : E3 := bandPt t 0

/-- The field across the band, perpendicular to it in the model coordinates. -/
def coreNormal (t : ℝ) : E3 :=
  vec (cos (twist t)) (-sin (twist t) * cos t) (-sin (twist t) * sin t)

/-- The direction of the band across the core. -/
def coreAcross (t : ℝ) : E3 :=
  vec (sin (twist t)) (holeRadius t * cos (twist t) * cos t) (holeRadius t * cos (twist t) * sin t)

/-- The core is smooth. -/
theorem contDiff_core : ContDiff ℝ ∞ core := contDiff_bandPt 0

/-- The core is closed. -/
theorem periodic_core : Function.Periodic core (2 * π) := fun t => by
  rw [core, core, bandPt_add_two_pi, neg_zero]

/-- The core lies in the model surface. -/
theorem core_mem_surface (t : ℝ) : core t ∈ surface := bandPt_mem_surface t (by norm_num)

/-- The core in coordinates. -/
theorem core_eq (t : ℝ) :
    core t = vec 0 (3 / 2 * holeRadius t * cos t) (3 / 2 * holeRadius t * sin t) := by
  simp [core, bandPt, planeRadius]

/-- The core lies in a ball of radius two. -/
theorem norm_core_lt (t : ℝ) : ‖core t‖ < 2 := by
  obtain ⟨R1, R2, -⟩ := holeRadius_bounds t
  have hn : ‖core t‖ ^ 2 = (3 / 2 * holeRadius t) ^ 2 := by
    rw [core_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
    linear_combination (3 / 2 * holeRadius t) ^ 2 * sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (core t)]

/-- The field across the band is smooth. -/
theorem contDiff_coreNormal : ContDiff ℝ ∞ coreNormal :=
  contDiff_vec contDiff_twist.cos (contDiff_twist.sin.neg.mul contDiff_cos)
    (contDiff_twist.sin.neg.mul contDiff_sin)

/-- The field across the band comes back with the opposite sign. -/
theorem coreNormal_add_two_pi (t : ℝ) : coreNormal (t + 2 * π) = -coreNormal t := by
  rw [coreNormal, coreNormal, cos_twist_add_two_pi, sin_twist_add_two_pi, cos_add_two_pi,
    sin_add_two_pi]
  ext i
  fin_cases i <;> simp [vec]

/-- The field across the band is short. -/
theorem norm_coreNormal (t : ℝ) : ‖coreNormal t‖ = 1 := by
  have hn : ‖coreNormal t‖ ^ 2 = 1 := by
    rw [coreNormal, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, vec_zero, vec_one, vec_two]
    linear_combination sin (twist t) ^ 2 * sin_sq_add_cos_sq t + sin_sq_add_cos_sq (twist t)
  exact (sq_eq_one_iff.1 hn).resolve_right fun h => by linarith [norm_nonneg (coreNormal t)]

/-- The band moves across its core in the direction `coreAcross`. -/
theorem hasDerivAt_bandPt (t : ℝ) : HasDerivAt (fun a => bandPt t a) (coreAcross t) 0 := by
  have he : (fun a => bandPt t a) = fun a => a • coreAcross t + bandPt t 0 := funext fun a => by
    ext i
    fin_cases i <;> simp [bandPt, coreAcross, planeRadius, vec] <;> ring
  rw [he]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coreAcross t)).add_const (bandPt t 0)

/-- The velocity of the core and the two directions across it span space. -/
theorem eq_zero_of_inner_eq_zero {L : E3 →ₗ[ℝ] ℝ} {t : ℝ} (h1 : L (deriv core t) = 0)
    (h2 : L (coreAcross t) = 0) (h3 : L (coreNormal t) = 0) : L = 0 := by
  obtain ⟨R1, -, -⟩ := holeRadius_bounds t
  set R := holeRadius t
  set c := cos (twist t)
  set s := sin (twist t)
  have hcs : R * c ^ 2 + s ^ 2 ≠ 0 := by
    nlinarith [sin_sq_add_cos_sq (twist t), sq_nonneg c, sq_nonneg s]
  have hd : deriv core t = vec 0 (3 / 2 * deriv holeRadius t * cos t - 3 / 2 * R * sin t)
      (3 / 2 * deriv holeRadius t * sin t + 3 / 2 * R * cos t) := by
    have hR := ((contDiff_holeRadius.differentiable (by simp)) t).hasDerivAt.const_mul (3 / 2 : ℝ)
    have hdiff : DifferentiableAt ℝ core t := contDiff_core.differentiable (by simp) t
    rw [eq_vec_iff, deriv_apply hdiff, deriv_apply hdiff, deriv_apply hdiff]
    simp only [core_eq, vec_zero, vec_one, vec_two]
    refine ⟨deriv_const t 0, ?_, (hR.fun_mul (hasDerivAt_sin t)).deriv⟩
    rw [(hR.fun_mul (hasDerivAt_cos t)).deriv]
    ring
  set e0 : E3 := vec 1 0 0
  set er : E3 := vec 0 (cos t) (sin t)
  set et : E3 := vec 0 (-sin t) (cos t)
  have ha : coreAcross t = s • e0 + (R * c) • er := by
    ext i; fin_cases i <;> simp [coreAcross, e0, er, vec, R, c, s]
  have hb : coreNormal t = c • e0 + (-s) • er := by
    ext i; fin_cases i <;> simp [coreNormal, e0, er, vec, c, s]
  have hc : deriv core t = (3 / 2 * deriv holeRadius t) • er + (3 / 2 * R) • et := by
    rw [hd]
    ext i; fin_cases i <;> simp [er, et, vec] <;> ring
  rw [ha, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  rw [hb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h3
  rw [hc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
  have k0 : L e0 = 0 := (mul_eq_zero.1 (by linear_combination s * h2 + R * c * h3 :
    (R * c ^ 2 + s ^ 2) * L e0 = 0)).resolve_left hcs
  have kr : L er = 0 := (mul_eq_zero.1 (by linear_combination c * h2 - s * h3 :
    (R * c ^ 2 + s ^ 2) * L er = 0)).resolve_left hcs
  have kt : L et = 0 := (mul_eq_zero.1 (by rw [kr, mul_zero, zero_add] at h1; exact h1 :
    (3 / 2 * R) * L et = 0)).resolve_left (by positivity)
  refine LinearMap.ext fun x => ?_
  have hx : x = x 0 • e0 + (x 1 * cos t + x 2 * sin t) • er +
      (-x 1 * sin t + x 2 * cos t) • et := by
    ext i
    fin_cases i <;> simp [e0, er, et, vec] <;>
      linear_combination (-(x _)) * sin_sq_add_cos_sq t
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, k0, kr, kt]
  simp

/-- The stages of the deformation of the core to a round circle. -/
private def roundRadius (u θ : ℝ) : ℝ := (1 - u) * (3 / 2 * holeRadius θ) + u * (3 / 2)

/-- The stages of the deformation of the twist to the even twist. -/
private def evenTwist (u θ : ℝ) : ℝ := (1 - u) * twist θ + u * (θ / 2)

/-- The unit circle in the plane of the model, from where it is started for the value `w`. -/
private def planeCircle (w s : ℝ) : E3 := vec 0 (cos (s + w * π)) (sin (s + w * π))

/-- The doubled push-off of a round core, pulled open to a circle through the core. -/
private def openedPush (a w t : ℝ) : E3 :=
  vec (cos (t + w)) ((1 - sin (t + w)) * (-(1 - a) + a * cos (2 * (t + w))))
    (a * (1 - sin (t + w)) * sin (2 * (t + w)))

/-- The opened push-off misses the circle. -/
private theorem planeCircle_ne_openedPush (v a w s t : ℝ) :
    planeCircle v s ≠ openedPush a w t := by
  intro h
  obtain ⟨h0, h1, h2⟩ := eq_vec_iff.1 h
  simp only [planeCircle, vec_zero, vec_one, vec_two] at h0 h1 h2
  have hs := sin_sq_add_cos_sq (s + v * π)
  rw [h1, h2] at hs
  have hsn := sin_sq_add_cos_sq (t + w)
  rw [← h0] at hsn
  rw [cos_two_mul, sin_two_mul, ← h0] at hs
  rcases sq_eq_one_iff.1 (show sin (t + w) ^ 2 = 1 by linarith) with e | e <;> rw [e] at hs <;>
    norm_num at hs
  all_goals rcases hs with h' | h' <;> linarith

/-- The circle and the opened push-off are smooth in all their variables. -/
private theorem contDiff_stages :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => planeCircle p.1 p.2) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => openedPush p.1 p.2.1 p.2.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + p.1 * π :=
    contDiff_snd.add (contDiff_fst.mul contDiff_const)
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 + p.2.1 :=
    (contDiff_snd.comp contDiff_snd).add (contDiff_fst.comp contDiff_snd)
  exact ⟨contDiff_vec contDiff_const hs.cos hs.sin,
    contDiff_vec ht.cos ((contDiff_const.sub ht.sin).mul ((contDiff_const.sub ha).neg.add
      (ha.mul (contDiff_const.mul ht).cos)))
      ((ha.mul (contDiff_const.sub ht.sin)).mul (contDiff_const.mul ht).sin)⟩

/-- The closed curve pushed twice round the core misses it. -/
theorem core_ne_push {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (s t : ℝ) :
    core s ≠ core t + δ • coreNormal t ∧ core s ≠ core t - δ • coreNormal t := by
  have key : ∀ δ' : ℝ, δ' ≠ 0 → |δ'| ≤ 1 → core s ≠ core t + δ' • coreNormal t := by
    intro δ' hne hle h
    obtain ⟨e0, e1, e2⟩ : 0 = δ' * cos (twist t) ∧
        3 / 2 * holeRadius s * cos s =
          (3 / 2 * holeRadius t - δ' * sin (twist t)) * cos t ∧
        3 / 2 * holeRadius s * sin s =
          (3 / 2 * holeRadius t - δ' * sin (twist t)) * sin t := by
      rw [core_eq, core_eq] at h
      have hi := fun i : Fin 3 => congrArg (fun p : E3 => p i) h
      refine ⟨?_, ?_, ?_⟩
      · simpa [coreNormal, vec] using hi 0
      · simpa [coreNormal, vec, sub_eq_add_neg, add_mul, mul_assoc] using hi 1
      · simpa [coreNormal, vec, sub_eq_add_neg, add_mul, mul_assoc] using hi 2
    have hc : cos (twist t) = 0 := (mul_eq_zero.1 e0.symm).resolve_left hne
    obtain ⟨Rt1, -, -⟩ := holeRadius_bounds t
    obtain ⟨Rs1, -, -⟩ := holeRadius_bounds s
    obtain ⟨d1, d2⟩ := abs_le.1 hle
    have hsn : sin (twist t) ^ 2 = 1 := by
      have := sin_sq_add_cos_sq (twist t); rw [hc] at this; linarith
    have hb : 1 / 2 ≤ 3 / 2 * holeRadius t - δ' * sin (twist t) := by
      rcases sq_eq_one_iff.1 hsn with e | e <;> rw [e] <;> linarith
    have hr : 3 / 2 * holeRadius s = 3 / 2 * holeRadius t - δ' * sin (twist t) := by
      refine (sq_eq_sq₀ (by positivity) (by linarith)).1 ?_
      linear_combination (3 / 2 * holeRadius s * cos s +
          (3 / 2 * holeRadius t - δ' * sin (twist t)) * cos t) * e1 +
        (3 / 2 * holeRadius s * sin s +
          (3 / 2 * holeRadius t - δ' * sin (twist t)) * sin t) * e2 -
        (3 / 2 * holeRadius s) ^ 2 * sin_sq_add_cos_sq s +
        (3 / 2 * holeRadius t - δ' * sin (twist t)) ^ 2 * sin_sq_add_cos_sq t
    rw [← hr] at e1 e2
    have hRt : holeRadius t = holeRadius s := by
      rw [holeRadius, holeRadius, mul_left_cancel₀ (by positivity) e1.symm]
    have : δ' * sin (twist t) = 0 := by rw [hRt] at hr; linarith
    rcases mul_eq_zero.1 this with e | e
    · exact hne e
    · rw [e] at hsn; norm_num at hsn
  refine ⟨key δ h0.ne' (by rwa [abs_of_pos h0]), fun h => ?_⟩
  refine key (-δ) (by linarith) (by rw [abs_neg, abs_of_pos h0]; exact h1) ?_
  rwa [neg_smul, ← sub_eq_add_neg]

/-- The circle is closed. -/
private theorem periodic_planeCircle (v : ℝ) : Function.Periodic (planeCircle v) (2 * π) :=
  fun s => by
    simp only [planeCircle, show s + 2 * π + v * π = s + v * π + 2 * π by ring, cos_add_two_pi,
      sin_add_two_pi]

/-- The opened push-off is closed. -/
private theorem periodic_openedPush (a w : ℝ) : Function.Periodic (openedPush a w) (2 * π) :=
  fun t => by
    simp only [openedPush, show t + 2 * π + w = t + w + 2 * π by ring,
      show 2 * (t + w + 2 * π) = 2 * (t + w) + 2 * π + 2 * π by ring, cos_add_two_pi,
      sin_add_two_pi]

/-- The rotation that carries the standard Hopf pair to the circle and the opened push-off. -/
private def turnMap : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => vec (x 2) (-x 0) (-x 1)
      map_add' := fun x y => by ext i; fin_cases i <;> simp [vec] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [vec] }

/-- The rotation in coordinates. -/
private theorem turnMap_apply (x : E3) : turnMap x = vec (x 2) (-x 0) (-x 1) := rfl

/-- The rotation preserves orientation. -/
private theorem det_turnMap : turnMap.det = 1 := by
  show LinearMap.det (turnMap : E3 →ₗ[ℝ] E3) = 1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, turnMap_apply, vec]

/-- The linking integral of a circle with the opened doubled push-off. -/
private theorem linkingIntegral_opened :
    linkingIntegral (planeCircle 0) (openedPush 1 0) = -(4 * π) := by
  have hu : (fun s => turnMap (unknotCurve s)) = planeCircle 1 := funext fun s => by
    ext i
    fin_cases i <;> simp [turnMap_apply, vec, planeCircle, unknotCurve, cos_add_pi, sin_add_pi]
  have hx : (fun t => turnMap (xzCircle 1 t)) = openedPush 0 (-(π / 2)) := funext fun t => by
    ext i
    fin_cases i <;> simp [turnMap_apply, vec, openedPush, xzCircle, ← sub_eq_add_neg,
      cos_sub_pi_div_two, sin_sub_pi_div_two]
  obtain ⟨hc, hp⟩ := contDiff_stages
  have f₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => planeCircle (1 - p.1) p.2 :=
    hc.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have f₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => openedPush p.1 (-(π / 2) * (1 - p.1)) p.2 :=
    hp.comp (f := fun p : ℝ × ℝ => (p.1, -(π / 2) * (1 - p.1), p.2))
      (contDiff_fst.prodMk ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).prodMk
        contDiff_snd))
  have hfam := linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => planeCircle (1 - u) s)
    (g₂ := fun u t => openedPush u (-(π / 2) * (1 - u)) t)
    (f₁.of_le ENat.LEInfty.out) (f₂.of_le ENat.LEInfty.out)
    (fun u => periodic_planeCircle _) (fun u => periodic_openedPush _ _)
    (fun u s t => planeCircle_ne_openedPush _ _ _ _ _) 1 0
  simp only [sub_self, mul_zero, sub_zero, mul_one] at hfam
  have hk : linkingIntegral unknotCurve (xzCircle 1) = -(4 * π) := by
    have k3 := linkingIntegral_hopfCurve (show (0 : Fin 2) ≠ 1 by decide)
    rwa [hopfCurve_zero, hopfCurve_one] at k3
  have hne : ∀ s t, unknotCurve s ≠ xzCircle 1 t := fun s t h =>
    planeCircle_ne_openedPush 1 0 (-(π / 2)) s t
      (by rw [← congrFun hu s, ← congrFun hx t]; exact congrArg turnMap h)
  have e := linkingIntegral_comp_linearMap (A := turnMap) (by rw [det_turnMap]; exact one_ne_zero)
    (contDiff_unknotCurve.of_le ENat.LEInfty.out) ((contDiff_xzCircle 1).of_le ENat.LEInfty.out)
    periodic_unknotCurve (periodic_xzCircle 1) hne
  rw [hu, hx, det_turnMap, Real.sign_one, one_mul, hk] at e
  exact hfam.trans e

/-- **The doubled push-off links the core once, negatively.** -/
theorem linkingIntegral_core_coreNormal {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    linkingIntegral core (fun t => core (2 * t) + δ • coreNormal (2 * t)) = -(4 * π) ∧
      linkingIntegral core (fun t => core (2 * t) - δ • coreNormal (2 * t)) = -(4 * π) := by
  set g₁ : ℝ → ℝ → E3 := fun u s => vec 0 (roundRadius (smoothTransition u) s * cos s)
    (roundRadius (smoothTransition u) s * sin s) with hg₁
  set g₂ : ℝ → ℝ → ℝ → E3 := fun w u t => vec
    (((1 - smoothTransition u) * δ + smoothTransition u * (3 / 2)) *
      cos (evenTwist (smoothTransition u) (2 * (t + w * π))))
    ((roundRadius (smoothTransition u) (2 * (t + w * π)) -
      ((1 - smoothTransition u) * δ + smoothTransition u * (3 / 2)) *
        sin (evenTwist (smoothTransition u) (2 * (t + w * π)))) * cos (2 * (t + w * π)))
    ((roundRadius (smoothTransition u) (2 * (t + w * π)) -
      ((1 - smoothTransition u) * δ + smoothTransition u * (3 / 2)) *
        sin (evenTwist (smoothTransition u) (2 * (t + w * π)))) * sin (2 * (t + w * π))) with hg₂
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hR : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => roundRadius (smoothTransition p.1) (f p) := fun f hf =>
    ((contDiff_const.sub hσ).mul (contDiff_const.mul (contDiff_holeRadius.comp hf))).add
      (hσ.mul contDiff_const)
  have hs₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => g₁ p.1 p.2 :=
    contDiff_vec contDiff_const ((hR _ contDiff_snd).mul contDiff_snd.cos)
      ((hR _ contDiff_snd).mul contDiff_snd.sin)
  have hs₂ : ∀ w, ContDiff ℝ ∞ fun p : ℝ × ℝ => g₂ w p.1 p.2 := fun w => by
    have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => 2 * (p.2 + w * π) :=
      contDiff_const.mul (contDiff_snd.add contDiff_const)
    have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        evenTwist (smoothTransition p.1) (2 * (p.2 + w * π)) :=
      ((contDiff_const.sub hσ).mul (contDiff_twist.comp hθ)).add (hσ.mul (hθ.div_const _))
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (1 - smoothTransition p.1) * δ + smoothTransition p.1 * (3 / 2) :=
      ((contDiff_const.sub hσ).mul contDiff_const).add (hσ.mul contDiff_const)
    exact contDiff_vec (hd.mul hψ.cos) (((hR _ hθ).sub (hd.mul hψ.sin)).mul hθ.cos)
      (((hR _ hθ).sub (hd.mul hψ.sin)).mul hθ.sin)
  have hRp : ∀ u θ, roundRadius u (θ + 2 * π) = roundRadius u θ := fun u θ => by
    simp only [roundRadius, holeRadius_add_two_pi]
  have hTp : ∀ u θ, evenTwist u (θ + 2 * π + 2 * π) = evenTwist u θ + 2 * π := fun u θ => by
    simp only [evenTwist, twist_add_two_pi]; ring
  have hp₁ : ∀ u, Function.Periodic (g₁ u) (2 * π) := fun u s => by
    simp only [hg₁, hRp, cos_add_two_pi, sin_add_two_pi]
  have hp₂ : ∀ w u, Function.Periodic (g₂ w u) (2 * π) := fun w u t => by
    simp only [hg₂, show 2 * (t + 2 * π + w * π) = 2 * (t + w * π) + 2 * π + 2 * π by ring, hRp,
      hTp, cos_add_two_pi, sin_add_two_pi]
  have hne : ∀ w u s t, g₁ u s ≠ g₂ w u t := by
    intro w u s t h
    obtain ⟨e0, e1, e2⟩ := eq_vec_iff.1 h
    simp only [hg₁, vec_zero, vec_one, vec_two] at e0 e1 e2
    set σ := smoothTransition u
    set d := (1 - σ) * δ + σ * (3 / 2)
    set θ := 2 * (t + w * π)
    obtain ⟨σ0, σ1⟩ : 0 ≤ σ ∧ σ ≤ 1 := ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
    have hd : 0 < d ∧ d ≤ 3 / 2 := ⟨by
      rcases σ0.lt_or_eq with h' | h'
      · have := mul_nonneg (sub_nonneg.2 σ1) h0.le
        simp only [d]; linarith
      · simp only [d, ← h']; linarith, by simp only [d]; nlinarith⟩
    have hM : ∀ x, 3 / 2 ≤ roundRadius σ x := fun x => by
      simp only [roundRadius]; nlinarith [(holeRadius_bounds x).1]
    have hc : cos (evenTwist σ θ) = 0 := (mul_eq_zero.1 e0.symm).resolve_left hd.1.ne'
    have hsn : sin (evenTwist σ θ) ^ 2 = 1 := by
      have := sin_sq_add_cos_sq (evenTwist σ θ); rw [hc] at this; linarith
    have hnn : 0 ≤ roundRadius σ θ - d * sin (evenTwist σ θ) := by
      rcases sq_eq_one_iff.1 hsn with e | e <;> rw [e] <;> linarith [hM θ]
    have hr : roundRadius σ s = roundRadius σ θ - d * sin (evenTwist σ θ) := by
      refine (sq_eq_sq₀ (by linarith [hM s]) hnn).1 ?_
      linear_combination (roundRadius σ s * cos s +
          (roundRadius σ θ - d * sin (evenTwist σ θ)) * cos θ) * e1 +
        (roundRadius σ s * sin s +
          (roundRadius σ θ - d * sin (evenTwist σ θ)) * sin θ) * e2 -
        (roundRadius σ s) ^ 2 * sin_sq_add_cos_sq s +
        (roundRadius σ θ - d * sin (evenTwist σ θ)) ^ 2 * sin_sq_add_cos_sq θ
    rw [← hr] at e1 e2
    have hMe : roundRadius σ θ = roundRadius σ s := by
      simp only [roundRadius, holeRadius,
        mul_left_cancel₀ (show roundRadius σ s ≠ 0 by linarith [hM s]) e1.symm]
    have : d * sin (evenTwist σ θ) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · rw [e] at hsn; norm_num at hsn
  let A : E3 →L[ℝ] E3 := (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ E3
  have hA : 0 < A.det := by
    show 0 < LinearMap.det ((3 / 2 : ℝ) • (LinearMap.id : E3 →ₗ[ℝ] E3))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  obtain ⟨hc, hp⟩ := contDiff_stages
  have hend : ∀ w, linkingIntegral (g₁ 1) (g₂ w 1) = -(4 * π) := fun w => by
    have e1 : g₁ 1 = fun s => A (planeCircle 0 s) := funext fun s => by
      ext i; fin_cases i <;> simp [hg₁, roundRadius, A, planeCircle, vec]
    have e2 : g₂ w 1 = fun t => A (openedPush 1 (w * π) t) := funext fun t => by
      ext i
      fin_cases i <;> simp [hg₂, roundRadius, evenTwist, A, openedPush, vec] <;> ring
    have ea := linkingIntegral_comp_linearMap_of_det_pos hA (c₁ := planeCircle 0)
      (c₂ := openedPush 1 (w * π))
      ((hc.comp (contDiff_const.prodMk contDiff_id)).of_le ENat.LEInfty.out)
      ((hp.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).of_le
        ENat.LEInfty.out) (periodic_planeCircle 0) (periodic_openedPush 1 _)
      (fun s t => planeCircle_ne_openedPush _ _ _ s t)
    rw [e1, e2, ea, ← linkingIntegral_opened]
    have := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => planeCircle 0 s)
      (g₂ := fun v t => openedPush 1 v t)
      ((hc.comp (contDiff_const.prodMk contDiff_snd)).of_le ENat.LEInfty.out)
      ((hp.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).of_le
        ENat.LEInfty.out)
      (fun _ => periodic_planeCircle 0) (fun v => periodic_openedPush 1 v)
      (fun v s t => planeCircle_ne_openedPush _ _ _ s t) (w * π) 0
    exact this
  have hstart : ∀ w, linkingIntegral core (g₂ w 0) = -(4 * π) := fun w => by
    rw [show core = g₁ 0 from funext fun s => by
      simp [hg₁, roundRadius, core_eq], ← hend w]
    exact linkingIntegral_eq_of_contDiff_family (hs₁.of_le ENat.LEInfty.out)
      ((hs₂ w).of_le ENat.LEInfty.out) hp₁ (hp₂ w) (hne w) 0 1
  have hform : ∀ w t, g₂ w 0 t =
      core (2 * (t + w * π)) + δ • coreNormal (2 * (t + w * π)) := fun w t => by
    ext i
    fin_cases i <;> simp [hg₂, roundRadius, evenTwist, core_eq, coreNormal, vec] <;> ring
  constructor
  · rw [← hstart 0]
    congr 1
    funext t
    simp [hform]
  · rw [← hstart 1]
    congr 1
    funext t
    rw [hform, one_mul, show 2 * (t + π) = 2 * t + 2 * π by ring, periodic_core,
      coreNormal_add_two_pi, smul_neg, sub_eq_add_neg]

end Knot.GordonLitherland.Crosscap

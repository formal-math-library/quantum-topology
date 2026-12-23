/-
Facts for the examples of Euler numbers of spanning surfaces.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.HalfTwistLinking
import Canon.Lemmas.Surface.TypeCompact
import Canon.Knot.Standard

/-!
# Facts for the examples of Euler numbers

* `Knot.curveLinkingNumber_eq_zero_of_coplanar`: curves of the plane `z = 0` do not link.
* `Knot.linkingIntegral_bandPoint`: two parallel curves of the band with one full twist have
  linking integral `-4π`.
* `Knot.det_planeFrame`: the determinant that gives the local index of a linear field normal to
  the plane `y₂ = y₃ = 0` of `ℝ⁴`.
* `Knot.hopfCollars`: two flat collars inside the two circles of the Hopf link.
* `Knot.planeNormalField`, `Knot.det_planeNormalField`: the linear fields normal to that plane.
* `Knot.inner_single_two_eq_zero`: the tangent cones of a subset of the hyperplane `y₂ = 0` are
  horizontal.
* `Knot.isOrientedSurface_planeDisc`: the flat disc spans the unknot, oriented by `e₂`.
* `Knot.fderiv_stereoInv_unknotCurve_single`: the differential of the stereographic embedding
  carries the upward unit vector at the plane unit circle to the unit vector `e₂`.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace Knot

/-- Two curves of the plane `z = 0` have linking number zero. -/
theorem curveLinkingNumber_eq_zero_of_coplanar {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ t, a t 2 = 0) (hb : ∀ t, b t 2 = 0) : curveLinkingNumber a b = 0 :=
  Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) (by
    rw [linkingIntegral, GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0)
      (fun s => by simpa [coords3_apply] using ha s) (fun s => by simpa [coords3_apply] using hb s)]
    simp)

/-- A family of curves around the plane unit circle, at distance `δ` with phase `u`. -/
def phaseCurve (δ u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + δ * Real.cos (t + u)) * Real.cos t, (1 + δ * Real.cos (t + u)) * Real.sin t,
    δ * Real.sin (t + u)]

/-- The curves `phaseCurve δ u`, `0 < |δ| ≤ 1`, do not meet the plane unit circle. -/
theorem unknotCurve_ne_phaseCurve {δ : ℝ} (h0 : δ ≠ 0) (h1 : |δ| ≤ 1) (u s t : ℝ) :
    unknotCurve s ≠ phaseCurve δ u t := by
  intro h
  have e0 : Real.cos s = (1 + δ * Real.cos (t + u)) * Real.cos t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 : Real.sin s = (1 + δ * Real.cos (t + u)) * Real.sin t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 : (0 : ℝ) = δ * Real.sin (t + u) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hz := (mul_eq_zero.1 e2.symm).resolve_left h0
  have hsq := Real.cos_sq_add_sin_sq (t + u)
  rw [hz] at hsq
  have hs := Real.cos_sq_add_sin_sq s
  have ht := Real.cos_sq_add_sin_sq t
  rw [e0, e1] at hs
  have h3 : (1 + δ * Real.cos (t + u)) ^ 2 = 1 := by
    linear_combination hs - (1 + δ * Real.cos (t + u)) ^ 2 * ht
  obtain ⟨hl, hr⟩ := abs_le.1 h1
  have h4 : δ * Real.cos (t + u) * (2 + δ * Real.cos (t + u)) = 0 := by linear_combination h3
  have hc : Real.cos (t + u) ≠ 0 := fun e => by rw [e] at hsq; norm_num at hsq
  have := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h0 hc)
  rcases sq_eq_one_iff.1 (show Real.cos (t + u) ^ 2 = 1 by linarith) with e | e <;>
    rw [e] at this <;> linarith

/-- Two parallel curves of the band with one full twist have linking integral `-4π`. -/
theorem linkingIntegral_bandPoint {a b : ℝ} (hne : a ≠ b) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    linkingIntegral (fun t => bandPoint (Real.cos t) (Real.sin t) a)
      (fun t => bandPoint (Real.cos t) (Real.sin t) b) = -(4 * Real.pi) := by
  obtain ⟨c, hc, hsgn⟩ : ∃ c : ℝ, |c| = 1 / 2 ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (1 - r) * a ≠ (1 - r) * b + r * c := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1 / 2, abs_of_pos (by norm_num), fun r hr e => by
        nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h.le)]⟩
    · exact ⟨-1 / 2, by norm_num, fun r hr e => by
        nlinarith [hr.1, hr.2, mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h.le)]⟩
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσc : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hcos : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hper : ∀ s, Function.Periodic (fun t => bandPoint (Real.cos t) (Real.sin t) s)
      (2 * Real.pi) := fun s t => by simp
  have habs : ∀ r ∈ Set.Icc (0 : ℝ) 1, |(1 - r) * a| ≤ 1 / 2 ∧ |(1 - r) * b + r * c| ≤ 1 / 2 :=
    fun r hr => ⟨by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2)]
      nlinarith [abs_nonneg a, hr.1], by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1, hc]
      nlinarith [abs_nonneg b, hr.2]⟩
  have k1 := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => bandPoint (Real.cos t) (Real.sin t) ((1 - Real.smoothTransition u) * a))
    (g₂ := fun u t => bandPoint (Real.cos t) (Real.sin t)
      ((1 - Real.smoothTransition u) * b + Real.smoothTransition u * c))
    (contDiff_bandPoint hcos hsin ((contDiff_const.sub hσc).mul contDiff_const))
    (contDiff_bandPoint hcos hsin
      (((contDiff_const.sub hσc).mul contDiff_const).add (hσc.mul contDiff_const)))
    (fun _ => hper _) (fun _ => hper _) (fun u s t h => hsgn _ (hσ u)
      (bandPoint_injective (Real.cos_sq_add_sin_sq s) (habs _ (hσ u)).1 (Real.cos_sq_add_sin_sq t)
        (habs _ (hσ u)).2 h).2.2) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul, zero_mul,
    add_zero, sub_self, zero_add] at k1
  rw [k1]
  have hcore : (fun t => bandPoint (Real.cos t) (Real.sin t) 0) = unknotCurve := by
    funext t
    ext j
    fin_cases j <;> simp [unknotCurve, bandPoint]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, ∀ t, bandPoint (Real.cos t) (Real.sin t) c =
      phaseCurve (1 / 2) u₀ t := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hc with rfl | rfl
    · exact ⟨Real.pi / 2, fun t => by
        ext j
        fin_cases j <;> simp [phaseCurve, bandPoint, Real.cos_add_pi_div_two,
          Real.sin_add_pi_div_two, ← sub_eq_add_neg]⟩
    · refine ⟨-(Real.pi / 2), fun t => ?_⟩
      have e1 : Real.cos (t + -(Real.pi / 2)) = Real.sin t := by
        rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      have e2 : Real.sin (t + -(Real.pi / 2)) = -Real.cos t := by
        rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two]
      ext j
      fin_cases j <;> simp [phaseCurve, bandPoint, e1, e2]
  have hfam : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      phaseCurve (1 / 2) (Real.smoothTransition p.1 * u₀) p.2 := by
    have hcu : ContDiff ℝ 2 fun p : ℝ × ℝ =>
        1 + 1 / 2 * Real.cos (p.2 + Real.smoothTransition p.1 * u₀) :=
      contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cos.comp (contDiff_snd.add (hσc.mul contDiff_const))))
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact hcu.mul hcos
    · exact hcu.mul hsin
    · exact contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_snd.add (hσc.mul contDiff_const)))
  have k2 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun u t => phaseCurve (1 / 2) (Real.smoothTransition u * u₀) t)
    ((contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out) hfam
    (fun _ => periodic_unknotCurve) (fun u t => by
      have e : t + 2 * Real.pi + Real.smoothTransition u * u₀ =
          t + Real.smoothTransition u * u₀ + 2 * Real.pi := by ring
      simp [phaseCurve, e])
    (fun u s t => unknotCurve_ne_phaseCurve (by norm_num) (by norm_num) _ s t) 1 0
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul] at k2
  have e3 : (fun t => bandPoint (Real.cos t) (Real.sin t) c) =
      fun t => phaseCurve (1 / 2) u₀ t := funext hu₀
  have e4 : (fun t => phaseCurve (1 / 2) 0 t) = twistedCurve (1 / 2) := by
    funext t
    ext j
    fin_cases j <;> simp [phaseCurve, twistedCurve]
  rw [hcore, e3]
  exact k2.trans (e4 ▸ linkingIntegral_unknotCurve_twistedCurve (by norm_num) (by norm_num))

/-- Run backwards, the second of two disjoint closed curves changes the sign of the linking
integral. -/
theorem linkingIntegral_comp_neg {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hpb : Function.Periodic b (2 * Real.pi))
    (hne : ∀ s t, a s ≠ b t) :
    linkingIntegral a (fun t => b (-t)) = -linkingIntegral a b := by
  have := GaussLinking.gaussLinking_comp_int_mul_right (T := 2 * Real.pi)
    (c₁ := fun s => coords3 (a s)) (c₂ := fun t => coords3 (b t))
    (coords3.contDiff.comp ha) (coords3.contDiff.comp hb) (fun t => congrArg coords3 (hpb t))
    (fun s t h => hne s t (coords3_injective h)) (-1)
  simpa [linkingIntegral] using this

/-- The determinant of the local index for a linear field normal to the plane `y₂ = y₃ = 0`. -/
theorem det_planeFrame (a b c d p q r w : ℝ) :
    (Matrix.of ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, p, q], ![0, 0, r, w]]).det =
      (a * d - b * c) * (p * w - q * r) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Two disjoint flat collars, one inside each circle of the Hopf link: in the plane `z = 0` the
points at distance between `2/3` and `1` from the origin, and in the plane `y = 0` those at such
a distance from `(1, 0, 0)`. -/
def hopfCollars : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ 4 / 9 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} ∪
    {x | x 1 = 0 ∧ 4 / 9 ≤ (x 0 - 1) ^ 2 + x 2 ^ 2 ∧ (x 0 - 1) ^ 2 + x 2 ^ 2 ≤ 1}

/-- At the two circles of the Hopf link the tangent cones of the collars lie in the planes of the
circles. -/
theorem hopfCollars_cone {j : Fin 2} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ posTangentConeAt hopfCollars (hopfLink j t)) :
    (j = 0 → w 2 = 0) ∧ (j = 1 → w 1 = 0) := by
  have hw' := posTangentConeAt_subset_tangentConeAt hw
  have hC : ∀ k : Fin 2, IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      (if k = 0 then x 2 = 0 ∧ 4 / 9 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1
        else x 1 = 0 ∧ 4 / 9 ≤ (x 0 - 1) ^ 2 + x 2 ^ 2 ∧ (x 0 - 1) ^ 2 + x 2 ^ 2 ≤ 1)} := by
    intro k
    have hc : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, if_true,
      if_false]
    · exact (isClosed_eq (hc 2) continuous_const).inter
        ((isClosed_le continuous_const (((hc 0).pow 2).add ((hc 1).pow 2))).inter
          (isClosed_le (((hc 0).pow 2).add ((hc 1).pow 2)) continuous_const))
    · exact (isClosed_eq (hc 1) continuous_const).inter
        ((isClosed_le continuous_const ((((hc 0).sub continuous_const).pow 2).add
          ((hc 2).pow 2))).inter
          (isClosed_le ((((hc 0).sub continuous_const).pow 2).add ((hc 2).pow 2))
            continuous_const))
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · have e : hopfLink 0 t = unknotCurve t := congrFun hopfCurve_zero t
    rw [e] at hw'
    have hn : unknotCurve t ∉ {x : EuclideanSpace ℝ (Fin 3) |
        x 1 = 0 ∧ 4 / 9 ≤ (x 0 - 1) ^ 2 + x 2 ^ 2 ∧ (x 0 - 1) ^ 2 + x 2 ^ 2 ≤ 1} := by
      rintro ⟨h1, h2, h3⟩
      have ht := Real.cos_sq_add_sin_sq t
      simp [unknotCurve] at h1 h2 h3
      rw [h1] at ht
      rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by linarith) with e | e <;>
        revert h2 h3 <;> norm_num [e]
    have h0 := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := unknotCurve t)) (by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
        (((hC 1).isOpen_compl).mem_nhds (by simpa using hn))] with x hx hx'
      rcases hx with hx | hx
      · show x 2 = unknotCurve t 2
        rw [hx.1]; rfl
      · exact absurd hx (by simpa using hx')) hw'
    simpa using h0
  · have e : hopfLink 1 t = xzCircle 1 t := congrFun hopfCurve_one t
    rw [e] at hw'
    have hn : xzCircle 1 t ∉ {x : EuclideanSpace ℝ (Fin 3) |
        x 2 = 0 ∧ 4 / 9 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
      rintro ⟨h1, h2, h3⟩
      have ht := Real.cos_sq_add_sin_sq t
      simp [xzCircle] at h1 h2 h3
      rw [h1] at ht
      rcases sq_eq_one_iff.1 (show Real.cos t ^ 2 = 1 by linarith) with e | e <;>
        revert h2 h3 <;> norm_num [e]
    have h0 := fderiv_eq_zero_of_mem_tangentConeAt
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        (x := xzCircle 1 t)) (by
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
        (((hC 0).isOpen_compl).mem_nhds (by simpa using hn))] with x hx hx'
      rcases hx with hx | hx
      · exact absurd hx (by simpa using hx')
      · show x 1 = xzCircle 1 t 1
        rw [hx.1]; rfl) hw'
    simpa using h0

/-- Two curves of the plane `y = 0` have linking number zero. -/
theorem curveLinkingNumber_eq_zero_of_coplanar_xz {a b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ∀ t, a t 1 = 0) (hb : ∀ t, b t 1 = 0) : curveLinkingNumber a b = 0 :=
  Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) (by
    have ha' : ∀ s, (coords3 (a s)).2.1 = 0 := fun s => by simpa [coords3_apply] using ha s
    have hb' : ∀ s, (coords3 (b s)).2.1 = 0 := fun s => by simpa [coords3_apply] using hb s
    have hd : ∀ c : ℝ → ℝ × ℝ × ℝ, (∀ r, (c r).2.1 = 0) → ∀ r, (deriv c r).2.1 = 0 := by
      intro c hc r
      by_cases h : DifferentiableAt ℝ c r
      · have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt r h.hasDerivAt
        have h₂ : (fun u => (c u).2.1) = fun _ => (0 : ℝ) := funext hc
        exact h₁.unique (h₂ ▸ hasDerivAt_const r (0 : ℝ) : HasDerivAt (fun u => (c u).2.1) 0 r)
      · rw [deriv_zero_of_not_differentiableAt h]
        rfl
    have h : ∀ r u, GaussLinking.gaussIntegrand (deriv (fun s => coords3 (a s)) r)
        (deriv (fun s => coords3 (b s)) u) (coords3 (a r) - coords3 (b u)) = 0 := fun r u => by
      simp [GaussLinking.gaussIntegrand, GaussLinking.det3, hd (fun s => coords3 (a s)) ha' r,
        hd (fun s => coords3 (b s)) hb' u, ha' r, hb' u]
    simp [linkingIntegral, GaussLinking.gaussLinking, h])

/-- The linear field `(y₀, y₁, y₂, y₃) ↦ (0, 0, γ y₀, δ y₁)`. -/
def planeNormalField (γ δ : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  γ • (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) +
    δ • (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))

/-- The field `planeNormalField γ δ` in coordinates. -/
theorem planeNormalField_apply (γ δ : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    planeNormalField γ δ y = !₂[0, 0, γ * y 0, δ * y 1] := by
  ext j
  fin_cases j <;> simp [planeNormalField]

/-- For a parametrisation of the plane `y₂ = y₃ = 0` the determinant of the local index of the
field `(0, 0, γ y₀, δ y₁)` is `γ δ` times a square. -/
theorem det_planeNormalField (γ δ : ℝ) {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hφ : ContDiffAt ℝ 1 φ 0) (hmem : ∀ᶠ q in 𝓝 0, φ q 2 = 0 ∧ φ q 3 = 0) :
    ∃ J : ℝ, (Matrix.of ![(fderiv ℝ φ 0 (1, 0)).ofLp, (fderiv ℝ φ 0 (0, 1)).ofLp,
      (fderiv ℝ (planeNormalField γ δ ∘ φ) 0 (1, 0)).ofLp,
      (fderiv ℝ (planeNormalField γ δ ∘ φ) 0 (0, 1)).ofLp]).det = γ * δ * J ^ 2 := by
  have hd := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hz : ∀ (j : Fin 4), (∀ᶠ q in 𝓝 0, φ q j = 0) → ∀ v, fderiv ℝ φ 0 v j = 0 := fun j hj v => by
    have h1 := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt.comp 0 hd
    have h2 : HasFDerivAt (fun _ : ℝ × ℝ => (0 : ℝ))
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp (fderiv ℝ φ 0)) 0 :=
      h1.congr_of_eventuallyEq (hj.mono fun q hq => hq.symm)
    exact (DFunLike.congr_fun (h2.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))) v :)
  have h2 := hz 2 (hmem.mono fun q hq => hq.1)
  have h3 := hz 3 (hmem.mono fun q hq => hq.2)
  set A := fderiv ℝ φ 0
  refine ⟨A (1, 0) 0 * A (0, 1) 1 - A (1, 0) 1 * A (0, 1) 0, ?_⟩
  rw [((planeNormalField γ δ).hasFDerivAt.comp 0 hd).fderiv]
  have e' : ∀ v, ((planeNormalField γ δ).comp A v).ofLp = ![0, 0, γ * A v 0, δ * A v 1] :=
    fun v => by
      rw [ContinuousLinearMap.comp_apply, planeNormalField_apply]
  have key : Matrix.of ![(A (1, 0)).ofLp, (A (0, 1)).ofLp,
      ((planeNormalField γ δ).comp A (1, 0)).ofLp, ((planeNormalField γ δ).comp A (0, 1)).ofLp] =
      Matrix.of ![![A (1, 0) 0, A (1, 0) 1, 0, 0], ![A (0, 1) 0, A (0, 1) 1, 0, 0],
        ![0, 0, γ * A (1, 0) 0, δ * A (1, 0) 1], ![0, 0, γ * A (0, 1) 0, δ * A (0, 1) 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeNormalField_apply, h2, h3]
  rw [key, det_planeFrame]
  ring

/-- The tangent cones of a subset of the hyperplane `y₂ = 0` of `ℝ⁴` are orthogonal to `e₂`. -/
theorem inner_single_two_eq_zero {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs : ∀ y ∈ s, y 2 = 0) {p w : EuclideanSpace ℝ (Fin 4)} (hp : p 2 = 0)
    (hw : w ∈ tangentConeAt ℝ s p) :
    inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) w = 0 := by
  have h := fderiv_eq_zero_of_mem_tangentConeAt
    ((EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt (x := p))
    (eventually_mem_nhdsWithin.mono fun x hx => (hs x hx).trans hp.symm) hw
  simpa [EuclideanSpace.inner_single_left] using h

/-- Along the plane unit circle the differential of the stereographic embedding carries the
upward unit vector to `e₂`. -/
theorem fderiv_stereoInv_unknotCurve_single (t : ℝ) :
    fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (unknotCurve t)
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have h1 : HasDerivAt (fun r : ℝ => unknotCurve t + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (unknotCurve t)
  have h2 := (((contDiff_coe_stereoInv.differentiable (by simp)) (unknotCurve t)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 h1 (by simp))
  have hn : ∀ r : ℝ, ‖unknotCurve t + r • e‖ ^ 2 = 1 + r ^ 2 := fun r => by
    rw [norm_sq_eq_sum_three]
    simp [e, unknotCurve]
  have h3 : HasDerivAt (fun r : ℝ => (!₂[2 * Real.cos t / (2 + r ^ 2),
      2 * Real.sin t / (2 + r ^ 2), 2 * r / (2 + r ^ 2), r ^ 2 / (2 + r ^ 2)] :
      EuclideanSpace ℝ (Fin 4))) (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
    rw [hasDerivAt_euclidean_iff]
    have hd : HasDerivAt (fun r : ℝ => 2 + r ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 2
    intro j
    fin_cases j
    · exact ((hasDerivAt_const (0 : ℝ) (2 * Real.cos t)).div hd (by norm_num)).congr_deriv
        (by simp)
    · exact ((hasDerivAt_const (0 : ℝ) (2 * Real.sin t)).div hd (by norm_num)).congr_deriv
        (by simp)
    · exact (((hasDerivAt_id (0 : ℝ)).const_mul 2).div hd (by norm_num)).congr_deriv
        (by norm_num [Fin.ext_iff])
    · exact (((hasDerivAt_id (0 : ℝ)).pow 2).div hd (by norm_num)).congr_deriv (by simp)
  have e1 : (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) ∘
      (fun r : ℝ => unknotCurve t + r • e) = fun r : ℝ =>
        (!₂[2 * Real.cos t / (2 + r ^ 2), 2 * Real.sin t / (2 + r ^ 2), 2 * r / (2 + r ^ 2),
          r ^ 2 / (2 + r ^ 2)] : EuclideanSpace ℝ (Fin 4)) := by
    funext r
    simp only [Function.comp_apply, stereoInv_apply, hn]
    ext j
    fin_cases j <;> simp [e, unknotCurve] <;> ring_nf
  rw [e1] at h2
  exact h2.unique h3

/-- The flat disc with the upward normal field is an oriented surface of the counterclockwise
unknot. -/
theorem isOrientedSurface_planeDisc :
    IsSphereSeifertMatrix.IsOrientedSurface unknot planeDisc
      (fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hconn : IsPreconnected planeDisc := convex_planeDisc.isPreconnected
  refine ⟨⟨isCompact_iff_compactSpace.2 planeDisc_isOfType.compactSpace, ?_, ?_, fun p hp => ?_⟩,
    contDiff_const, fun p _ => by simp, fun γ w hγ hw => ?_⟩
  · intro p hp
    rw [carrier_unknot] at hp
    exact isSurfaceAt_planeDisc hp
  · intro p hp
    rw [carrier_unknot] at hp ⊢
    exact isSurfaceWithEdgeAt_planeDisc hp
  · exact ⟨0, 1, one_pos, planeDisc_isOfType.of_homeomorph
      (Homeomorph.setCongr (hconn.connectedComponentIn hp).symm)⟩
  · obtain ⟨h1, h2⟩ := planeDisc_velocity hγ hw 1
    refine ⟨h1, fun i t h0 => ?_⟩
    obtain ⟨d, hd, hdet⟩ := h2 i t h0
    rw [hdet, one_mul]
    exact hd

end Knot

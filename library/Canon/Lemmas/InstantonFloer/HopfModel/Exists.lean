/-
The Hopf link with its arc has a model singular connection.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.HopfModel.Homotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# A model singular connection of the Hopf link with its arc

The connection `SingularInstanton.hopfModel` satisfies
`SingularInstanton.IsSingularModel greatHopf`.  A disc that is transverse to the link at its
centre is contracted in the complement to a small disc, whose boundary winds once around the
link, so that the holonomy has real part zero.  A disc that is transverse to the arc is deformed
through loops that link the arc to the standard loop, whose holonomy is `-1`.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The point `(cos τ, sin τ)` of the plane. -/
def circlePoint (τ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos τ, Real.sin τ]

/-- A point of the unit circle in the basis of the plane. -/
theorem circlePoint_eq (τ : ℝ) : circlePoint τ =
    Real.cos τ • EuclideanSpace.single 0 1 + Real.sin τ • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [circlePoint]

/-- The points of the unit circle have norm one. -/
theorem norm_circlePoint (τ : ℝ) : ‖circlePoint τ‖ = 1 := by
  simp [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The unit circle is a smooth periodic curve. -/
theorem contDiff_circlePoint : ContDiff ℝ ∞ circlePoint := by
  rw [funext circlePoint_eq]
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

/-- An injective linear map of the plane to `ℂ` sends the unit circle within distance less than
`|a|` of `τ ↦ a exp (± i τ)`, for some `a`. -/
theorem exists_circle_approx {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hL : ∀ y, L y = 0 → y = 0) :
    ∃ (a : ℂ) (σ : ℤ) (κ : ℝ), (σ = 1 ∨ σ = -1) ∧ κ < ‖a‖ ∧
      ∀ τ : ℝ, ‖L (circlePoint τ) - a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I)‖ ≤ κ := by
  set u := L (EuclideanSpace.single 0 1) with hu
  set v := L (EuclideanSpace.single 1 1) with hv
  set a : ℂ := (u - Complex.I * v) / 2 with ha
  set b : ℂ := (u + Complex.I * v) / 2 with hb
  have hdet : u.re * v.im - u.im * v.re ≠ 0 := by
    intro h
    have key : ∀ p q : ℝ, p • u + q • v = 0 → p = 0 ∧ q = 0 := fun p q e => by
      have h0 := hL (p • EuclideanSpace.single 0 1 + q • EuclideanSpace.single 1 1)
        (by rw [map_add, map_smul, map_smul, ← hu, ← hv, e])
      exact ⟨by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h0,
        by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h0⟩
    obtain ⟨h1, h2⟩ := key (-v.re) u.re (by apply Complex.ext <;> simp <;> linarith)
    obtain ⟨-, h4⟩ := key (-v.im) u.im (by apply Complex.ext <;> simp <;> linarith)
    have h5 := (key 1 0 (by simp [show u = 0 from Complex.ext h2 h4])).1
    norm_num at h5
  have hne : ‖a‖ ≠ ‖b‖ := fun h => hdet <| by
    have h' := congrArg (fun r : ℝ => r ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply, ha, hb] at h'
    simp at h'
    linarith
  have hL' : ∀ τ : ℝ, L (circlePoint τ) = a * Complex.exp (((τ : ℝ) : ℂ) * Complex.I) +
      b * Complex.exp (((-τ : ℝ) : ℂ) * Complex.I) := fun τ => by
    rw [circlePoint_eq, map_add, map_smul, map_smul, ← hu, ← hv, ha, hb]
    simp only [Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination ((Real.sin τ : ℂ) * v) * Complex.I_sq
  rcases hne.lt_or_gt with h | h
  · refine ⟨b, -1, ‖a‖, Or.inr rfl, h, fun τ => le_of_eq ?_⟩
    rw [hL', show (((-1 : ℤ) : ℝ) * τ) = -τ by push_cast; ring, add_sub_cancel_right, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · refine ⟨a, 1, ‖b‖, Or.inl rfl, h, fun τ => le_of_eq ?_⟩
    rw [hL', show (((1 : ℤ) : ℝ) * τ) = τ by push_cast; ring, add_sub_cancel_left, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The disc hypothesis of a model connection for the Hopf link with its arc: a smooth disc in
the sphere that meets the link and the arc at most at its centre. -/
structure IsHopfDisc (δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) : Prop where
  /-- The disc is smooth. -/
  contDiff : ContDiff ℝ ∞ δ
  /-- The disc lies on the unit sphere. -/
  norm_eq : ∀ y, ‖y‖ ≤ 1 → ‖δ y‖ = 1
  /-- Off its centre the disc lies in the complement. -/
  notMem : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → δ y ∉ greatHopf.singularSet

variable {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}

/-- The pair of coordinates of a circle of the disc lies in the domain. -/
theorem IsHopfDisc.circle_mem (hδ : IsHopfDisc δ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (τ : ℝ) :
    coordPair (δ (r • circlePoint τ)) ∈ twoCone := by
  have hn : ‖r • circlePoint τ‖ = r := by
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  exact (mem_complement_greatHopf_iff.1 ⟨hδ.norm_eq _ (hn.trans_le hr1),
    hδ.notMem _ (hn.trans_le hr1) fun h => by rw [h, norm_zero] at hn; linarith⟩).2

/-- The radial projection of a circle of the disc is the circle. -/
theorem IsHopfDisc.normalize_circle (hδ : IsHopfDisc δ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (fun τ => ‖δ (r • circlePoint τ)‖⁻¹ • δ (r • circlePoint τ)) =
      fun τ => δ (r • circlePoint τ) := funext fun τ => by
  rw [hδ.norm_eq _ (by rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos hr]
                       exact hr1), inv_one, one_smul]

/-- The circles of the disc are loops. -/
theorem IsHopfDisc.isHopfLoop (hδ : IsHopfDisc δ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsHopfLoop fun τ => δ (r • circlePoint τ) := by
  rw [← hδ.normalize_circle hr hr1]
  exact isHopfLoop_normalize (by
      have h1 := hδ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      have h2 := contDiff_circlePoint.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      fun_prop)
    (fun τ => by simp only [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (hδ.circle_mem hr hr1)

/-- The holonomies around the circles of the disc have the same real part. -/
theorem IsHopfDisc.re_holonomyAround_eq (hδ : IsHopfDisc δ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (holonomyAround hopfModel fun τ => δ !₂[Real.cos τ, Real.sin τ]).re =
      (holonomyAround hopfModel fun τ => δ (r • circlePoint τ)).re := by
  have h := re_holonomyAround_eq_of_homotopy
    (x := fun p => δ (((1 - p.1) + p.1 * r) • circlePoint p.2))
    ((hδ.contDiff.of_le (by simp)).comp
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).smul
        ((contDiff_circlePoint.of_le (by simp)).comp contDiff_snd)))
    (fun s τ => by simp only [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi])
    fun s hs τ => hδ.circle_mem (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2]) τ
  simp only [sub_zero, zero_mul, add_zero, sub_self, zero_add, one_mul] at h
  rw [hδ.normalize_circle one_pos le_rfl, hδ.normalize_circle hr hr1] at h
  simpa only [one_smul, circlePoint] using h

/-- The differential of the disc at its centre is orthogonal to the centre. -/
theorem IsHopfDisc.inner_fderiv_eq_zero (hδ : IsHopfDisc δ) (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (δ 0) (fderiv ℝ δ 0 y) = (0 : ℝ) := by
  have h := (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt.norm_sq
  have h' : HasFDerivAt (fun y => ‖δ y‖ ^ 2) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_const (1 : ℝ) 0).congr_of_eventuallyEq <| by
      filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with z hz
      rw [hδ.norm_eq z (mem_closedBall_zero_iff.1 hz), one_pow]
  have := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L y) (h.unique h')
  simpa [innerSL_apply_apply] using this

/-- Near its centre the disc follows its differential: in a coordinate that vanishes at the centre
and is injective on the differential, small circles stay near a circle around `0`. -/
theorem IsHopfDisc.exists_small_circle (hδ : IsHopfDisc δ) {P : ℍ[ℝ] →L[ℝ] ℂ} (hP : P (δ 0) = 0)
    (hinj : ∀ y, P (fderiv ℝ δ 0 y) = 0 → y = 0) :
    ∃ (a : ℂ) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ τ : ℝ,
      ‖P (δ (r • circlePoint τ)) - r • (a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I))‖ <
        r * ‖a‖ := by
  obtain ⟨a, σ, κ, hσ, hκ, happ⟩ :=
    exists_circle_approx (L := P.comp (fderiv ℝ δ 0)) fun y hy => hinj y hy
  refine ⟨a, σ, hσ, ?_⟩
  have hη : 0 < (‖a‖ - κ) / 2 := by linarith
  have ho := (P.hasFDerivAt.comp 0 (hδ.contDiff.differentiable (by simp) 0).hasFDerivAt).isLittleO
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ho.def hη)
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr τ
  have hn : ‖r • circlePoint τ‖ = r := by
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
  have h1 := hball (r • circlePoint τ) (by rw [mem_ball_zero_iff, hn]; exact hr.2)
  simp only [sub_zero, Function.comp_apply, hP, hn] at h1
  have h2 := happ τ
  rw [map_smul] at h1
  set L := (P.comp (fderiv ℝ δ 0)) (circlePoint τ)
  set E := a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I)
  calc ‖P (δ (r • circlePoint τ)) - r • E‖
      ≤ ‖P (δ (r • circlePoint τ)) - r • L‖ + ‖r • L - r • E‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖a‖ - κ) / 2 * r + r * κ := by
        refine add_le_add h1 ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
        exact mul_le_mul_of_nonneg_left h2 hr.1.le
    _ < r * ‖a‖ := by nlinarith [hr.1]

/-- Around a disc whose second coordinate for one of the two pairs has an isolated simple zero at
the centre, the holonomy has real part zero. -/
theorem IsHopfDisc.re_eq_zero_of_simple_zero (hδ : IsHopfDisc δ) {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}
    (hT : T = coordPair ∨ T = coordPairSwap) (h0 : (T (δ 0)).2 = 0)
    (hinj : ∀ y, (T (fderiv ℝ δ 0 y)).2 = 0 → y = 0) :
    (holonomyAround hopfModel fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  obtain ⟨a, σ, hσ, hev⟩ := hδ.exists_small_circle
    (P := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp T) h0 hinj
  obtain ⟨r, hr, ⟨hr0, hr1⟩⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  rw [hδ.re_holonomyAround_eq hr0 hr1.le]
  have hc := hδ.isHopfLoop hr0 hr1.le
  have hwind : ∀ τ : ℝ, ‖(T (δ (r • circlePoint τ))).2 -
      ((r : ℂ) * a) * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I)‖ < ‖(r : ℂ) * a‖ := fun τ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, mul_assoc,
      ← Complex.real_smul]
    exact hr τ
  refine re_holonomyAround_eq_zero hc hσ ?_
  rcases hT with rfl | rfl
  · exact Or.inl (potentialLift_period_of_winding hc (fun τ => (hc.coord_mem τ).1) hwind)
  · exact Or.inr (potentialLift_period_of_winding hc (fun τ => (hc.coord_mem τ).2) hwind)

/-- The differential of a disc that is transverse to the vector `w` meets the line of `w` only at
zero. -/
theorem eq_zero_of_linearIndependent {w : ℍ[ℝ]}
    (h : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), w]) {y : EuclideanSpace ℝ (Fin 2)} {l : ℝ}
    (hy : fderiv ℝ δ 0 y = l • w) : y = 0 := by
  have e : y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [e, map_add, map_smul, map_smul] at hy
  have h' := Fintype.linearIndependent_iff.1 h ![y 0, y 1, -l]
    (by simp [Fin.sum_univ_three, hy])
  rw [e, show y 0 = 0 by simpa using h' 0, show y 1 = 0 by simpa using h' 1]
  simp

/-- The components of the quaternion of a point of `ℝ⁴`. -/
theorem toQuaternion_coords (v : EuclideanSpace ℝ (Fin 4)) :
    (toQuaternion v).re = v 0 ∧ (toQuaternion v).imI = v 1 ∧ (toQuaternion v).imJ = v 2 ∧
      (toQuaternion v).imK = v 3 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Around a disc transverse to the link at its centre the holonomy has real part zero. -/
theorem IsHopfDisc.re_holonomyAround_link (hδ : IsHopfDisc δ) {i : Fin 2} {t : ℝ}
    (h0 : δ 0 = toQuaternion (greatHopf.link i t))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv (fun u => (greatHopf.link i u : EuclideanSpace ℝ (Fin 4))) t)]) :
    (holonomyAround hopfModel fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = 0 := by
  have horth := fun y => hδ.inner_fderiv_eq_zero y
  simp only [h0, inner_eq_components] at horth
  have hcs := Real.sin_sq_add_cos_sq t
  simp only [greatHopf_link_apply] at h0 hind horth
  fin_cases i
  · change δ 0 = toQuaternion (greatCircle 0 t) at h0
    rw [show deriv (fun u => greatCircle ⟨0, by decide⟩ u) t = !₂[-Real.sin t, Real.cos t, 0, 0]
      from (hasDerivAt_greatCircle_zero t).deriv] at hind
    refine hδ.re_eq_zero_of_simple_zero (Or.inl rfl)
      (by rw [h0]; exact coordTwo_greatCircle_zero t) fun y hy => ?_
    have hJ : (fderiv ℝ δ 0 y).imJ = 0 := congrArg Complex.re hy
    have hK : (fderiv ℝ δ 0 y).imK = 0 := congrArg Complex.im hy
    have ho : Real.cos t * (fderiv ℝ δ 0 y).re + Real.sin t * (fderiv ℝ δ 0 y).imI = 0 := by
      simpa [toQuaternion, greatCircle] using horth y
    refine eq_zero_of_linearIndependent hind
      (l := -(Real.sin t * (fderiv ℝ δ 0 y).re) + Real.cos t * (fderiv ℝ δ 0 y).imI) ?_
    ext <;> simp [toQuaternion_coords, hJ, hK]
    · linear_combination (-(fderiv ℝ δ 0 y).re) * hcs + Real.cos t * ho
    · linear_combination (-(fderiv ℝ δ 0 y).imI) * hcs + Real.sin t * ho
  · change δ 0 = toQuaternion (greatCircle 1 t) at h0
    rw [show deriv (fun u => greatCircle ⟨1, by decide⟩ u) t = !₂[0, 0, -Real.sin t, Real.cos t]
      from (hasDerivAt_greatCircle_one t).deriv] at hind
    refine hδ.re_eq_zero_of_simple_zero (Or.inr rfl)
      (by rw [h0]; exact coordOne_greatCircle_one t) fun y hy => ?_
    have hR : (fderiv ℝ δ 0 y).re = 0 := congrArg Complex.re hy
    have hI : (fderiv ℝ δ 0 y).imI = 0 := congrArg Complex.im hy
    have ho : Real.cos t * (fderiv ℝ δ 0 y).imJ + Real.sin t * (fderiv ℝ δ 0 y).imK = 0 := by
      simpa [toQuaternion, greatCircle] using horth y
    refine eq_zero_of_linearIndependent hind
      (l := -(Real.sin t * (fderiv ℝ δ 0 y).imJ) + Real.cos t * (fderiv ℝ δ 0 y).imK) ?_
    ext <;> simp [toQuaternion_coords, hR, hI]
    · linear_combination (-(fderiv ℝ δ 0 y).imJ) * hcs + Real.cos t * ho
    · linear_combination (-(fderiv ℝ δ 0 y).imK) * hcs + Real.sin t * ho

/-- The pair of imaginary parts of the two complex coordinates, as a complex number. -/
def imagPair : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.imI, x.imK⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp }

/-- The pair of imaginary parts is `x₁ + x₃ i`. -/
theorem imagPair_apply (x : ℍ[ℝ]) : imagPair x = ⟨x.imI, x.imK⟩ := rfl

/-- The curve `1 + j` plus the imaginary parts given by a complex number. -/
def linkingPoint (m : ℂ) : ℍ[ℝ] :=
  (1 : ℝ) • (1 : ℍ[ℝ]) + m.re • imUnit 0 + (1 : ℝ) • imUnit 1 + m.im • imUnit 2

/-- The components of `linkingPoint`. -/
theorem linkingPoint_components (m : ℂ) :
    (linkingPoint m).re = 1 ∧ (linkingPoint m).imJ = 1 ∧ imagPair (linkingPoint m) = m := by
  refine ⟨?_, ?_, Complex.ext ?_ ?_⟩ <;>
    simp [linkingPoint, imagPair_apply, imUnit_coords, re_imUnit]

/-- A point with positive first and third components whose second and fourth do not both vanish
lies over the domain. -/
theorem coordPair_mem_twoCone_of_imagPair {x : ℍ[ℝ]} (h1 : 0 < x.re) (h2 : 0 < x.imJ)
    (h3 : imagPair x ≠ 0) : coordPair x ∈ twoCone := by
  refine ⟨fun h => h1.ne' (congrArg Complex.re h), fun h => h2.ne' (congrArg Complex.re h), ?_⟩
  by_contra h
  simp only [coordPair_apply, coordOne_apply, coordTwo_apply, not_or, not_not] at h
  exact h3 (by rw [imagPair_apply, h.1, h.2.2.1]; rfl)

/-- Around a disc transverse to the arc at an interior point the holonomy has real part `-1`. -/
theorem IsHopfDisc.re_holonomyAround_arc (hδ : IsHopfDisc δ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : δ 0 = toQuaternion (greatHopf.arcCoe s))
    (hind : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), toQuaternion (deriv greatHopf.arcCoe s)]) :
    (holonomyAround hopfModel fun τ => δ !₂[Real.cos τ, Real.sin τ]).re = -1 := by
  obtain ⟨hC, hS⟩ := greatArc_pos hs
  set C := Real.cos (π / 2 * s) with hCdef
  set S := Real.sin (π / 2 * s) with hSdef
  have hcs : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have e0 : δ 0 = ⟨C, 0, S, 0⟩ := h0
  have hP : imagPair (δ 0) = 0 := by rw [e0]; rfl
  rw [show deriv greatHopf.arcCoe s = !₂[-S * (π / 2), 0, C * (π / 2), 0] from
    (hasDerivAt_greatArc s).deriv] at hind
  have hinj : ∀ y, imagPair (fderiv ℝ δ 0 y) = 0 → y = 0 := fun y hy => by
    have hI : (fderiv ℝ δ 0 y).imI = 0 := congrArg Complex.re hy
    have hK : (fderiv ℝ δ 0 y).imK = 0 := congrArg Complex.im hy
    have ho : C * (fderiv ℝ δ 0 y).re + S * (fderiv ℝ δ 0 y).imJ = 0 := by
      have := hδ.inner_fderiv_eq_zero y
      rw [inner_eq_components, e0] at this
      simpa using this
    refine eq_zero_of_linearIndependent hind
      (l := (-(S * (fderiv ℝ δ 0 y).re) + C * (fderiv ℝ δ 0 y).imJ) / (π / 2)) ?_
    ext <;> simp [toQuaternion_coords, hI, hK]
    · field_simp
      linear_combination (-(fderiv ℝ δ 0 y).re) * hcs + C * ho
    · field_simp
      linear_combination (-(fderiv ℝ δ 0 y).imJ) * hcs + S * ho
  obtain ⟨a, σ, hσ, hev⟩ := hδ.exists_small_circle hP hinj
  have hpos : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), 0 < (δ y).re ∧ 0 < (δ y).imJ :=
    ((Quaternion.continuous_re.comp hδ.contDiff.continuous).tendsto 0 |>.eventually
      (lt_mem_nhds (by simpa [e0] using hC))).and
    ((Quaternion.continuous_imJ.comp hδ.contDiff.continuous).tendsto 0 |>.eventually
      (lt_mem_nhds (by simpa [e0] using hS)))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  obtain ⟨r, hr, ⟨hr0, hr1⟩⟩ :=
    (hev.and (Ioo_mem_nhdsGT (lt_min one_pos hρ))).exists
  rw [hδ.re_holonomyAround_eq hr0 (hr1.le.trans (min_le_left _ _))]
  set E : ℝ → ℂ := fun τ => Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I) with hE
  have hEper : ∀ τ, E (τ + 2 * π) = E τ := fun τ => by
    simp only [hE, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨σ, by push_cast; ring⟩
  have hEc : ContDiff ℝ 1 E :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  have hlp : ContDiff ℝ 1 linkingPoint :=
    ((contDiff_const.add (Complex.reCLM.contDiff.smul contDiff_const)).add contDiff_const).add
      (Complex.imCLM.contDiff.smul contDiff_const)
  have ha : a ≠ 0 := fun e => by
    have h' := hr 0
    have hn := norm_nonneg (imagPair (δ (r • circlePoint 0)) -
      r • (a * Complex.exp (((σ * (0 : ℝ) : ℝ) : ℂ) * Complex.I)))
    have : ‖a‖ = 0 := by rw [e, norm_zero]
    nlinarith
  -- from the small circle to the loop of `a`
  have h1 := re_holonomyAround_eq_of_homotopy
    (x := fun p => (1 - p.1) • δ (r • circlePoint p.2) + p.1 • linkingPoint (a * E p.2))
    (by
      have h1 := hδ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      have h2 := contDiff_circlePoint.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
      fun_prop)
    (fun t τ => by simp only [hEper, circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi])
    fun t ht τ => by
      have hn : ‖r • circlePoint τ‖ = r := by
        rw [norm_smul, norm_circlePoint, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      obtain ⟨hp1, hp2⟩ := hball (r • circlePoint τ)
        (by rw [mem_ball_zero_iff, hn]; exact hr1.trans_le (min_le_right _ _))
      obtain ⟨l1, l2, l3⟩ := linkingPoint_components (a * E τ)
      have hco : 0 ≤ 1 - t := by linarith [ht.2]
      refine coordPair_mem_twoCone_of_imagPair ?_ ?_ ?_
      · rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, l1, smul_eq_mul,
          smul_eq_mul, mul_one]
        rcases ht.1.eq_or_lt with h' | h'
        · simpa [← h'] using hp1
        · linarith [mul_nonneg hco hp1.le]
      · rw [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_smul, l2, smul_eq_mul,
          smul_eq_mul, mul_one]
        rcases ht.1.eq_or_lt with h' | h'
        · simpa [← h'] using hp2
        · linarith [mul_nonneg hco hp2.le]
      · rw [map_add, map_smul, map_smul, l3]
        intro e
        set err := imagPair (δ (r • circlePoint τ)) - r • (a * E τ)
        have h : ((1 - t) * r + t) • (a * E τ) = -((1 - t) • err) := by
          rw [eq_neg_iff_add_eq_zero, ← e]
          simp only [err, smul_sub, smul_smul, add_smul]
          abel
        have hn' := congrArg norm h
        rw [norm_neg, norm_smul, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [ht.1] : 0 ≤ (1 - t) * r + t), abs_of_nonneg hco, hE,
          Complex.norm_exp_ofReal_mul_I, mul_one] at hn'
        rcases ht.1.eq_or_lt with h' | h'
        · rw [← h'] at hn'
          have := hr τ
          nlinarith
        · have := mul_le_mul_of_nonneg_left (hr τ).le hco
          nlinarith [norm_pos_iff.2 ha]
  -- from the loop of `a` to the standard loop
  have h2 := re_holonomyAround_eq_of_homotopy
    (x := fun p => linkingPoint (Complex.exp (((1 - p.1 : ℝ) : ℂ) * Complex.log a) * E p.2))
    (hlp.comp (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
      contDiff_const).cexp.mul (hEc.comp contDiff_snd)))
    (fun t τ => by simp only [hEper])
    fun t _ τ => by
      obtain ⟨l1, l2, l3⟩ := linkingPoint_components
        (Complex.exp (((1 - t : ℝ) : ℂ) * Complex.log a) * E τ)
      refine coordPair_mem_twoCone_of_imagPair (by rw [l1]; exact one_pos)
        (by rw [l2]; exact one_pos) ?_
      rw [l3]
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  simp only [sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add] at h1 h2
  rw [hδ.normalize_circle hr0 (hr1.le.trans (min_le_left _ _))] at h1
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, Complex.exp_zero,
    Complex.exp_log ha] at h2
  have h3 : ∀ τ, linkingPoint (E τ) = arcLoop σ τ := fun τ => by
    rcases hσ with rfl | rfl <;>
      simp [linkingPoint, arcLoop, hE, Complex.exp_re, Complex.exp_im]
  rw [h1, h2]
  simp only [h3]
  exact re_holonomyAround_arcLoop (by rcases hσ with rfl | rfl <;> simp)

/-- A unit quaternion of real part `-1` is `-1`. -/
theorem eq_neg_one_of_re_eq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (h : q.re = -1) : q = -1 := by
  have e : ‖q‖ * ‖q‖ = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [hq, h] at e
  ext <;> simp <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- The flat connection with two abelian pieces is a model singular connection of the Hopf link
with its arc. -/
theorem isSingularModel_hopfModel : IsSingularModel greatHopf hopfModel := by
  refine ⟨smoothOn_hopfModel, fun a x _ => re_hopfModel a x, 1, one_pos, fun a x hx =>
    curvatureForm_hopfModel (mem_complement_greatHopf_iff.1 hx.1).2 a, fun δ hδ hball => ?_⟩
  have hd : IsHopfDisc δ := ⟨hδ, fun y hy => (hball y (mem_closedBall_zero_iff.2 hy)).1,
    fun y hy => (hball y (mem_closedBall_zero_iff.2 hy)).2.2⟩
  refine ⟨fun i t h0 hind => hd.re_holonomyAround_link h0 hind, fun s hs h0 hind => ?_⟩
  refine eq_neg_one_of_re_eq (norm_holonomyAround_of_re_eq_zero fun τ _ => ?_)
    (hd.re_holonomyAround_arc hs h0 hind)
  simp [alongCurve, re_hopfModel]

end SingularInstanton

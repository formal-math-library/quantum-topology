/-
The three ellipses in the coordinate planes of space are the Borromean rings of the 3-sphere.
-/
import Canon.Lemmas.Knot.BorromeanEllipses
import Canon.Lemmas.Knot.BorromeanGraph

/-!
# The ellipses form the Borromean rings

Stereographic projection sends the model of the Borromean rings to three ovals of the coordinate
planes.  The oval of the plane `i` has the polar radius `R`; the ovals with the radius
`(1 - u) R + u`, stretched by `1 + u` along the second axis of their planes and with shifted
parameters, lead to three ellipses with the half axes `1` and `2`.  A rotation by a half turn
carries these to `Knot.borromeanEllipses`, up to the numbers and the directions of the rings.

## Main results

* `Knot.isBorromeanRings_borromeanEllipses`: the three ellipses are the Borromean rings.
-/

open scoped Manifold ContDiff
open Real

noncomputable section

namespace Knot

/-- The polar radius of the stereographic image of a ring of the model. -/
def ringRadius (τ : ℝ) : ℝ :=
  √((cos τ ^ 2 + 2 * sin τ ^ 2) / (2 * cos τ ^ 2 + sin τ ^ 2))

/-- The radius is positive. -/
theorem ringRadius_pos (τ : ℝ) : 0 < ringRadius τ := by
  have h := cos_sq_add_sin_sq τ
  exact Real.sqrt_pos.2 (div_pos (by nlinarith) (by nlinarith))

/-- The radius is smooth. -/
theorem contDiff_ringRadius : ContDiff ℝ ∞ ringRadius := by
  have h := fun τ => cos_sq_add_sin_sq τ
  refine ContDiff.sqrt (ContDiff.div (by fun_prop) (by fun_prop) fun τ => ?_) fun τ => ?_
  · exact ne_of_gt (by nlinarith [h τ])
  · exact (div_pos (by nlinarith [h τ]) (by nlinarith [h τ])).ne'

/-- The factor of the time `u`. -/
def ringScale (u τ : ℝ) : ℝ := (1 - u) * ringRadius τ + u

/-- The factor is positive on the unit interval. -/
theorem ringScale_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (τ : ℝ) : 0 < ringScale u τ := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu'
  · simpa [ringScale] using ringRadius_pos τ
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hu.2) (ringRadius_pos τ).le) hu'

/-- The parameter on the ring `i` at the time `u`. -/
def ringParam (u : ℝ) (i : Fin 3) (t : ℝ) : ℝ := t + u * ![-(π / 2), π / 2, π / 2] i

/-- The ring `i` of the time `u`. -/
def ringStretch (u : ℝ) (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (planePoint i (ringScale u (ringParam u i t) * cos (ringParam u i t))
    (ringScale u (ringParam u i t) * ((1 + u) * sin (ringParam u i t))))

/-- The coordinates of a point of a ring. -/
theorem ringStretch_apply (u : ℝ) (i : Fin 3) (t : ℝ) (k : Fin 3) :
    ringStretch u i t k = planePoint i (ringScale u (ringParam u i t) * cos (ringParam u i t))
      (ringScale u (ringParam u i t) * ((1 + u) * sin (ringParam u i t))) k :=
  rfl

/-- The rings depend smoothly on the time and the parameter. -/
theorem contDiff_ringStretch (i : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ringStretch p.1 i p.2 := by
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringParam p.1 i p.2 := by
    simp only [ringParam]; fun_prop
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => ringScale p.1 (ringParam p.1 i p.2) :=
    ((contDiff_const.sub contDiff_fst).mul (contDiff_ringRadius.comp hτ)).add contDiff_fst
  rw [contDiff_euclidean]
  intro k
  simp only [ringStretch_apply]
  fin_cases i <;> fin_cases k <;> simp [planePoint] <;> fun_prop

/-- The rings have period `2π`. -/
theorem periodic_ringStretch (u : ℝ) (i : Fin 3) :
    Function.Periodic (ringStretch u i) (2 * π) := fun t => by
  have h : ringParam u i (t + 2 * π) = ringParam u i t + 2 * π := by
    simp only [ringParam]; ring
  simp only [ringStretch, ringScale, ringRadius, h, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of a ring does not vanish. -/
theorem deriv_ringStretch_ne_zero {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) (t : ℝ) :
    deriv (ringStretch u i) t ≠ 0 := by
  intro h0
  set τ := ringParam u i t with hτ
  have hparam : HasDerivAt (ringParam u i) 1 t := (hasDerivAt_id t).add_const _
  have hR : HasDerivAt ringRadius (deriv ringRadius τ) τ :=
    (contDiff_ringRadius.differentiable (by simp)).differentiableAt.hasDerivAt
  have hk : HasDerivAt (fun s => ringScale u (ringParam u i s))
      ((1 - u) * deriv ringRadius τ) t := by
    simpa [ringScale, Function.comp_def] using ((hR.comp t hparam).const_mul (1 - u)).add_const u
  set K := (1 - u) * deriv ringRadius τ
  have ha : HasDerivAt (fun s => ringScale u (ringParam u i s) * cos (ringParam u i s))
      (K * cos τ + ringScale u τ * -sin τ) t := by
    exact (hk.mul hparam.cos).congr_deriv (by simp [hτ])
  have hb : HasDerivAt
      (fun s => ringScale u (ringParam u i s) * ((1 + u) * sin (ringParam u i s)))
      (K * ((1 + u) * sin τ) + ringScale u τ * ((1 + u) * cos τ)) t := by
    exact (hk.mul (hparam.sin.const_mul (1 + u))).congr_deriv (by simp [hτ])
  have hcurve : ContDiff ℝ ∞ (ringStretch u i) :=
    (contDiff_ringStretch i).comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (ringStretch u i) 0 t := by
    simpa [h0] using ((hcurve.differentiable (by simp)) t).hasDerivAt
  rw [hasDerivAt_euclidean_iff] at hd
  simp only [ringStretch_apply, PiLp.zero_apply] at hd
  have key : K * cos τ + ringScale u τ * -sin τ = 0 ∧
      K * ((1 + u) * sin τ) + ringScale u τ * ((1 + u) * cos τ) = 0 := by
    fin_cases i
    · exact ⟨ha.unique (hd 1), hb.unique (hd 2)⟩
    · exact ⟨ha.unique (hd 2), hb.unique (hd 0)⟩
    · exact ⟨ha.unique (hd 0), hb.unique (hd 1)⟩
  obtain ⟨e1, e2⟩ := key
  have : ringScale u τ * (1 + u) = 0 := by
    linear_combination cos τ * e2 - (1 + u) * sin τ * e1 -
      ringScale u τ * (1 + u) * sin_sq_add_cos_sq τ
  exact (mul_pos (ringScale_pos hu τ) (by linarith [hu.1])).ne' this

/-- The rings of one time are simple and disjoint. -/
theorem ringStretch_injective {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : Fin 3) (s t : ℝ)
    (h : ringStretch u i s = ringStretch u j t) : i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hu1 : 0 < 1 + u := by linarith [hu.1]
  have hpl : planePoint i (ringScale u (ringParam u i s) * cos (ringParam u i s))
      (ringScale u (ringParam u i s) * ((1 + u) * sin (ringParam u i s))) =
      planePoint j (ringScale u (ringParam u j t) * cos (ringParam u j t))
      (ringScale u (ringParam u j t) * ((1 + u) * sin (ringParam u j t))) :=
    funext fun k => by rw [← ringStretch_apply, ← ringStretch_apply, h]
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨e1, e2⟩ := planePoint_injective i hpl
    set a := ringParam u i s with ha
    set b := ringParam u i t with hb
    have es : ringScale u a * sin a = ringScale u b * sin b :=
      mul_left_cancel₀ hu1.ne' (by linear_combination e2)
    have hk : ringScale u a = ringScale u b := by
      refine (pow_left_inj₀ (ringScale_pos hu a).le (ringScale_pos hu b).le two_ne_zero).1 ?_
      linear_combination (ringScale u a * sin a + ringScale u b * sin b) * es +
        (ringScale u a * cos a + ringScale u b * cos b) * e1 -
        ringScale u a ^ 2 * sin_sq_add_cos_sq a + ringScale u b ^ 2 * sin_sq_add_cos_sq b
    rw [hk] at es e1
    obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ (ringScale_pos hu b).ne' e1)
      (mul_left_cancel₀ (ringScale_pos hu b).ne' es)
    exact ⟨rfl, k, by rw [← hk, ha, hb, ringParam, ringParam]; ring⟩
  · exfalso
    have hsep : ∀ a b, ringScale u a * cos a = 0 → ringScale u b * ((1 + u) * sin b) = 0 →
        ringScale u a * ((1 + u) * sin a) = ringScale u b * cos b → False := by
      intro a b hp hq hr
      have hc : cos a = 0 := (mul_eq_zero.1 hp).resolve_left (ringScale_pos hu a).ne'
      have hs : sin b = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 hq).resolve_left
        (ringScale_pos hu b).ne')).resolve_left hu1.ne'
      have hsa : sin a ^ 2 = 1 := by
        have := sin_sq_add_cos_sq a; rw [hc] at this; linarith
      have hcb : cos b ^ 2 = 1 := by
        have := sin_sq_add_cos_sq b; rw [hs] at this; linarith
      have ea : ringRadius a = √2 := by simp [ringRadius, hc, hsa]
      have eb : ringRadius b = √(1 / 2) := by simp [ringRadius, hs, hcb]
      have hlt : √(1 / 2 : ℝ) < √2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h1 : (ringScale u a * ((1 + u) * sin a)) ^ 2 = (ringScale u a * (1 + u)) ^ 2 := by
        rw [← mul_assoc, mul_pow, hsa, mul_one]
      have h2 : (ringScale u b * cos b) ^ 2 = ringScale u b ^ 2 := by rw [mul_pow, hcb, mul_one]
      rw [hr, h2] at h1
      have h3 := (pow_left_inj₀ (ringScale_pos hu b).le
        (mul_nonneg (ringScale_pos hu a).le hu1.le) two_ne_zero).1 h1
      simp only [ringScale, ea, eb] at h3
      rcases eq_or_lt_of_le hu.1 with rfl | hu'
      · norm_num at h3 hlt
        linarith
      · have hA := ringScale_pos hu a
        simp only [ringScale, ea] at hA
        nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 hlt.le), mul_pos hu' hA]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hsep _ _ (congrFun hpl 1) (congrFun hpl 0).symm (congrFun hpl 2)
      | exact hsep _ _ (congrFun hpl 1).symm (congrFun hpl 0) (congrFun hpl 2).symm
      | exact hsep _ _ (congrFun hpl 2) (congrFun hpl 1).symm (congrFun hpl 0)
      | exact hsep _ _ (congrFun hpl 2).symm (congrFun hpl 1) (congrFun hpl 0).symm
      | exact hsep _ _ (congrFun hpl 0) (congrFun hpl 2).symm (congrFun hpl 1)
      | exact hsep _ _ (congrFun hpl 0).symm (congrFun hpl 2) (congrFun hpl 1).symm

/-- The last stage of the stretching as a link. -/
def stretchedRings : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Link.ofContDiff (ringStretch 1)
    (fun i => (contDiff_ringStretch i).comp (contDiff_const.prodMk contDiff_id))
    (fun i => periodic_ringStretch _ i)
    (fun i t => deriv_ringStretch_ne_zero ⟨zero_le_one, le_rfl⟩ i t)
    (ringStretch_injective ⟨zero_le_one, le_rfl⟩)

/-- The projected model is isotopic to the stretched rings. -/
theorem isotopicB_ovalLink_stretchedRings : (ovalLink 0).IsotopicB stretchedRings := by
  refine Link.isotopic_of_curveFamily _ _ ringStretch contDiff_ringStretch
    (fun u _ i => periodic_ringStretch u i) (fun u hu i t => deriv_ringStretch_ne_zero hu i t)
    (fun u hu => ringStretch_injective hu) (fun i t => ?_) fun i t => rfl
  have hc : ovalLink 0 i t = linkedOval 0 i t := by simp [ovalLink]
  rw [hc]
  ext k
  rw [ringStretch_apply, linkedOval_apply]
  fin_cases i <;> fin_cases k <;>
    simp [diagonalCoord, planePoint, ovalFst, ovalSnd, ovalScale, directionFst, directionSnd,
      ovalParam, ringParam, ringScale, ringRadius, cos_sq_add_sin_sq]

/-- The three ellipses `(2 cos t, sin t, 0)`, `(0, 2 cos t, sin t)`, `(sin t, 0, 2 cos t)` are the
Borromean rings. -/
theorem isBorromeanRings_borromeanEllipses : borromeanEllipses.toSphere.IsBorromeanRings := by
  have hdet : 0 < (!![0, 1, 0; 1, 0, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).det := by
    simp [Matrix.det_fin_three]
  have h1 : stretchedRings.IsotopicB
      ((borromeanEllipses.reindex (Equiv.swap 0 2)).reorient ![false, false, true]) := by
    refine Link.fixesIsotopyClasses_toLin_of_det_pos
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hdet _ _ fun i t => ?_
    show ringStretch 1 i t = _
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [ringStretch_apply, ringScale, ringParam, planePoint, Matrix.toLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three, borromeanEllipse, Link.flip, cos_add_pi_div_two,
        sin_add_pi_div_two, cos_sub_pi_div_two, sin_sub_pi_div_two, Equiv.swap_apply_def, mul_comm,
            one_add_one_eq_two, ← sub_eq_add_neg]
  have h2 := (isotopicB_ovalLink_stretchedRings.trans h1).symm.toSphere
  rw [toSphere_ovalLink_zero, Link.toSphere_reorient, Link.toSphere_reindex] at h2
  exact ⟨_, _, h2⟩

end Knot

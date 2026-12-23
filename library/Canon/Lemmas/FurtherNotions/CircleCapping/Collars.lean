/-
Annuli at the ends of a surface and collars of boundary circles.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.FurtherNotions.CircleCapping.Model
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Squeeze

/-!
# Annuli and collars

A half disc that is alone on its boundary circle lies in a collar of this circle. Outside the half
disc the collar is an annulus at an end of the surface without the half discs, and every such
annulus comes from a collar.

## Main results

* `FurtherNotions.CircleCapping.IsCollars.isAnnuli`
* `FurtherNotions.CircleCapping.IsAnnuli.exists_isCollars`
-/

open Set Filter Topology Function Manifold Complex OpenClosedTFT StatementNotions.OpenModuli BordismB
open Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

section Orientation

theorem hasDerivAt_cayley {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivAt cayley (2 * focus * I / (z + focus * I) ^ 2) z := by
  have h := add_focus_ne_zero hz
  refine (((hasDerivAt_id z).sub_const _).div ((hasDerivAt_id z).add_const _) h).congr_deriv ?_
  simp only [id]
  congr 1
  ring

/-- The round coordinate of the half-plane reverses orientation. -/
theorem preservesAt_cayley (x : EuclideanHalfSpace 2) :
    planeOrientation.PreservesAt (-PlanarDomain.planeOrientation)
      (fun x : EuclideanHalfSpace 2 => cayley (toComplex x.1)) x := by
  have hd := hasDerivAt_cayley (z := toComplex x.1) x.2
  set c : ℂ := 2 * focus * I / (toComplex x.1 + focus * I) ^ 2 with hc
  have hc0 : c ≠ 0 := div_ne_zero (by simp [focus_pos.ne'])
    (pow_ne_zero 2 (add_focus_ne_zero (z := toComplex x.1) x.2))
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x : EuclideanHalfSpace 2 => cayley (toComplex x.1)) x
      ((c • ContinuousLinearMap.id ℝ ℂ) ∘L
        (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) := by
    have h2 : HasFDerivAt (fun v => cayley (toComplex v)) ((c • ContinuousLinearMap.id ℝ ℂ) ∘L
        (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) x.1 := by
      have h3 : HasFDerivAt cayley (c • ContinuousLinearMap.id ℝ ℂ) (toComplex x.1) := by
        refine hd.complexToReal_fderiv.congr_fderiv ?_
        ext
        simp
      exact h3.comp x.1 (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt
    exact h2.hasMFDerivAt.comp x (𝓡∂ 2).hasMFDerivAt
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 2) (by simp)
    finrank_real_complex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis basisOneI
    (Basis.orientation_reindex _ _).symm (PlanarDomain.planeOrientation_toFun _) ?_
  rw [h1.mfderiv]
  refine (PlanarDomain.basisOneI_det _).trans_lt ?_
  have e0 : toComplex ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0) = I := by
    rw [toComplex_apply]
    simp [Complex.ext_iff]
  have e1 : toComplex ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1) = 1 := by
    rw [toComplex_apply]
    simp [Complex.ext_iff]
  have key : ((starRingEnd ℂ) (c * toComplex ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0)) *
      (c * toComplex ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1))).im < 0 := by
    rw [e0, e1, map_mul, conj_I, mul_one, mul_right_comm, ← normSq_eq_conj_mul_self]
    simpa using hc0
  exact key

/-- The round coordinate of the cylinder reverses orientation. -/
theorem preservesAt_roundPoint (q : Cylinder) :
    (halfLine.prod circle.orientation).PreservesAt (-PlanarDomain.planeOrientation)
      roundPoint q := by
  obtain ⟨t, w⟩ := q
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  have ht : 0 < 1 + 2 * focus / (9 - focus) * halfLineCoord t := by
    have := mul_nonneg coeff_pos.le (halfLineCoord_nonneg t)
    linarith
  set A : ℝ := 2 * focus / (9 - focus)
  set u : ℝ := 1 + A * halfLineCoord t
  have hr : HasDerivAt roundRadius (-(A / (2 * √u)) / √u ^ 2) (halfLineCoord t) := by
    have h1 : HasDerivAt (fun t => 1 + A * t) A (halfLineCoord t) := by
      simpa using ((hasDerivAt_id (halfLineCoord t)).const_mul A).const_add 1
    exact (h1.sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne'
  set r' : ℝ := -(A / (2 * √u)) / √u ^ 2
  have hr' : r' < 0 := by
    have h1 := Real.sqrt_pos.2 ht
    have h2 : 0 < A := coeff_pos
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine PlanarDomain.preservesAt_neg_of_im_neg
    (G := fun q : ℝ × ℝ => (roundRadius q.1 : ℂ) * exp (q.2 * I))
    (u := r' * exp (θ * I)) (v := roundRadius (halfLineCoord t) * (I * exp (θ * I))) t θ
    (contMDiff_roundPoint.mdifferentiableAt (by simp)) (fun q => ?_) ?_ ?_
  · simp [roundPoint, Circle.coe_exp]
  · have h1 : HasFDerivAt (fun q : ℝ × ℝ => (roundRadius q.1 : ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (r' : ℂ)) (halfLineCoord t, θ) := by
      refine (ofRealCLM.hasFDerivAt.comp (halfLineCoord t, θ)
        (hr.hasFDerivAt.comp (halfLineCoord t, θ) hasFDerivAt_fst)).congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => exp (q.2 * I))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * exp (θ * I))) (halfLineCoord t, θ) := by
      have h3 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ) * I)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight I) (halfLineCoord t, θ) := by
        refine ((ofRealCLM.hasFDerivAt.comp (halfLineCoord t, θ) hasFDerivAt_snd).mul_const
          I).congr_fderiv ?_
        ext <;> simp
      refine h3.cexp.congr_fderiv ?_
      ext <;> simp [mul_comm]
    refine (h1.mul h2).congr_fderiv ?_
    ext <;> simp [mul_comm]
  · have h1 : (starRingEnd ℂ) (r' * exp (θ * I)) * (roundRadius (halfLineCoord t) *
        (I * exp (θ * I))) = ((r' * roundRadius (halfLineCoord t) * normSq (exp (θ * I)) : ℝ) : ℂ) *
          I := by
      push_cast
      rw [normSq_eq_conj_mul_self, map_mul, conj_ofReal]
      ring
    rw [h1, im_ofReal_mul, I_im, mul_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr'
      (roundRadius_pos (halfLineCoord_nonneg _))) (normSq_pos.2 (exp_ne_zero _))

/-- The cylindrical coordinates preserve orientation. -/
theorem preservesAt_cylinderPoint {x : EuclideanHalfSpace 2} (hx : toComplex x.1 ≠ focus * I) :
    planeOrientation.PreservesAt (halfLine.prod circle.orientation)
      (fun x : EuclideanHalfSpace 2 => cylinderPoint (toComplex x.1)) x := by
  have h := preservesAt_roundPoint (cylinderPoint (toComplex x.1))
  refine Manifold.Orientation.PreservesAt.of_comp_left (M' := EuclideanHalfSpace 1 × circle.carrier)
    (f := fun x : EuclideanHalfSpace 2 => cylinderPoint (toComplex x.1)) h
    ((preservesAt_cayley x).congr_of_eventuallyEq ?_)
    (contMDiff_roundPoint.mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_cylinderPoint hx).mdifferentiableAt (by simp))
  filter_upwards [(toComplex.continuous.comp continuous_subtype_val).continuousAt.eventually_ne hx]
    with y hy
  exact (roundPoint_cylinderPoint y.2 hy).symm

end Orientation

section HalfDisc

theorem im_toComplex_nonneg (x : EuclideanHalfSpace 2) : 0 ≤ (toComplex x.1).im := x.2

/-- The half-turn of the cylinder. -/
def turn : Diffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) Cylinder Cylinder ∞ where
  toFun q := (q.1, Circle.exp Real.pi * q.2)
  invFun q := (q.1, Circle.exp Real.pi * q.2)
  left_inv q := Prod.ext rfl (by simp [← mul_assoc, ← Circle.exp_add, ← two_mul])
  right_inv q := Prod.ext rfl (by simp [← mul_assoc, ← Circle.exp_add, ← two_mul])
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_const.mul contMDiff_snd)

theorem roundPoint_turn (q : Cylinder) : roundPoint (turn q) = -roundPoint q := by
  show (roundRadius (halfLineCoord q.1) : ℂ) * (Circle.exp Real.pi * q.2 : Circle) = _
  rw [Circle.coe_mul, Circle.coe_exp, exp_pi_mul_I, roundPoint, neg_one_mul, mul_neg]

/-- Contraction by the factor `2`. -/
abbrev halve : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) ∞ :=
  dilation (t := 1 / 2) (by norm_num)

theorem lt_focus : 8 < focus := by
  nlinarith [focus_sq, focus_pos]

theorem ne_focus {z : ℂ} (h : ‖z‖ ≠ focus) : z ≠ focus * I := fun e => h <| by
  rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg focus_pos.le]

theorem toComplex_dilate_halfTurn (y : EuclideanHalfSpace 2) :
    toComplex (dilate (halfTurn y)).1 = -160 / toComplex y.1 := by
  rw [coe_dilation, map_smul, toComplex_halfTurn, real_smul, ← mul_div_assoc]
  norm_num

/-- The half-turn of the half-plane is one of the cylinder. -/
theorem cylinderPoint_halfTurn {y : EuclideanHalfSpace 2} (h0 : y.1 ≠ 0) (hy : ‖y.1‖ < 16) :
    cylinderPoint (toComplex (dilate (halfTurn y)).1) =
      turn (cylinderPoint (toComplex (halve y).1)) := by
  have hz : 0 < ‖toComplex y.1‖ := by
    rw [norm_toComplex]
    exact norm_pos_iff.2 h0
  have hz' : ‖toComplex y.1‖ < 16 := by rwa [norm_toComplex]
  have h1 : toComplex (halve y).1 = toComplex y.1 / 2 := by
    rw [coe_dilation, map_smul, real_smul]
    push_cast
    ring
  have h2 : toComplex (halve y).1 ≠ focus * I := ne_focus (by
    rw [h1, norm_div, RCLike.norm_two]
    linarith [lt_focus])
  have h3 : toComplex (dilate (halfTurn y)).1 ≠ focus * I := ne_focus (by
    rw [toComplex_dilate_halfTurn, norm_div, norm_neg]
    refine (focus_lt.trans ?_).ne'
    rw [lt_div_iff₀ hz]
    norm_num
    linarith)
  refine roundPoint_injective ?_
  rw [roundPoint_turn, roundPoint_cylinderPoint (dilate (halfTurn y)).2 h3,
    roundPoint_cylinderPoint (halve y).2 h2, cayley, cayley, ← neg_div,
    div_eq_div_iff (add_focus_ne_zero (dilate (halfTurn y)).2) (add_focus_ne_zero (halve y).2), h1,
    toComplex_dilate_halfTurn]
  have h4 : (focus : ℂ) ^ 2 = 80 := by exact_mod_cast focus_sq
  have h5 : toComplex y.1 ≠ 0 := norm_pos_iff.1 hz
  field_simp
  ring_nf
  simp only [I_sq, h4]
  ring

theorem exists_squeeze : ∃ q : EuclideanHalfSpace 2 → EuclideanHalfSpace 2,
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ q ∧ Injective q ∧
      planeOrientation.Preserves planeOrientation q ∧ range q = {y | ‖y.1‖ < 16} ∧
      (∀ y, ‖y.1‖ ≤ 12 → q y = y) ∧ ∀ y, 12 < ‖y.1‖ → 12 < ‖(q y).1‖ :=
  exists_halfPlaneSqueeze (by norm_num) (by norm_num)

/-- A half-plane chart of the cylinder at the point at infinity. -/
def halfDisc (y : EuclideanHalfSpace 2) : Cylinder :=
  turn (cylinderPoint (toComplex (halve (exists_squeeze.choose y)).1))

theorem norm_half (y : EuclideanHalfSpace 2) :
    ‖toComplex (halve y).1‖ = ‖y.1‖ / 2 := by
  rw [norm_toComplex, coe_dilation, norm_smul]
  norm_num
  ring

theorem norm_half_squeeze_lt (y : EuclideanHalfSpace 2) :
    ‖toComplex (halve (exists_squeeze.choose y)).1‖ < 8 := by
  have h : ‖(exists_squeeze.choose y).1‖ < 16 :=
    exists_squeeze.choose_spec.2.2.2.1.le (mem_range_self y)
  rw [norm_half]
  linarith

theorem isLocalDiffeomorph_halfDisc :
    IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ halfDisc := fun y =>
  IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ (exists_squeeze.choose_spec.1 y)
      (halve.isLocalDiffeomorph _))
    (isLocalDiffeomorphAt_cylinderPoint (ne_focus ((norm_half_squeeze_lt y).trans lt_focus).ne)))
    (turn.isLocalDiffeomorph _)

theorem cylinderPoint_injOn {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (hz' : z ≠ focus * I)
    (hw' : w ≠ focus * I) (h : cylinderPoint z = cylinderPoint w) : z = w := by
  rw [← planePoint_cylinderPoint hz hz', h, planePoint_cylinderPoint hw hw']

theorem injective_halfDisc : Injective halfDisc := fun y y' h =>
  exists_squeeze.choose_spec.2.1 (halve.injective (Subtype.ext (toComplex.injective
    (cylinderPoint_injOn (halve _).2 (halve _).2
      (ne_focus ((norm_half_squeeze_lt y).trans lt_focus).ne)
      (ne_focus ((norm_half_squeeze_lt y').trans lt_focus).ne) (turn.injective h)))))

/-- The chart at infinity in the coordinates of the half-plane. -/
theorem halfDisc_eq {y : EuclideanHalfSpace 2} (h0 : y.1 ≠ 0) (hy : ‖y.1‖ ≤ 12) :
    halfDisc y = cylinderPoint (toComplex (dilate (halfTurn y)).1) := by
  rw [halfDisc, exists_squeeze.choose_spec.2.2.2.2.1 y hy, cylinderPoint_halfTurn h0 (by linarith)]

theorem height_lt_iff {z : ℂ} (h : z ≠ focus * I) (t : ℝ) :
    height z < t ↔ 2 * (9 - focus) * z.im < t * normSq (z - focus * I) :=
  div_lt_iff₀ (normSq_pos.2 (sub_focus_ne_zero h))

theorem normSq_sub_focus (z : ℂ) :
    normSq (z - focus * I) = ‖z - 9 * I‖ ^ 2 - 1 + 2 * (9 - focus) * z.im := by
  have h := focus_sq
  rw [← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp
  nlinarith

/-- The points below height `1` lie outside the disc of radius `1` about `9 i`. -/
theorem height_lt_one_iff {z : ℂ} (h : z ≠ focus * I) : height z < 1 ↔ 1 < ‖z - 9 * I‖ := by
  rw [height_lt_iff h, one_mul, normSq_sub_focus, lt_add_iff_pos_left, sub_pos,
    one_lt_sq_iff₀ (norm_nonneg _)]

/-- The points just above height `1` lie outside the discs of radius less than `1` about `9 i`. -/
theorem exists_height_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ T > 1, ∀ z : ℂ, z ≠ focus * I → height z < T → ρ < ‖z - 9 * I‖ := by
  have hD : 0 < 2 * (9 - focus) * 10 := by linarith [focus_lt]
  have hρ' : 0 < 1 - ρ ^ 2 := by nlinarith
  refine ⟨1 + (1 - ρ ^ 2) / (2 * (9 - focus) * 10), lt_add_of_pos_right _ (div_pos hρ' hD),
    fun z hz h => ?_⟩
  by_contra! h1
  rw [height_lt_iff hz, normSq_sub_focus] at h
  have h2 : z.im ≤ 10 := by
    have h3 := (abs_le.1 (abs_im_le_norm (z - 9 * I))).2
    simp at h3
    linarith
  have h3 : ‖z - 9 * I‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  set ε := (1 - ρ ^ 2) / (2 * (9 - focus) * 10)
  have hε : ε * (2 * (9 - focus) * 10) = 1 - ρ ^ 2 := div_mul_cancel₀ _ hD.ne'
  have hε0 : 0 < ε := div_pos hρ' hD
  have h4 : ε * (2 * (9 - focus) * z.im) ≤ ε * (2 * (9 - focus) * 10) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith [focus_lt])) hε0.le
  nlinarith

theorem toComplex_sub (x : EuclideanHalfSpace 2) : ‖toComplex x.1 - 9 * I‖ = ‖x.1 - !₂[9, 0]‖ := by
  rw [← norm_toComplex, map_sub, toComplex_apply !₂[9, 0]]
  congr 2
  simp [Complex.ext_iff]

theorem height_halfDisc_lt {y : EuclideanHalfSpace 2} (hy : ‖y.1‖ ≤ 12) :
    halfLineCoord (halfDisc y).1 < 1 := by
  have h1 := norm_half_squeeze_lt y
  have h2 : halfLineCoord (halfDisc y).1 = height (toComplex (halve y).1) := by
    rw [halfDisc, exists_squeeze.choose_spec.2.2.2.2.1 y hy]
    exact halfLineCoord_mk_of_nonneg (height_nonneg (halve y).2)
  have h3 := norm_half y
  rw [h2, height_lt_one_iff (ne_focus (by linarith [lt_focus]))]
  have h4 := norm_sub_norm_le (9 * I) (toComplex (halve y).1)
  rw [norm_sub_rev] at h4
  have h5 : ‖(9 * I : ℂ)‖ = 9 := by simp
  linarith

theorem ne_focus_of_mem_annulus {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ annulus ρ) : toComplex x.1 ≠ focus * I := fun h => by
  have h1 : ρ < ‖(focus : ℂ) * I - 9 * I‖ := by
    rw [← h, toComplex_sub]
    exact hx.1
  have h2 : ((focus : ℂ) * I - 9 * I) = ((focus - 9 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h2, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonpos (by linarith [focus_lt])] at h1
  nlinarith [focus_sq, focus_pos]

/-- The annuli lie below height `1`. -/
theorem height_cylinderPoint_lt {x : EuclideanHalfSpace 2} (hx : x ∈ annulus 1) :
    halfLineCoord (cylinderPoint (toComplex x.1)).1 < 1 := by
  refine (halfLineCoord_mk_of_nonneg (height_nonneg x.2)).trans_lt
    ((height_lt_one_iff (ne_focus_of_mem_annulus (by norm_num) hx)).2 ?_)
  rw [toComplex_sub]
  exact hx.1

/-- The chart at infinity is centred there. -/
theorem halfDisc_zero {y : EuclideanHalfSpace 2} (hy : y.1 = 0) : halfDisc y = infty := by
  rw [← roundPoint_eq_one_iff, halfDisc, exists_squeeze.choose_spec.2.2.2.2.1 y (by simp [hy]),
    roundPoint_turn, roundPoint_cylinderPoint (halve y).2 (ne_focus (by
      rw [norm_half, hy]
      simp [focus_pos.ne])), coe_dilation, hy]
  have h : (focus : ℂ) * I ≠ 0 := by simp [focus_pos.ne']
  rw [smul_zero, map_zero, cayley, zero_sub, zero_add, neg_div, neg_neg, div_self h]

theorem cylinderPoint_ne_infty {z : ℂ} (hz : 0 ≤ z.im) (h : z ≠ focus * I) :
    cylinderPoint z ≠ infty := fun e => by
  rw [← roundPoint_eq_one_iff, roundPoint_cylinderPoint hz h, cayley,
    div_eq_one_iff_eq (add_focus_ne_zero hz)] at e
  have h1 := congrArg im e
  simp at h1
  linarith [focus_pos]

theorem halfDisc_ne {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) {x y : EuclideanHalfSpace 2} (hx : x ∈ annulus ρ)
    (hy : ‖y.1‖ ≤ 1) : halfDisc y ≠ cylinderPoint (toComplex x.1) := fun h => by
  have hx' := ne_focus_of_mem_annulus hρ hx
  rcases eq_or_ne y.1 0 with h0 | h0
  · exact cylinderPoint_ne_infty x.2 hx' (h ▸ halfDisc_zero h0)
  · have h1 := norm_dilate_halfTurn y
    have h2 : 160 ≤ 160 / ‖y.1‖ := (le_div_iff₀ (norm_pos_iff.2 h0)).2 (by linarith)
    have h3 : toComplex (dilate (halfTurn y)).1 ≠ focus * I := ne_focus (by
      rw [norm_toComplex, h1]
      linarith [focus_lt])
    rw [halfDisc_eq h0 (hy.trans (by norm_num))] at h
    have h4 := toComplex.injective (cylinderPoint_injOn (im_toComplex_nonneg _) x.2 h3 hx' h)
    rw [h4] at h1
    linarith [hx.2]

/-- The chart at infinity preserves orientation. -/
theorem preserves_halfDisc :
    planeOrientation.Preserves (halfLine.prod circle.orientation) halfDisc := fun y => by
  have h0 : (edgePoint 1).1 ≠ 0 := norm_pos_iff.1 (by rw [norm_edgePoint]; norm_num)
  have h1 : ‖(edgePoint 1).1‖ < 12 := by
    rw [norm_edgePoint]
    norm_num
  have hx : toComplex (dilate (halfTurn (edgePoint 1))).1 ≠ focus * I := ne_focus (by
    rw [norm_toComplex, norm_dilate_halfTurn, norm_edgePoint]
    norm_num
    linarith [focus_lt])
  have h2 := (isLocalDiffeomorphAt_halfTurn h0).mdifferentiableAt (by simp)
  have h3 := (dilate.isLocalDiffeomorph (halfTurn (edgePoint 1))).mdifferentiableAt (by simp)
  have h4 : planeOrientation.PreservesAt (halfLine.prod circle.orientation) halfDisc
      (edgePoint 1) := by
    refine ((preservesAt_cylinderPoint hx).comp (f := dilate ∘ halfTurn)
      ((preservesAt_dilation _ _).comp (preservesAt_halfTurn h0) h3 h2)
      ((isLocalDiffeomorphAt_cylinderPoint hx).mdifferentiableAt (by simp))
      (h3.comp _ h2)).congr_of_eventuallyEq ?_
    have hc : Continuous fun y : EuclideanHalfSpace 2 => y.1 := continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually_ne h0, hc.norm.continuousAt.eventually_lt_const h1]
      with y hy hy'
    exact (halfDisc_eq hy hy'.le).symm
  exact h4.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
    (fun y _ => isLocalDiffeomorph_halfDisc y) (mem_univ _) (mem_univ y)

/-- The coordinates of the half-plane and the chart at infinity cover the cylinder. -/
theorem exists_eq {T ρ : ℝ} (hT : ∀ z : ℂ, z ≠ focus * I → height z < T → ρ < ‖z - 9 * I‖)
    {q : Cylinder} (hq : halfLineCoord q.1 < T) : (∃ y, ‖y.1‖ ≤ 1 ∧ halfDisc y = q) ∨
      ∃ x ∈ annulus ρ, cylinderPoint (toComplex x.1) = q := by
  rcases eq_or_ne q infty with rfl | hqi
  · refine .inl ⟨edgePoint 0, ?_, halfDisc_zero (norm_eq_zero.1 ?_)⟩ <;> rw [norm_edgePoint] <;>
      norm_num
  have hz := planePoint_ne hqi
  have hzq := cylinderPoint_planePoint hqi
  obtain ⟨x, hx⟩ : ∃ x : EuclideanHalfSpace 2, toComplex x.1 = planePoint q :=
    ⟨⟨toComplex.symm (planePoint q), planePoint_im_nonneg q⟩, toComplex.apply_symm_apply _⟩
  rw [← hx] at hz hzq
  have h1 : ρ < ‖x.1 - !₂[9, 0]‖ := by
    rw [← toComplex_sub]
    refine hT _ hz ?_
    rw [← hzq] at hq
    exact (halfLineCoord_mk_of_nonneg (height_nonneg x.2)).symm.trans_lt hq
  rcases lt_or_ge ‖x.1‖ 160 with h2 | h2
  · exact .inr ⟨x, ⟨h1, h2⟩, hzq⟩
  have h3 : (dilate.symm x).1 ≠ 0 := fun h => by
    have h4 : ‖(dilate (dilate.symm x)).1‖ = ‖(20 : ℝ) • (dilate.symm x).1‖ := rfl
    rw [dilate.apply_symm_apply, h, smul_zero, norm_zero] at h4
    linarith
  have h4 : dilate (halfTurn (halfTurn (dilate.symm x))) = x := by
    rw [halfTurn_halfTurn h3, dilate.apply_symm_apply]
  have h5 := norm_dilate_halfTurn (halfTurn (dilate.symm x))
  rw [h4] at h5
  have h6 : 0 < ‖(halfTurn (dilate.symm x)).1‖ := by
    rw [norm_halfTurn]
    exact div_pos (by norm_num) (norm_pos_iff.2 h3)
  have h7 : ‖(halfTurn (dilate.symm x)).1‖ ≤ 1 := by
    rw [eq_div_iff h6.ne'] at h5
    nlinarith
  exact .inl ⟨_, h7, by rw [halfDisc_eq (norm_pos_iff.1 h6) (h7.trans (by norm_num)), h4, hzq]⟩

end HalfDisc

variable {ι κ : Type} {M : CappedSurface ι} {s : κ → ι} {R ρ : ℝ} {c : κ → Cylinder → M.carrier}
  {g : κ → EuclideanHalfSpace 2 → M.carrier}

/-- **Collars that extend the half discs in the standard way contain annuli.** -/
theorem IsCollars.isAnnuli (hc : IsCollars M s 8 R c) (hR : 8 < R)
    (h : ∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y) :
    IsAnnuli M.orientation R (1 / 2) M.cap s (fun k x => c k (cylinderPoint (toComplex x.1))) ∧
      ∀ k, ∀ x ∈ annulus (1 / 2), c k (cylinderPoint (toComplex x.1)) ∈ M.opened := by
  have key : ∀ k k', ∀ q q', c k q = c k' q' → k = k' ∧ q = q' := fun k k' q q' hq => by
    have hk : k = k' := by
      by_contra hk
      exact disjoint_left.1 (hc.disjoint hk) ⟨q, rfl⟩ ⟨q', hq.symm⟩
    subst hk
    exact ⟨rfl, hc.injective k hq⟩
  refine ⟨⟨fun k x hx => ?_, fun k x hx => ?_, fun k k' x hx x' hx' hxx => ?_, fun k z h1 h2 => ?_,
    fun k x hx i hi z h1 h2 hz => ?_⟩, fun k x hx => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_cylinderPoint (ne_focus_of_mem_annulus le_rfl hx))
      (hc.isLocalDiffeomorph k _)
  · have hx' := ne_focus_of_mem_annulus le_rfl hx
    exact (hc.preserves k _).comp (preservesAt_cylinderPoint hx')
      ((hc.isLocalDiffeomorph k _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_cylinderPoint hx').mdifferentiableAt (by simp))
  · obtain ⟨h1, h2⟩ := key _ _ _ _ hxx
    exact ⟨h1, Subtype.ext (toComplex.injective (cylinderPoint_injOn x.2 x'.2
      (ne_focus_of_mem_annulus le_rfl hx) (ne_focus_of_mem_annulus le_rfl hx') h2))⟩
  · rw [← h k z h2, halfDisc_eq (norm_pos_iff.1 (one_pos.trans h1)) (h2.trans (by norm_num))]
  · exact hc.notMem k i hi z h2.le ⟨_, hz⟩
  · simp only [CappedSurface.opened, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
    intro i y hy hyx
    by_cases hi : i ∈ range s
    · obtain ⟨k', rfl⟩ := hi
      rw [← h k' y (le_trans hy (by norm_num))] at hyx
      exact halfDisc_ne le_rfl hx hy (key _ _ _ _ hyx).2
    · exact hc.notMem k i hi y (le_trans hy (by linarith)) ⟨_, hyx.symm⟩

/-- **Annuli are parts of collars** that extend the half discs in the standard way. -/
theorem IsAnnuli.exists_isCollars (hg : IsAnnuli M.orientation R ρ M.cap s g) (hρ : ρ < 1)
    (hg' : ∀ k, ∀ x ∈ annulus ρ, g k x ∈ M.opened) {R' : ℝ} (hR' : R' < R) :
    ∃ c, IsCollars M s 8 R' c ∧ (∀ k y, ‖y.1‖ ≤ 8 → c k (halfDisc y) = M.cap (s k) y) ∧
      ∀ k, ∀ x ∈ annulus 1, c k (cylinderPoint (toComplex x.1)) = g k x := by
  classical
  obtain ⟨σ, hσρ, hσ, hσ1⟩ : ∃ σ, ρ ≤ σ ∧ 1 / 2 ≤ σ ∧ σ < 1 :=
    ⟨max ρ (1 / 2), le_max_left _ _, le_max_right _ _, max_lt hρ (by norm_num)⟩
  have hA : annulus σ ⊆ annulus ρ := fun x hx => ⟨hσρ.trans_lt hx.1, hx.2⟩
  have hA' : annulus 1 ⊆ annulus σ := fun x hx => ⟨hσ1.trans hx.1, hx.2⟩
  obtain ⟨T, hT, hTσ⟩ := exists_height_lt (by linarith) hσ1
  have hmem : ∀ y : EuclideanHalfSpace 2, 1 < ‖y.1‖ → ‖y.1‖ ≤ 8 →
      dilate (halfTurn y) ∈ annulus σ := fun y => dilate_halfTurn_mem (by linarith)
  -- the map of the cylinder below height `T`
  let F : κ → Cylinder → M.carrier := fun k q =>
    if h : ∃ y, ‖y.1‖ ≤ 1 ∧ halfDisc y = q then M.cap (s k) h.choose
    else g k ⟨toComplex.symm (planePoint q), planePoint_im_nonneg q⟩
  have hF1 : ∀ k, ∀ x ∈ annulus σ, F k (cylinderPoint (toComplex x.1)) = g k x := fun k x hx => by
    have h1 : ¬ ∃ y, ‖y.1‖ ≤ 1 ∧ halfDisc y = cylinderPoint (toComplex x.1) :=
      fun ⟨y, hy, h⟩ => halfDisc_ne hσ hx hy h
    refine (dif_neg h1).trans (congrArg (g k) (Subtype.ext ?_))
    show toComplex.symm _ = x.1
    rw [planePoint_cylinderPoint x.2 (ne_focus_of_mem_annulus hσ hx), toComplex.symm_apply_apply]
  have hF2 : ∀ k y, ‖y.1‖ ≤ 8 → F k (halfDisc y) = M.cap (s k) y := fun k y hy => by
    rcases le_or_gt ‖y.1‖ 1 with h1 | h1
    · have h2 : ∃ y', ‖y'.1‖ ≤ 1 ∧ halfDisc y' = halfDisc y := ⟨y, h1, rfl⟩
      exact (dif_pos h2).trans (congrArg _ (injective_halfDisc h2.choose_spec.2))
    · have h2 := hmem y h1 hy
      rw [halfDisc_eq (norm_pos_iff.1 (one_pos.trans h1)) (hy.trans (by norm_num)), hF1 k _ h2,
        hg.eq_end k y h1 hy]
  have hF3 : ∀ k q, halfLineCoord q.1 < T →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (F k) q := fun k q hq => by
    rcases exists_eq hTσ hq with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · refine isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_halfDisc y)
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (M.isLocalDiffeomorph_cap (s k) y) ?_)
      filter_upwards [continuous_subtype_val.norm.continuousAt.eventually_lt_const
        (hy.trans_lt (by norm_num : (1 : ℝ) < 8))] with y' hy'
      exact (hF2 k y' hy'.le).symm
    · refine isLocalDiffeomorphAt_of_comp_right
        (j := fun x : EuclideanHalfSpace 2 => cylinderPoint (toComplex x.1))
        (isLocalDiffeomorphAt_cylinderPoint (ne_focus_of_mem_annulus hσ hx))
        (isLocalDiffeomorphAt_congr_of_eventuallyEq (hg.isLocalDiffeomorphAt k x (hA hx)) ?_)
      filter_upwards [(isOpen_annulus σ).mem_nhds hx] with x' hx'
      exact (hF1 k x' hx').symm
  have hF4 : ∀ k k' q q', halfLineCoord q.1 < T → halfLineCoord q'.1 < T → F k q = F k' q' →
      k = k' ∧ q = q' := fun k k' q q' hq hq' h => by
    have key : ∀ k k' x y, x ∈ annulus σ → ‖y.1‖ ≤ 1 → g k x ≠ M.cap (s k') y :=
      fun k k' x y hx hy h => by
        have h1 := hg' k x (hA hx)
        simp only [CappedSurface.opened, mem_compl_iff, mem_iUnion, mem_image, not_exists,
          not_and] at h1
        exact h1 _ y hy h.symm
    rcases exists_eq hTσ hq with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases exists_eq hTσ hq' with ⟨y', hy', rfl⟩ | ⟨x', hx', rfl⟩
    · rw [hF2 k y (by linarith), hF2 k' y' (by linarith)] at h
      have h1 : s k = s k' := by
        by_contra hk
        exact disjoint_left.1 (M.disjoint_cap hk) ⟨y, rfl⟩ ⟨y', h.symm⟩
      have h2 : dilate (halfTurn (edgePoint 2)) ∈ annulus σ := hmem _
        (by rw [norm_edgePoint]; norm_num) (by rw [norm_edgePoint]; norm_num)
      have h3 : 1 < ‖(edgePoint 2).1‖ ∧ ‖(edgePoint 2).1‖ ≤ 8 := by
        rw [norm_edgePoint]
        norm_num
      have h4 := (hg.eq_of_eq k k' _ (hA h2) _ (hA h2) (by
        rw [hg.eq_end k _ h3.1 h3.2, hg.eq_end k' _ h3.1 h3.2, h1])).1
      rw [← h1] at h
      exact ⟨h4, congrArg halfDisc (M.injective_cap _ h)⟩
    · rw [hF2 k y (by linarith), hF1 k' x' hx'] at h
      exact (key _ _ _ _ hx' hy h.symm).elim
    · rw [hF2 k' y' (by linarith), hF1 k x hx] at h
      exact (key _ _ _ _ hx hy' h).elim
    · rw [hF1 k x hx, hF1 k' x' hx'] at h
      obtain ⟨rfl, rfl⟩ := hg.eq_of_eq _ _ _ (hA hx) _ (hA hx') h
      exact ⟨rfl, rfl⟩
  -- the cylinder is squeezed below height `T`
  let φ : ℝ → ℝ := fun t => 1 + SmoothReparam.shrink (T - 1) (t - 1)
  have hT1 : 0 < T - 1 := sub_pos.2 hT
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.add ((SmoothReparam.contDiff_shrink _).comp (contDiff_id.sub contDiff_const))
  have hφ1 : ∀ t ≤ 1, φ t = t := fun t ht => by
    show 1 + SmoothReparam.shrink _ _ = t
    rw [SmoothReparam.shrink_of_le hT1 (by linarith)]
    ring
  have hφT : ∀ t, φ t < T := fun t => by
    have := SmoothReparam.shrink_lt hT1 (t - 1)
    show 1 + SmoothReparam.shrink _ _ < T
    linarith
  have hφd : ∀ t, 0 < deriv φ t := fun t => by
    rw [deriv_const_add, deriv_comp_sub_const]
    exact SmoothReparam.deriv_shrink_pos hT1 _
  let θ : Cylinder → Cylinder := Prod.map (halfLineMap φ) id
  have hφm := strictMono_of_deriv_pos hφd
  have hθ : ∀ q, halfLineCoord (θ q).1 < T := fun q => by
    have h1 : 0 ≤ φ (halfLineCoord q.1) :=
      (hφ1 0 zero_le_one).symm.trans_le (hφm.monotone (halfLineCoord_nonneg _))
    exact (halfLineCoord_mk_of_nonneg h1).trans_lt (hφT _)
  have hθ1 : ∀ q, halfLineCoord q.1 < 1 → θ q = q := fun q hq =>
    Prod.ext (halfLineMap_eq_self (hφ1 _ hq.le)) rfl
  have hθi : Injective θ :=
    (injective_halfLineMap hφm (hφ1 0 zero_le_one)).prodMap injective_id
  have hcap : ∀ k y, ‖y.1‖ ≤ 8 → F k (θ (halfDisc y)) = M.cap (s k) y := fun k y hy => by
    rw [hθ1 _ (height_halfDisc_lt (hy.trans (by norm_num))), hF2 k y hy]
  have hloc : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ fun q => F k (θ q) :=
    fun k q => IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorph_prodMap_halfLineMap hφ hφd (hφ1 0 zero_le_one) q) (hF3 k _ (hθ q))
  refine ⟨fun k q => F k (θ q), ⟨hloc, fun k q q' h => hθi (hF4 _ _ _ _ (hθ q) (hθ q') h).2,
    fun k q => ?_, fun k k' hk => ?_, fun k => ?_, fun k i hi y hy => ?_⟩, hcap, fun k x hx => ?_⟩
  · have h1 : ((halfLine.prod circle.orientation)).PreservesAt M.orientation (fun q => F k (θ q))
        (halfDisc (edgePoint 0)) := by
      refine (preserves_halfDisc (edgePoint 0)).of_comp_right
        ((M.preserves_cap (s k) (edgePoint 0)).congr_of_eventuallyEq ?_)
        ((hloc k _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_halfDisc _).mdifferentiableAt (by simp))
      filter_upwards [continuous_subtype_val.norm.continuousAt.eventually_lt_const
        (show ‖(edgePoint 0).1‖ < 8 by rw [norm_edgePoint]; norm_num)] with y hy
      exact (hcap k y hy.le).symm
    exact h1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun q _ => hloc k q) (mem_univ _) (mem_univ q)
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    exact hk (hF4 _ _ _ _ (hθ q') (hθ q) h).1.symm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨halfDisc y, height_halfDisc_lt (le_trans hy (by norm_num)), hcap k y hy⟩
  · rintro ⟨q, h⟩
    have h0 : F k (θ q) = M.cap i y := h
    rcases exists_eq hTσ (hθ q) with ⟨y', hy', h1⟩ | ⟨x, hx, h1⟩
    · rw [← h1, hF2 k y' (by linarith)] at h0
      exact disjoint_left.1 (M.disjoint_cap fun h2 => hi ⟨k, h2⟩) ⟨y', rfl⟩ ⟨y, h0.symm⟩
    · rw [← h1, hF1 k x hx] at h0
      rcases le_or_gt ‖y.1‖ 1 with h2 | h2
      · have h3 := hg' k x (hA hx)
        simp only [CappedSurface.opened, mem_compl_iff, mem_iUnion, mem_image, not_exists,
          not_and] at h3
        exact h3 _ y h2 h0.symm
      · exact hg.ne_end k x (hA hx) i hi y h2 (hy.trans_lt hR') h0
  · show F k (θ _) = _
    rw [hθ1 _ (height_cylinderPoint_lt hx), hF1 k x (hA' hx)]

end FurtherNotions.CircleCapping

/-
The boundary of the closed unit disc and its tangent vectors.
-/
import Canon.Lemmas.Links2.Manifold.DomainInterior
import Canon.Lemmas.Links2.MarkedDisc
import Canon.Manifold.PointsInward

/-!
# The boundary of the closed unit disc

The boundary is the unit circle, and its tangent vectors are those perpendicular to the radius.
-/

open Set Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.MarkedDisc

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The boundary of the disc is the unit circle. -/
theorem isBoundaryPoint_iff (x : ClosedBall 2) : (𝓡∂ 2).IsBoundaryPoint x ↔ ‖coord x‖ = 1 := by
  have h : (𝓡∂ 2).IsInteriorPoint x ↔
      x.val ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    DomainInterior.isInteriorPoint_iff_mem_interior _ rfl x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h,
    interior_closedBall _ one_ne_zero, mem_ball_zero_iff, not_lt, ← norm_toComplex]
  exact ⟨(norm_coord_le x).antisymm, ge_of_eq⟩

/-- A vector tangent to the boundary is perpendicular to the radius. -/
theorem inner_eq_zero_of_mem_boundaryTangentSpace {x : ClosedBall 2}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x) :
    inner ℝ (coord x) (dcoord x v) = 0 := by
  let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ((innerSL ℝ (coord x)).comp (dcoord x)).toLinearMap
  have hle : Manifold.boundaryTangentSpace (𝓡∂ 2) x ≤ LinearMap.ker ℓ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ε, hε, p, hp, hb, rfl, rfl⟩
    have h0 : Ioo (-ε) ε ∈ nhds (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) p 0 (mfderiv 𝓘(ℝ) (𝓡∂ 2) p 0) :=
      ((hp.contMDiffAt h0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((contMDiff_coord (p 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    obtain ⟨L, hL, h3⟩ : ∃ L : ℝ →L[ℝ] ℂ,
        L 1 = dcoord (p 0) (mfderiv 𝓘(ℝ) (𝓡∂ 2) p 0 (1 : ℝ)) ∧ HasFDerivAt (coord ∘ p) L 0 :=
      ⟨_, rfl, (h2.comp 0 h1).hasFDerivAt⟩
    have h4 : HasDerivAt (fun t => ‖(coord ∘ p) t‖ ^ 2) 0 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h0 fun t ht => by
          simp only [Function.comp]
          rw [(isBoundaryPoint_iff (p t)).1 (hb t ht), one_pow])
    have h5 := (mul_eq_zero.1 (h3.hasDerivAt.norm_sq.unique h4)).resolve_left two_ne_zero
    rw [hL] at h5
    exact h5
  exact hle hv

/-- The velocity of a path on the boundary is tangent to the boundary. -/
theorem mem_boundaryTangentSpace_of_path {p : ℝ → ClosedBall 2} (hp : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ p)
    (hb : ∀ t, ‖coord (p t)‖ = 1) {x : ClosedBall 2} (h0 : p 0 = x) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : HasDerivAt (fun t => coord (p t)) (dcoord x v) 0) :
    v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x := by
  subst h0
  obtain ⟨L, hL, h⟩ : ∃ L : ℝ →L[ℝ] ℂ,
      L 1 = dcoord (p 0) (mfderiv 𝓘(ℝ) (𝓡∂ 2) p 0 (1 : ℝ)) ∧ HasFDerivAt (coord ∘ p) L 0 :=
    ⟨_, rfl, (((contMDiff_coord (p 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
      ((hp 0).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt⟩
  exact Submodule.subset_span ⟨1, one_pos, p, hp.contMDiffOn, fun t _ =>
    (isBoundaryPoint_iff _).2 (hb t), rfl,
    injective_mfderiv_coord (p 0) (hL.symm.trans (h.hasDerivAt.unique hv))⟩

/-- The tangent vectors of the boundary are those perpendicular to the radius. -/
theorem mem_boundaryTangentSpace_iff {x : ClosedBall 2} (hx : ‖coord x‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) x ↔ inner ℝ (coord x) (dcoord x v) = 0 := by
  refine ⟨inner_eq_zero_of_mem_boundaryTangentSpace, fun h => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, dcoord x v = r * Complex.I * coord x := by
    have h1 : (starRingEnd ℂ (coord x) * dcoord x v).re = 0 := by
      rw [mul_comm, ← Complex.inner, h]
    have h2 : starRingEnd ℂ (coord x) * coord x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx]
      simp
    refine ⟨(starRingEnd ℂ (coord x) * dcoord x v).im, ?_⟩
    have h3 : starRingEnd ℂ (coord x) * dcoord x v =
        (starRingEnd ℂ (coord x) * dcoord x v).im * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (starRingEnd ℂ (coord x) * dcoord x v), h1]
      simp
    rw [← h3]
    linear_combination -(dcoord x v) * h2
  have hn : ∀ t : ℝ, ‖Complex.exp ((r * t : ℝ) * Complex.I) * coord x‖ = 1 := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hx, one_mul]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((r * t : ℝ) * Complex.I) * coord x)
      (dcoord x v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r * t) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    refine ((h1.ofReal_comp.mul_const Complex.I).cexp.mul_const (coord x)).congr_deriv ?_
    simp [hr]
  refine mem_boundaryTangentSpace_of_path (p := fun t => point _ (hn t).le)
    (isSmoothDomain.contMDiff_of_comp (toComplex.symm.contDiff.comp
      ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp).mul contDiff_const)).contMDiff) (fun t => ?_) ?_ ?_
  · rw [coord_point, hn]
  · exact coord_injective (by rw [coord_point]; simp)
  · simpa only [coord_point] using hd

/-- Half of an ellipse in the disc which touches the unit circle at `1` and at `-1`. -/
theorem exists_tangentArc : ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked, c.loop = false ∧
    InjOn c.toFun (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) =
      Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / 2 * Complex.I) ∧
    c.outward 0 ∈ Manifold.boundaryTangentSpace (𝓡∂ 2) (c.toFun 0) := by
  let f : ℝ → ℂ := fun t => Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / 2 * Complex.I
  have hre : ∀ t, (f t).re = Real.cos (Real.pi * t) := fun t => by
    simp [f, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : ∀ t, (f t).im = Real.sin (Real.pi * t) / 2 := fun t => by
    simp [f, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hnorm : ∀ t, ‖f t‖ ^ 2 = 1 - 3 / 4 * Real.sin (Real.pi * t) ^ 2 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    linear_combination Real.sin_sq_add_cos_sq (Real.pi * t)
  have hf : ContDiff ℝ ∞ f := by
    have hl : ContDiff ℝ ∞ fun t : ℝ => Real.pi * t := contDiff_const.mul contDiff_id
    exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hl)).add
      (((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hl)).div_const 2).mul
        contDiff_const)
  have hd : ∀ t, HasDerivAt f
      (-Real.sin (Real.pi * t) * Real.pi + Real.cos (Real.pi * t) * Real.pi / 2 * Complex.I) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h := hl.cos.ofReal_comp.add ((hl.sin.ofReal_comp.div_const 2).mul_const Complex.I)
    exact h.congr_deriv (by push_cast; ring)
  have hsin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * t) := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (mul_lt_of_lt_one_right Real.pi_pos ht.2)
  have hle : ∀ t, ‖f t‖ ≤ 1 := fun t => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hnorm]
    nlinarith [sq_nonneg (Real.sin (Real.pi * t))]
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = -1 := by simp [f]
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨c, hl, hc⟩ : ∃ c : MarkedCurve (𝓡∂ 2) (ClosedBall 2) marked, c.loop = false ∧
      ∀ t ∈ Icc (0 : ℝ) 1, coord (c.toFun t) = f t := by
    refine ⟨arc f hf (fun t ht h => ?_) (fun t _ => hle t) (by simp [h0]) (by simp [h1])
      fun t ht => ?_, rfl, fun t ht => coord_arc ht⟩
    · rw [(hd t).deriv] at h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Real.pi_ne_zero] at hr hi
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    · rw [← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
      nlinarith [hsin t ht]
  refine ⟨c, hl, fun t ht u hu e => ?_, hc, (mem_boundaryTangentSpace_iff ?_ _).2 ?_⟩
  · have h := congrArg Complex.re (((hc t ht).symm.trans (congrArg coord e)).trans (hc u hu))
    rw [hre, hre] at h
    refine mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos ?_ ?_ h)
    · exact ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩
    · exact ⟨mul_nonneg Real.pi_pos.le hu.1, mul_le_of_le_one_right Real.pi_pos.le hu.2⟩
  · rw [hc 0 ht, h0, norm_one]
  · rw [dcoord_outward hl hf hc ht, hc 0 ht, h0, (hd 0).deriv, if_neg zero_ne_one, one_smul,
      Complex.inner]
    simp

end Published2.MarkedDisc

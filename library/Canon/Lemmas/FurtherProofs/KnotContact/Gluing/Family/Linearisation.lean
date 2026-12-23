/-
The linearised equation of a section along a map and of a motion of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family.Twist

/-!
# The linearised equation

The coefficients of the equation for a section along a map and for the slope of a motion have the
derivative at zero from which `linearised` is made.

## Main results

* `KnotContact.Gluing.fderiv_coefficients`: the derivative of the term of order zero.
-/

open Set Metric Topology Filter MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Gluing

open FloerAnalysis (GLUB.Coefficients)
open ScaledHalfPlane (IsMarking scale)

variable {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {u : ℂ → Phase}
  {μ : Measure ℂ} {p : ℝ≥0∞}

/-- The term of order zero is linear in the derivatives of the map. -/
theorem lowTerm_smul (x Y Z : Phase) (τ : ℂ) (v : Vec) (r : ℝ) :
    lowTerm N J x (r • Y) (r • Z) τ v = r • lowTerm N J x Y Z τ v := by
  simp only [lowTerm, map_smul, ← smul_add]

/-- The derivative at zero of the term of order zero. -/
theorem fderiv_coefficients {c : GLUB.Coefficients μ p (Vec × ℂ × ℂ)}
    (hc : IsEquation N J X u (fun _ q => slopeOf ((1 / 2 : ℝ) • q)) c) (hX : IsMarking X) {z : ℂ}
    (hz : z ∈ upperHalf \ X)
    (hb : HasFDerivWithinAt (c.b z) (c.Db z 0) (closedBall 0 c.radius) 0)
    (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0}) (hu : (u z).2 ≠ 0) (hJ : ∀ v, J (u z) (J (u z) v) = -v)
    (hi : (complexFrame J (u z)).IsInvertible) (h : Vec) (q : ℂ × ℂ) :
    c.Db z 0 (h, (2 : ℝ) • q) = (scale X z • (linearTerm N J u z h +
      (Complex.I * q.1 - q.2) • (complexFrame J (u z)).inverse
        (fderivWithin ℝ u upperHalf z Complex.I)), 0) := by
  set r := scale X z
  have hr : r ≠ 0 := (ScaledHalfPlane.scale_pos hX.1 hz.2).ne'
  set Y := fderivWithin ℝ u upperHalf z 1
  set Z := fderivWithin ℝ u upperHalf z Complex.I
  have hball : closedBall (0 : Vec × ℂ × ℂ) c.radius ∈ 𝓝 0 := closedBall_mem_nhds 0 c.radius_pos
  have h0 : HasFDerivAt (c.b z) (c.Db z 0) 0 := hb.hasFDerivAt hball
  -- the derivative in the vector
  have h1 : HasFDerivAt (fun v => (r • lowTerm N J (u z) Y Z Complex.I v, (0 : ℂ × ℂ)))
      ((c.Db z 0).comp (ContinuousLinearMap.inl ℝ Vec (ℂ × ℂ))) 0 := by
    have h2 : HasFDerivAt (fun v => c.b z (v, 0)) _ 0 :=
      HasFDerivAt.comp (g := c.b z) (f := fun v => (v, 0)) 0 h0 (hasFDerivAt_prodMk_left 0 0)
    refine h2.congr_of_eventuallyEq ?_
    have hcont : Continuous fun v : Vec => (v, (0 : ℂ × ℂ)) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually hball] with v hv
    rw [hc.b_eq z hz _ hv, smul_zero, slopeOf_zero, lowTerm_smul]
  have h2 : c.Db z 0 (h, 0) = (r • linearTerm N J u z h, 0) := by
    have h3 : HasFDerivAt (lowTerm N J (u z) Y Z Complex.I) _ 0 :=
      ((((ContinuousLinearMap.fst ℝ Vec (ℂ × ℂ)).hasFDerivAt.comp 0 h1).const_smul
        r⁻¹).congr_of_eventuallyEq (.of_forall fun v => by simp [smul_smul, hr]))
    have h4 := congrArg (fun A : Vec →L[ℝ] ℂ × ℂ => A h) ((ContinuousLinearMap.snd ℝ Vec
      (ℂ × ℂ)).hasFDerivAt.comp 0 h1 |>.unique (hasFDerivAt_const 0 0))
    refine Prod.ext ?_ h4
    rw [linearTerm, h3.fderiv]
    simp [smul_smul, hr]
  -- the derivative in the slope
  have h5 : c.Db z 0 (0, (2 : ℝ) • q) =
      (r • (Complex.I * q.1 - q.2) • (complexFrame J (u z)).inverse Z, 0) := by
    let A : ℂ →L[ℝ] Phase :=
      Complex.reCLM.smulRight (r • Z) + Complex.imCLM.smulRight (J (u z) (r • Z))
    have hA : ∀ τ, turn J (u z) τ (r • Z) = A τ := fun τ => rfl
    have h3 : HasFDerivAt (fun q : ℂ × ℂ => slopeOf ((1 / 2 : ℝ) • q)) _ 0 :=
      HasFDerivAt.comp (g := slopeOf) (f := fun q : ℂ × ℂ => (1 / 2 : ℝ) • q) 0
        (by rw [smul_zero]; exact hasFDerivAt_slopeOf)
        ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ × ℂ)).const_smul (1 / 2 : ℝ))
    have h4 : HasFDerivAt (fun q : ℂ × ℂ => ((complexFrame J (u z)).inverse (r • Y +
        A (slopeOf ((1 / 2 : ℝ) • q))), (0 : ℂ × ℂ))) _ 0 :=
      ((complexFrame J (u z)).inverse.hasFDerivAt.comp 0
        ((A.hasFDerivAt.comp 0 h3).const_add (r • Y))).prodMk (hasFDerivAt_const 0 0)
    have h5 : HasFDerivAt (fun q => c.b z (0, q)) _ 0 :=
      HasFDerivAt.comp (g := c.b z) (f := fun q => (0, q)) 0 h0 (hasFDerivAt_prodMk_right 0 0)
    have h6 := congrArg (fun B : ℂ × ℂ →L[ℝ] Vec × ℂ × ℂ => B ((2 : ℝ) • q))
      (h5.unique (h4.congr_of_eventuallyEq (by
        have hcont : Continuous fun q : ℂ × ℂ => ((0 : Vec), q) := by fun_prop
        filter_upwards [hcont.continuousAt.eventually hball] with q hq
        rw [hc.b_eq z hz _ hq, lowTerm_zero hN hu, hA])))
    refine h6.trans (Prod.ext ?_ rfl)
    have h7 : r • Z = complexFrame J (u z) (r • (complexFrame J (u z)).inverse Z) := by
      rw [map_smul, hi.self_apply_inverse]
    have h8 : (complexFrame J (u z)).inverse (A (Complex.I * q.1 - q.2)) =
        r • (Complex.I * q.1 - q.2) • (complexFrame J (u z)).inverse Z := by
      rw [← hA, h7, ← complexFrame_smul hJ, hi.inverse_apply_self, smul_comm]
    rw [← h8]
    simp
  have h6 : ((h, (2 : ℝ) • q) : Vec × ℂ × ℂ) = (h, 0) + (0, (2 : ℝ) • q) := by simp
  rw [h6, map_add, h2, h5, Prod.mk_add_mk, add_zero, ← smul_add]

end KnotContact.Gluing

end

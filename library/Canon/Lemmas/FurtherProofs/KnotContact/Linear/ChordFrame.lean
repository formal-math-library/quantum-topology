/-
The linearised equation along a chord of the link is given by a path of frames.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Asymptotics
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EndIndex

/-!
# The frame along a chord

The flow of the cylinder over a chord shears the contact planes.  Sheared back, the frame of an
invariant target along the chord gives the term of order zero of the linearised equation.

## Main definitions

* `KnotContact.LinkChord.shear`: the shear along a chord.

## Main results

* `KnotContact.FramedTarget.endTerm_cylinder`: the term of order zero along a chord.
-/

open Set
open scoped RealInnerProductSpace ContDiff
open ScaledHalfPlane (twistTerm)

noncomputable section

namespace KnotContact

/-- A cylindrical structure takes the Reeb field back to the direction of the symplectisation. -/
theorem IsCylindrical.apply_reeb {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : x.2 ≠ 0) : J x (x.2, 0) = -‖x.2‖ • ((0, x.2) : Phase) := by
  have h : ((x.2, 0) : Phase) = ‖x.2‖ • J x (0, x.2) := by
    rw [hJ.apply_radial x hx, Prod.smul_mk, smul_inv_smul₀ (norm_ne_zero_iff.2 hx), smul_zero]
  rw [h, map_smul, hJ.apply_apply x hx, smul_neg, neg_smul]

/-- The derivative of a cylindrical structure on the Reeb field. -/
theorem IsCylindrical.fderiv_apply_reeb {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : ‖x.2‖ = 1) (v : Phase) :
    fderiv ℝ J x v (x.2, 0) =
      -J x (v.2, 0) - ⟪x.2, v.2⟫ • ((0, x.2) : Phase) - ((0, v.2) : Phase) := by
  have h0 : x.2 ≠ 0 := fun h => by simp [h] at hx
  have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hJx : HasDerivAt (fun t : ℝ => J (x + t • v)) (fderiv ℝ J x v) 0 :=
    ((hJ.contDiffOn.contDiffAt (ho.mem_nhds h0)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hl2 : HasDerivAt (fun t : ℝ => (x + t • v).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt 0 hl
  have hn : HasDerivAt (fun t : ℝ => ‖(x + t • v).2‖) ⟪x.2, v.2⟫ 0 := by
    have h := hl2.norm_sq.sqrt (by simp [hx])
    simpa [Real.sqrt_sq, hx] using h
  have h1 : HasDerivAt (fun t : ℝ => J (x + t • v) ((x + t • v).2, 0) +
      ‖(x + t • v).2‖ • ((0, (x + t • v).2) : Phase)) (fderiv ℝ J x v (x.2, 0) + J x (v.2, 0) +
        (((0, v.2) : Phase) + ⟪x.2, v.2⟫ • (0, x.2))) 0 := by
    have h := (hJx.clm_apply ((ContinuousLinearMap.inl ℝ Space Space).hasFDerivAt.comp_hasDerivAt 0
      hl2)).add (hn.smul ((ContinuousLinearMap.inr ℝ Space Space).hasFDerivAt.comp_hasDerivAt 0
        hl2))
    exact h.congr_deriv (by simp [hx])
  have h2 : (fun t : ℝ => J (x + t • v) ((x + t • v).2, 0) +
      ‖(x + t • v).2‖ • ((0, (x + t • v).2) : Phase)) =ᶠ[nhds 0] fun _ => 0 := by
    have h : ∀ᶠ t : ℝ in nhds 0, x + t • v ∈ {x : Phase | x.2 ≠ 0} :=
      hl.continuousAt.eventually_mem (by simpa using ho.mem_nhds h0)
    filter_upwards [h] with t ht
    rw [hJ.apply_reeb ht, neg_smul, neg_add_cancel]
  have h3 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Phase)).congr_of_eventuallyEq h2)
  rw [← sub_eq_zero, ← h3]
  abel

/-- The derivative of an invariant frame in the direction of the symplectisation. -/
theorem FramedTarget.fderiv_frame_radial {T : FramedTarget} (hT : T.IsComplex) (hi : T.IsInvariant)
    {x : Phase} (hx : x.2 ≠ 0) (ζ : Vec) :
    fderiv ℝ T.frame x (0, x.2) ζ = (0, (T.frame x ζ).2) := by
  have he : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hl : HasDerivAt (fun t : ℝ => scaleFibre (Real.exp t) x) (0, x.2) 0 :=
    ((hasDerivAt_const (0 : ℝ) x.1).prodMk (he.smul_const x.2)).congr_deriv (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => T.frame (scaleFibre (Real.exp t) x))
      (fderiv ℝ T.frame x (0, x.2)) 0 :=
    ((hT.contDiffAt_frame hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp [scaleFibre])
  have h₂ : HasDerivAt (fun t : ℝ => scaleFibre (Real.exp t) (T.frame x ζ))
      (0, (T.frame x ζ).2) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).prodMk (he.smul_const _)).congr_deriv (by simp)
  have h₃ : HasDerivAt (fun t : ℝ => T.frame (scaleFibre (Real.exp t) x) ζ)
      (fderiv ℝ T.frame x (0, x.2) ζ) 0 := by
    simpa using h₁.clm_apply (hasDerivAt_const (0 : ℝ) ζ)
  exact h₃.unique (h₂.congr_of_eventuallyEq (.of_forall fun t => (hi _ x (Real.exp_pos t) hx).2 ζ))

/-- The component normal to `n` of the covector, as a horizontal vector. -/
def horizontalPart (n : Space) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Space Space).comp
    ((ContinuousLinearMap.id ℝ Space - (innerSL ℝ n).smulRight n).comp (.snd ℝ Space Space))

theorem horizontalPart_apply (n : Space) (v : Phase) :
    horizontalPart n v = (v.2 - ⟪n, v.2⟫ • n, 0) := by
  simp [horizontalPart]

theorem horizontalPart_horizontalPart (n : Space) (v : Phase) :
    horizontalPart n (horizontalPart n v) = 0 := by
  simp [horizontalPart_apply]

theorem apply_sub_horizontalPart {A : Phase →L[ℝ] Phase} {n : Space}
    (hA : A (n, 0) = -(0, n)) (d v : Phase) : A (d - horizontalPart n v) =
      (0, v.2) + A d + (-A (v.2, 0) - ⟪n, v.2⟫ • ((0, n) : Phase) - (0, v.2)) := by
  have h : horizontalPart n v = (v.2, 0) - ⟪n, v.2⟫ • ((n, 0) : Phase) := by
    simp [horizontalPart_apply]
  rw [h, map_sub, map_sub, map_smul, hA]
  module

namespace LinkChord

variable {K : SpaceKnot} {p : Space} (c : LinkChord K p)

theorem cylinder_mul_I (θ : ℝ) : c.cylinder false (θ * Complex.I) =
    (c.start.1 + (c.length / Real.pi * θ) • c.start.2, c.start.2) := by
  refine Prod.ext ?_ ?_ <;> simp [cylinder, flowCylinder]
  ring_nf

theorem cylinder_mul_I_snd (θ : ℝ) : (c.cylinder false (θ * Complex.I)).2 = c.start.2 := by
  rw [c.cylinder_mul_I]

theorem contDiff_cylinder_mul_I : ContDiff ℝ ∞ fun θ : ℝ => c.cylinder false (θ * Complex.I) :=
  (c.isCylinderMap false).1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The shear along a chord. -/
def shear (θ : ℝ) : Phase →L[ℝ] Phase :=
  .id ℝ Phase - (c.length / Real.pi * θ) • horizontalPart c.start.2

theorem shear_apply (θ : ℝ) (v : Phase) : c.shear θ v =
    (v.1 - (c.length / Real.pi * θ) • (v.2 - ⟪c.start.2, v.2⟫ • c.start.2), v.2) := by
  have h : c.shear θ v =
      v - ((c.length / Real.pi * θ) • (v.2 - ⟪c.start.2, v.2⟫ • c.start.2), 0) := by
    simp [shear, horizontalPart_apply]
  exact h.trans (Prod.ext rfl (sub_zero _))

theorem isInvertible_shear (θ : ℝ) : (c.shear θ).IsInvertible := by
  refine .of_inverse (g := .id ℝ Phase + (c.length / Real.pi * θ) • horizontalPart c.start.2)
    ?_ ?_ <;>
    exact ContinuousLinearMap.ext fun v => by simp [shear, horizontalPart_horizontalPart]

theorem contDiff_shear : ContDiff ℝ ∞ c.shear := by
  unfold shear
  fun_prop

theorem hasDerivAt_shear (θ : ℝ) :
    HasDerivAt c.shear (-((c.length / Real.pi) • horizontalPart c.start.2)) θ := by
  have h : HasDerivAt (fun s : ℝ => c.length / Real.pi * s) (c.length / Real.pi) θ := by
    simpa using (hasDerivAt_id θ).const_mul (c.length / Real.pi)
  exact (h.smul_const (horizontalPart c.start.2)).const_sub (.id ℝ Phase)

end LinkChord

namespace FramedTarget

variable {T : FramedTarget} {K : SpaceKnot} {p : Space}

/-- The frame along a chord, sheared back. -/
theorem IsComplex.hasDerivAt_shear_comp (hT : T.IsComplex) (c : LinkChord K p) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => (c.shear s).comp (T.frame (c.cylinder false (s * Complex.I))))
      ((-((c.length / Real.pi) • horizontalPart c.start.2)).comp
        (T.frame (c.cylinder false (θ * Complex.I))) + (c.shear θ).comp
          ((c.length / Real.pi) • fderiv ℝ T.frame (c.cylinder false (θ * Complex.I))
            (c.start.2, 0))) θ := by
  have hl : HasDerivAt (fun s : ℝ => c.cylinder false (s * Complex.I))
      ((c.length / Real.pi) • (c.start.2, 0)) θ := by
    have h : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    exact (((c.isCylinderMap false).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      h).congr_deriv ((fderiv_flowCylinder _ _ _ _).trans (by simp))
  rw [← map_smul]
  exact (c.hasDerivAt_shear θ).clm_comp ((((hT.contDiffAt_frame
    ((c.isCylinderMap false).2.1 _)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt θ hl)

/-- **The linearised equation along a chord** is given by a path of frames. -/
theorem endTerm_cylinder (hT : T.IsComplex) (hi : T.IsInvariant) (hJ : IsCylindrical T.acs)
    (c : LinkChord K p) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) :
    T.endTerm (c.cylinder false) θ = twistTerm (fun s : ℝ =>
      (c.shear s).comp (T.frame (c.cylinder false (s * Complex.I)))) θ := by
  have h0 := (c.isCylinderMap false).2.1 (θ * Complex.I)
  have hx := c.cylinder_mul_I_snd θ
  have hinv := hT.isInvertible h0
  have h₁ : fderiv ℝ (c.cylinder false) (θ * Complex.I) 1 =
      (c.length / Real.pi) • ((0, c.start.2) : Phase) :=
    (fderiv_flowCylinder _ _ _ _).trans (by simp [flowCylinder])
  have h₂ : fderiv ℝ (c.cylinder false) (θ * Complex.I) Complex.I =
      (c.length / Real.pi) • ((c.start.2, 0) : Phase) :=
    (fderiv_flowCylinder _ _ _ _).trans (by simp)
  rw [hT.endTerm_eq (c.isCylinderMap false) hθ, zeroTerm, h₁, h₂]
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hJx := hJ.fderiv_apply_reeb (by rw [hx, c.norm_start])
    (T.frame (c.cylinder false (θ * Complex.I)) ζ)
  have hJn := hJ.apply_reeb h0
  have hF := fderiv_frame_radial hT hi h0 ζ
  rw [hx] at hJx hJn hF
  rw [c.norm_start, neg_smul, one_smul] at hJn
  have h := apply_sub_horizontalPart hJn (fderiv ℝ T.frame (c.cylinder false (θ * Complex.I))
    (c.start.2, 0) ζ) (T.frame (c.cylinder false (θ * Complex.I)) ζ)
  rw [← hJx, ← hF] at h
  have hs : -((c.length / Real.pi) • horizontalPart c.start.2
        (T.frame (c.cylinder false (θ * Complex.I)) ζ)) + c.shear θ ((c.length / Real.pi) •
          fderiv ℝ T.frame (c.cylinder false (θ * Complex.I)) (c.start.2, 0) ζ) =
      (c.length / Real.pi) • c.shear θ (fderiv ℝ T.frame (c.cylinder false (θ * Complex.I))
        (c.start.2, 0) ζ - horizontalPart c.start.2
          (T.frame (c.cylinder false (θ * Complex.I)) ζ)) := by
    simp only [LinkChord.shear, sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub,
      map_smul, horizontalPart_horizontalPart]
    module
  trans (c.length / Real.pi) • (T.frame (c.cylinder false (θ * Complex.I))).inverse
    (T.acs (c.cylinder false (θ * Complex.I)) (fderiv ℝ T.frame
      (c.cylinder false (θ * Complex.I)) (c.start.2, 0) ζ - horizontalPart c.start.2
        (T.frame (c.cylinder false (θ * Complex.I)) ζ)))
  · rw [h, ← map_smul]
    refine congrArg (T.frame (c.cylinder false (θ * Complex.I))).inverse ?_
    rw [smul_add, smul_add, ← map_smul (T.acs _), map_smul, map_smul, map_smul]
    rfl
  · have hd := (hT.hasDerivAt_shear_comp c θ).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc Real.pi_pos θ hθ)
    rw [hT.inverse_acs h0, smul_comm]
    unfold twistTerm
    rw [hd]
    refine congrArg (Complex.I • ·) (Eq.trans ?_ (congrArg (ContinuousLinearMap.inverse
      ((c.shear θ).comp (T.frame (c.cylinder false (θ * Complex.I))))) hs.symm))
    refine (((c.isInvertible_shear θ).comp hinv).inverse_apply_eq.2 ?_).symm
    rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hinv.self_apply_inverse]

end FramedTarget

end KnotContact

end

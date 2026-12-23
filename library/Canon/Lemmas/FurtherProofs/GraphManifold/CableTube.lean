/-
A tube of a cable whose solid tori are round in the orbit plane.
-/
import Canon.Lemmas.Manifold3.CableSurgery.Tube
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# The tube of a cable

Let `C` be the curve of type `(p, q)` on the boundary torus of a tube `T` of a knot, and let
`q v - p u = 1`.  The torus has the coordinates `z` across and `w` along the curve: the direction
along the knot is `z ^ u * w ^ q` and that around it is `z ^ v * w ^ p`.  With the radius in the
tube `T`, `z` becomes a point of the plane, the *orbit plane*, and the curve is `z = 1`.  The tube
of `C` made here is the product of the disc of radius `κ` about `1` in this plane and the curve.

## Main definition and results

* `GraphManifold.cableTube`: the tube, for `0 < κ < 1`.
* `GraphManifold.preservesOrientation_cableTube`
* `GraphManifold.sphereLinkingNumber_cableTube`: its framing is `p q`.
-/

open Topology Manifold3 Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### The disc about `1` -/

/-- The logarithm of the point `1 + κ y / √(1 + ‖y‖²)` of the disc of radius `κ` about `1`. -/
def logDisc (κ : ℝ) (y : ℂ) : ℂ :=
  Complex.log (1 + κ * Knot.radialShrink 1 y)

variable {κ : ℝ}

/-- The disc of radius `κ` about `1` lies in that of radius `1`. -/
theorem norm_mul_radialShrink_lt (h0 : 0 < κ) (h1 : κ < 1) (y : ℂ) :
    ‖(κ : ℂ) * Knot.radialShrink 1 y‖ < 1 := by
  have h := Knot.mul_normSq_radialShrink_lt zero_le_one y
  rw [one_mul, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖Knot.radialShrink 1 y‖ < 1 := by
    nlinarith [norm_nonneg (Knot.radialShrink 1 y)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  nlinarith [norm_nonneg (Knot.radialShrink 1 y)]

/-- The disc of radius `κ` about `1` lies in the domain of the logarithm. -/
theorem one_add_mem_slitPlane (h0 : 0 < κ) (h1 : κ < 1) (y : ℂ) :
    1 + κ * Knot.radialShrink 1 y ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one (norm_mul_radialShrink_lt h0 h1 y)

/-- The exponential of the logarithm. -/
theorem exp_logDisc (h0 : 0 < κ) (h1 : κ < 1) (y : ℂ) :
    Complex.exp (logDisc κ y) = 1 + κ * Knot.radialShrink 1 y :=
  Complex.exp_log (Complex.slitPlane_ne_zero (one_add_mem_slitPlane h0 h1 y))

/-- The logarithm of the disc about `1` is smooth. -/
theorem contDiff_logDisc (h0 : 0 < κ) (h1 : κ < 1) : ContDiff ℝ ∞ (logDisc κ) :=
  contDiff_iff_contDiffAt.2 fun y => ((Complex.contDiffAt_log
    (one_add_mem_slitPlane h0 h1 y)).restrict_scalars ℝ).comp y
      (contDiff_const.add (contDiff_const.mul (Knot.contDiff_radialShrink (g := fun _ : ℂ => 1)
        contDiff_const contDiff_id fun _ => zero_le_one))).contDiffAt

/-- The logarithm of the disc about `1` is an immersion. -/
theorem injective_fderiv_logDisc (h0 : 0 < κ) (h1 : κ < 1) (y : ℂ) :
    Function.Injective (fderiv ℝ (logDisc κ) y) := by
  have hκ : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have h2 (y : ℂ) : (Complex.exp (logDisc κ y) - 1) / κ = Knot.radialShrink 1 y := by
    rw [exp_logDisc h0 h1, add_sub_cancel_left, mul_div_cancel_left₀ _ hκ]
  refine Knot.TorusKnotTube.fderiv_injective_of_leftInverse
    (h := fun z => Knot.radialGrow 1 ((Complex.exp z - 1) / κ))
    ((contDiff_logDisc h0 h1).differentiable (by simp) y) ?_ fun y => by
      rw [h2, Knot.radialGrow_radialShrink zero_le_one]
  refine DifferentiableAt.comp (g := Knot.radialGrow 1) _ (Knot.differentiableAt_radialGrow ?_) ?_
  · rw [h2]
    exact Knot.mul_normSq_radialShrink_lt zero_le_one y
  · have h3 : DifferentiableAt ℝ Complex.exp (logDisc κ y) :=
      (Complex.contDiff_exp (n := 1)).differentiable (by simp) _
    simpa only [div_eq_mul_inv] using (h3.sub_const 1).mul_const (κ : ℂ)⁻¹

/-! ### The tube -/

variable {p q u v : ℤ}

/-- The coordinates, in the tube of a knot, of the point at the time `t` and the disc coordinate
`y` of the tube of its cable. -/
def cableCoord (p q u v : ℤ) (κ : ℝ) (x : ℝ × ℂ) : ℝ × ℂ :=
  expCoord (angleChange q u p v (x.1, logDisc κ x.2))

/-- The coordinates of the point over the point `z` of the disc about `1`. -/
theorem cableCoord_apply (h0 : 0 < κ) (h1 : κ < 1) (t : ℝ) (y : ℂ) :
    cableCoord p q u v κ (t, y) = (u * Complex.arg (1 + κ * Knot.radialShrink 1 y) + q * t,
      ‖1 + κ * Knot.radialShrink 1 y‖ *
        Complex.exp ((v * Complex.arg (1 + κ * Knot.radialShrink 1 y) + p * t : ℝ) *
          Complex.I)) := by
  have h2 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane h0 h1 y)
  rw [cableCoord, angleChange_apply, expCoord, Complex.exp_add]
  simp only [logDisc, Complex.log_re, Complex.log_im, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.2 h2)]

/-- The linear change of the angles is injective. -/
theorem injective_of_det_ne_zero {A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (h : LinearMap.det (A : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) ≠ 0) : Function.Injective A :=
  (LinearMap.equivOfDetNeZero _ h).injective

/-- The coordinates of the tube of the cable are smooth. -/
theorem contDiff_cableCoord (h0 : 0 < κ) (h1 : κ < 1) :
    ContDiff ℝ ∞ (cableCoord p q u v κ) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => angleChange q u p v (x.1, logDisc κ x.2) :=
    (angleChange q u p v).contDiff.comp
      (contDiff_fst.prodMk ((contDiff_logDisc h0 h1).comp contDiff_snd))
  exact (contDiff_fst.comp h).prodMk (contDiff_snd.comp h).cexp

/-- The coordinates of the tube of the cable are an immersion. -/
theorem injective_fderiv_cableCoord (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1)
    (x : ℝ × ℂ) : Function.Injective (fderiv ℝ (cableCoord p q u v κ) x) := by
  have h2 : HasFDerivAt (fun x : ℝ × ℂ => (x.1, logDisc κ x.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (logDisc κ) x.2)) x :=
    (hasFDerivAt_id x.1).prodMap x ((contDiff_logDisc h0 h1).differentiable (by simp)
      x.2).hasFDerivAt
  have h3 := (hasFDerivAt_expCoord _).comp x ((angleChange q u p v).hasFDerivAt.comp x h2)
  change Function.Injective (fderiv ℝ (expCoord ∘ angleChange q u p v ∘ _) x)
  rw [h3.fderiv, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  refine (injective_of_det_ne_zero ?_).comp ((injective_of_det_ne_zero ?_).comp ?_)
  · rw [det_expCoordDeriv]
    exact (Complex.normSq_pos.2 (Complex.exp_ne_zero _)).ne'
  · rw [det_angleChange]
    have h4 : (q : ℝ) * v - u * p = 1 := by exact_mod_cast (by linarith : q * v - u * p = 1)
    rw [h4]
    exact one_ne_zero
  · exact Function.injective_id.prodMap (injective_fderiv_logDisc h0 h1 x.2)

/-- Points of the disc about `1` and times with one image agree, up to periods of the time. -/
theorem eq_of_cableCoord_eq (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1) {t t' : ℝ} {y y' : ℂ}
    (h2 : (cableCoord p q u v κ (t, y)).2 = (cableCoord p q u v κ (t', y')).2) {k : ℤ}
    (h3 : (cableCoord p q u v κ (t, y)).1 - (cableCoord p q u v κ (t', y')).1 =
      k * (2 * Real.pi)) : y = y' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  rw [cableCoord_apply h0 h1, cableCoord_apply h0 h1] at h2 h3
  set z := 1 + κ * Knot.radialShrink 1 y
  set z' := 1 + κ * Knot.radialShrink 1 y'
  have hz : z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane h0 h1 y)
  have hz' : z' ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane h0 h1 y')
  have h4 : ‖z‖ = ‖z'‖ := by
    have := congrArg norm h2
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_one, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm] at this
  rw [h4] at h2
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz')) h2)
  have h5 : v * Complex.arg z + p * t = v * Complex.arg z' + p * t' + m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have h6 : (q : ℝ) * v - p * u = 1 := by exact_mod_cast h
  have h7 : Complex.arg z = Complex.arg z' + (q * m - p * k : ℤ) * (2 * Real.pi) := by
    push_cast
    linear_combination q * h5 - p * h3 - (Complex.arg z - Complex.arg z') * h6
  have h8 : z = z' := by
    rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I z', h4, h7]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨q * m - p * k, ?_⟩
    push_cast
    ring
  refine ⟨Knot.radialShrink_injective zero_le_one
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') (add_left_cancel h8)), k * v - m * u, ?_⟩
  push_cast
  linear_combination v * h3 - u * h5 - (t - t') * h6

variable {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- The tube of the curve of type `(p, q)` on the boundary torus of a tube whose solid torus is the
product of the disc about `1` in the orbit plane and the curve. -/
def cableTube (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    Knot.Tube C where
  toFun _ x := T 0 (cableCoord p q u v κ x)
  contMDiff' _ := by
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0 ∘ cableCoord p q u v κ) :=
      (T.contMDiff_self 0).comp (contDiff_cableCoord h0 h1).contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h2
  periodic' _ t y := by
    have h2 : cableCoord p q u v κ (t + 2 * Real.pi, y) =
        ((cableCoord p q u v κ (t, y)).1 + q * (2 * Real.pi), (cableCoord p q u v κ (t, y)).2) := by
      rw [cableCoord_apply h0 h1, cableCoord_apply h0 h1]
      refine Prod.ext (by ring) ?_
      dsimp only
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨p, ?_⟩
      push_cast
      ring
    rw [h2]
    exact T.periodic_int 0 _ q _
  mfderiv_injective' _ x := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0 ∘ cableCoord p q u v κ) x)
    rw [mfderiv_comp x ((T.contMDiff_self 0).mdifferentiable (by simp) _)
      ((contDiff_cableCoord h0 h1).contMDiff.mdifferentiable (by simp) x), mfderiv_eq_fderiv]
    exact (T.mfderiv_self_injective 0 _).comp (injective_fderiv_cableCoord h h0 h1 x)
  injective' i j t t' y y' e := by
    obtain ⟨-, h2, k, h3⟩ := T.injective (i := 0) (j := 0) e
    exact ⟨Subsingleton.elim i j, eq_of_cableCoord_eq h h0 h1 h2 h3⟩
  core' i t := by
    rw [Subsingleton.elim i 0, hC t, cableCoord_apply h0 h1]
    simp

/-- The logarithm of the disc about `1` has the derivative `κ` at its centre. -/
theorem hasFDerivAt_logDisc_zero (κ : ℝ) :
    HasFDerivAt (logDisc κ) (κ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h1 : HasFDerivAt (fun y : ℂ => 1 + (κ : ℂ) * Knot.radialShrink 1 y)
      ((κ : ℂ) • ContinuousLinearMap.id ℝ ℂ) 0 :=
    ((Knot.hasFDerivAt_radialShrink_zero 1).const_mul (κ : ℂ)).const_add 1
  have h2 : HasFDerivAt Complex.log ((1 : ℂ)⁻¹ • (1 : ℂ →L[ℝ] ℂ))
      (1 + (κ : ℂ) * Knot.radialShrink 1 0) := by
    rw [Knot.radialShrink_zero, mul_zero, add_zero]
    exact (Complex.hasStrictFDerivAt_log_real Complex.one_mem_slitPlane).hasFDerivAt
  refine (h2.comp 0 h1).congr_fderiv ?_
  ext y
  simp

/-- The tube of the cable preserves orientation if the tube of the knot does. -/
theorem preservesOrientation_cableTube (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hC : T.IsTorusCurve p q C) (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1) :
    (cableTube hC h h0 h1).PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Knot.Tube.preservesOrientation_iff_forall_exists _ _).2 fun i => ⟨0, ?_⟩
  set m : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, logDisc κ x.2)
  have h2 : HasFDerivAt m ((ContinuousLinearMap.id ℝ ℝ).prodMap
      (κ • ContinuousLinearMap.id ℝ ℂ)) 0 := by
    have h3 : HasFDerivAt (logDisc κ) (κ • ContinuousLinearMap.id ℝ ℂ) (0 : ℝ × ℂ).2 :=
      hasFDerivAt_logDisc_zero κ
    exact (hasFDerivAt_id (0 : ℝ × ℂ).1).prodMap 0 h3
  have h3 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) m 0 := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [h2.fderiv]
    change 0 < LinearMap.det
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (κ • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
      mul_one]
    exact pow_pos h0 _
  have h4 : 0 < (q : ℝ) * v - u * p := by
    have : (q : ℝ) * v - u * p = 1 := by exact_mod_cast (by linarith : q * v - u * p = 1)
    rw [this]
    exact one_pos
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (angleChange q u p v ∘ m) 0 :=
    ((angleChange q u p v).hasFDerivAt.comp 0 h2).differentiableAt.mdifferentiableAt
  have hE (z : ℝ × ℂ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord z :=
    (hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  exact (hT 0 _).comp (f := expCoord ∘ angleChange q u p v ∘ m) ((preservesAt_expCoord _).comp
    ((preservesAt_angleChange h4 _).comp h3
      (angleChange q u p v).differentiableAt.mdifferentiableAt
      h2.differentiableAt.mdifferentiableAt) (hE _) hA)
    ((T.contMDiff_self 0).mdifferentiable (by simp) _) ((hE _).comp 0 hA)

/-! ### The framing -/

/-- The linking number of a component with a curve beside it does not depend on the place of the
curve in the disc. -/
theorem sphereLinkingNumber_corePairAt {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) (i : Fin n)
    {w : ℂ} (hw : w ≠ 0) : (T.corePairAt i w hw).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  have hF : Knot.Link.IsSmoothFamily fun a : ℝ =>
      T.corePairAt i (Complex.exp (a * Complex.log w)) (Complex.exp_ne_zero _) := by
    intro j
    change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun x : ℝ × ℝ =>
      T i (x.2, ((j : ℕ) : ℂ) * Complex.exp (x.1 * Complex.log w))
    exact (T.contMDiff i).comp ((Knot.Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Knot.Link.contMDiff_prod_iff_contDiff.2 (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp)))
  have h := Knot.Link.isotopic_of_isSmoothFamily hF 1 0
  have h0 : T.corePairAt i (Complex.exp ((0 : ℝ) * Complex.log w)) (Complex.exp_ne_zero _) =
      T.corePair i := Knot.Link.ext fun j t => by
    simp [Knot.Tube.corePairAt, Knot.Tube.corePair]
  have h1 : T.corePairAt i (Complex.exp ((1 : ℝ) * Complex.log w)) (Complex.exp_ne_zero _) =
      T.corePairAt i w hw := Knot.Link.ext fun j t => by
    simp [Knot.Tube.corePairAt, Complex.exp_log hw]
  rw [h0, h1] at h
  exact h.sphereLinkingNumber_eq 0 1

open WeightedAction TorusKnotSum CableSurgery in
/-- The point of the tube of a knot with given fibre coordinate and positive orbit coordinate. -/
theorem intoTube_point (T : Knot.Tube K) {u v r s : ℤ} (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    intoTube T (point u v r s (Complex.exp (t * Complex.I)) ρ) =
      T 0 (r * t, ρ * Complex.exp ((s * t : ℝ) * Complex.I)) := by
  have hf := Complex.exp_ne_zero (t * Complex.I)
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  obtain ⟨h1, h2, h3⟩ := dir_coord_point (u := u) (v := v) (r := r) (s := s) hf hρ'
  have h4 := point_fst_ne_zero (u := u) (v := v) (r := r) (s := s) hf hρ'
  have h5 : dir (ρ : ℂ) = 1 := by
    rw [← mul_one (ρ : ℂ), dir_ofReal_mul hρ, dir_of_norm_eq_one norm_one]
  have h6 (m : ℤ) : dir (Complex.exp (t * Complex.I)) ^ m =
      Complex.exp ((m * t : ℝ) * Complex.I) := dir_exp_mul_I_zpow t m
  rw [h5, one_zpow, mul_one, h6] at h1 h2
  rw [Complex.norm_real, Real.norm_of_nonneg hρ.le] at h3
  set x := point u v r s (Complex.exp (t * Complex.I)) ρ
  have h7 : Complex.arg (fstCoord x) = Complex.arg (Complex.exp ((r * t : ℝ) * Complex.I)) := by
    rw [← h1, ← norm_mul_dir (fstCoord x), Complex.arg_real_mul _ (norm_pos_iff.2 h4),
      norm_mul_dir]
  have h8 : sndCoord x / (‖fstCoord x‖ : ℂ) = ρ * Complex.exp ((s * t : ℝ) * Complex.I) := by
    have h9 : sndCoord x / (‖fstCoord x‖ : ℂ) =
        ((‖sndCoord x‖ / ‖fstCoord x‖ : ℝ) : ℂ) * dir (sndCoord x) := by
      conv_lhs => rw [← norm_mul_dir (sndCoord x)]
      push_cast
      ring
    rw [h9, h3, h2]
  rw [intoTube, h7, h8]
  exact T.apply_arg_exp 0 _ _

open WeightedAction TorusKnotSum CableSurgery in
/-- **The framing of the tube of the cable.** -/
theorem sphereLinkingNumber_cableTube (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hC : T.IsTorusCurve p q C)
    (h : q * v - p * u = 1) (h0 : 0 < κ) (h1 : κ < 1) (i : Fin 1) :
    ((cableTube hC h h0 h1).corePair i).sphereLinkingNumber 0 1 = p * q := by
  have h2 : v * q + -u * p = 1 := by linarith
  obtain ⟨τ, hτ, -, hτ'⟩ := exists_cableTube T hT hT' (Int.isCoprime_iff_gcd_eq_one.1
    ⟨-u, v, by linarith⟩) h2 hC
  set σ := sumRadius q p
  have hσ : 0 < σ := sumRadius_pos q p
  have hσ1 : σ < 1 := sumRadius_lt_one q p
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ σ ∧ Knot.radialShrink 1 σ = s := by
    have h3 : 1 ≤ √(1 + 1 * Complex.normSq σ) := by
      rw [Real.one_le_sqrt]
      linarith [Complex.normSq_nonneg (σ : ℂ)]
    refine ⟨(√(1 + 1 * Complex.normSq σ))⁻¹ * σ, by positivity,
      mul_le_of_le_one_left hσ.le (inv_le_one_of_one_le₀ h3), ?_⟩
    rw [Knot.radialShrink, Complex.real_smul, Complex.ofReal_mul]
  set β := κ * s / (2 + κ * s) with hβ
  have hβ0 : 0 < β := by positivity
  have hβσ : β < σ := by
    rw [hβ, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos h0 hs0, mul_pos hσ (mul_pos h0 hs0)]
  set w := unbendDisc σ (-β : ℝ)
  have hw : bendDisc σ w = (-β : ℝ) := bendDisc_unbendDisc hσ (by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg hβ0.le]
    exact hβσ)
  have hw0 : w ≠ 0 := by
    rintro h3
    rw [h3, bendDisc_zero] at hw
    exact hβ0.ne' (by exact_mod_cast neg_eq_zero.1 (Complex.ofReal_eq_zero.1 hw.symm))
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have h3 (t : ℝ) : cableTube hC h h0 h1 0 (t, σ) = τ 0 (t, w) := by
    rw [hτ, sumTube_apply, sumTubeFun]
    dsimp only
    rw [hw]
    have h4 : (1 - ((-β : ℝ) : ℂ)) / (1 + ((-β : ℝ) : ℂ)) = ((1 + κ * s : ℝ) : ℂ) := by
      have h5 : (1 - -β) / (1 + -β) = 1 + κ * s := by
        have h6 : 1 + -β = 2 / (2 + κ * s) := by
          rw [hβ]
          field_simp
          ring
        rw [h6, hβ]
        field_simp
        ring
      exact_mod_cast h5
    rw [h4, intoTube_point T t (by positivity)]
    change T 0 (cableCoord p q u v κ (t, σ)) = _
    have h5 : 1 + (κ : ℂ) * s = ((1 + κ * s : ℝ) : ℂ) := by push_cast; rfl
    have h6 : 0 < 1 + κ * s := by positivity
    rw [cableCoord_apply h0 h1, hs, h5, Complex.arg_ofReal_of_nonneg h6.le, Complex.norm_real,
      Real.norm_of_nonneg h6.le, mul_zero, mul_zero, zero_add, zero_add]
  rw [Subsingleton.elim i 0, ← sphereLinkingNumber_corePairAt _ 0 hσ0, ← hτ' 0,
    ← sphereLinkingNumber_corePairAt τ 0 hw0]
  congr 1
  refine Knot.Link.ext fun j t => ?_
  fin_cases j
  · rw [Fin.zero_eta, Knot.Tube.corePairAt_zero, Knot.Tube.corePairAt_zero]
  · rw [Fin.mk_one, Knot.Tube.corePairAt_one, Knot.Tube.corePairAt_one, h3]

end FurtherProofs.GraphManifold

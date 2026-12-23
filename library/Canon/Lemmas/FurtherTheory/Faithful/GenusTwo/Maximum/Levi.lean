/-
The norm on the prequantum line bundle is plurisubharmonic in homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameEquation

/-!
# The Levi form of the norm in homogeneous coordinates

As a function of homogeneous coordinates the logarithm of the norm on the prequantum line bundle has
the connection as its derivative, and the curvature as its Levi form.  Since the curvature is
positive, the function is plurisubharmonic.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.fderiv_fderiv_potential`: the second derivative.
* `FurtherTheory.Faithful.IsHitchinFrame.levi_potential_smul_nonneg`: it is plurisubharmonic.
-/

open Filter FlatConnection Matrix Module QuantumRep.SUn Disproofs Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The second derivative of a function on a cone whose differential at the multiples of a map is
given by a covector. -/
theorem fderiv_fderiv_cone {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : (Fin m → ℂ) → ℝ} {G : ℝ × E → Fin m → ℂ} {G' : ℝ × E →L[ℝ] Fin m → ℂ} {b : E → Fin m → ℂ}
    {b' : E →L[ℝ] Fin m → ℂ} {e : E} (hG : HasFDerivAt G G' (1, e)) (hb : HasFDerivAt b b' e)
    (hu : DifferentiableAt ℝ (fderiv ℝ u) (G (1, e)))
    (h : ∀ᶠ x in 𝓝 (1, e), ∀ w, fderiv ℝ u (G x) w = 2 * ((x.1⁻¹ • b x.2) ⬝ᵥ w).re) (x : ℝ × E)
    (w : Fin m → ℂ) : fderiv ℝ (fderiv ℝ u) (G (1, e)) (G' x) w =
      2 * ((b' x.2 - x.1 • b e) ⬝ᵥ w).re := by
  let ℓ : (Fin m → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun β => 2 * (β ⬝ᵥ w).re
      map_add' := fun β β' => by rw [add_dotProduct, Complex.add_re, mul_add]
      map_smul' := fun t β => by
        rw [smul_dotProduct, Complex.real_smul, Complex.re_ofReal_mul]
        exact mul_left_comm _ _ _ }
  have h1 : HasFDerivAt (fun x => fderiv ℝ u (G x) w)
      (((fderiv ℝ (fderiv ℝ u) (G (1, e))).comp G').flip w) (1, e) := by
    simpa using (hu.hasFDerivAt.comp (1, e) hG).clm_apply (hasFDerivAt_const w _)
  have hi : HasFDerivAt (fun x : ℝ × E => x.1⁻¹) (-ContinuousLinearMap.fst ℝ ℝ E) ((1 : ℝ), e) := by
    simpa [Function.comp_def] using (hasDerivAt_inv (one_ne_zero (α := ℝ))).comp_hasFDerivAt
      ((1 : ℝ), e) (f := Prod.fst) hasFDerivAt_fst
  have h2 := hi.smul (HasFDerivAt.comp (g := b) ((1 : ℝ), e) hb hasFDerivAt_snd)
  have h3 := (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp (1, e) h2
  have h4 := congrArg (fun L : ℝ × E →L[ℝ] ℝ => L x)
    (h1.unique (h3.congr_of_eventuallyEq (h.mono fun x hx => hx w)))
  refine h4.trans ?_
  change 2 * (_ ⬝ᵥ w).re = _
  simp [sub_eq_add_neg]

/-- The second derivative of a function that changes by a constant under a linear map. -/
theorem fderiv_fderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : V → ℝ}
    {L : V →L[ℝ] V} {z : V} {c : ℝ} (hu : ContDiffAt ℝ 2 u (L z))
    (h : u =ᶠ[𝓝 z] fun z => u (L z) + c) (w w' : V) :
    fderiv ℝ (fderiv ℝ u) z w w' = fderiv ℝ (fderiv ℝ u) (L z) (L w) (L w') := by
  have h1 : fderiv ℝ u =ᶠ[𝓝 z] fun z => (fderiv ℝ u (L z)).comp L := by
    filter_upwards [h.eventually_nhds, L.continuous.continuousAt.eventually
      (hu.eventually (by simp))] with z' h' hu'
    exact ((((hu'.differentiableAt (by simp)).hasFDerivAt.comp z' L.hasFDerivAt).add_const
      c).congr_of_eventuallyEq h').fderiv
  have h2 := (((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.comp z
    L.hasFDerivAt).clm_comp (hasFDerivAt_const L z)
  rw [(h2.congr_of_eventuallyEq h1).fderiv]
  simp

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

namespace IsHitchinFrame

variable (hF : IsHitchinFrame Q C W Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The second derivative of the logarithm of the norm as a function of the coordinates. -/
theorem fderiv_fderiv_potential {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m}
    (hFZ : F.toFun = Z y) {u : (Fin m → ℂ) → ℝ}
    (hu : ∀ (a : ℂ) p, u (a • F.toFun p) = 2 * Real.log ‖a‖) {p : IrrTotal Q}
    (hp : F.toFun p.1 F.base ≠ 0) (t : ℝ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (w : Fin m → ℂ) :
    fderiv ℝ (fderiv ℝ u) (F.restrict p) (t • F.restrict p + F.differential p v) w =
      2 * ((rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v -
          t • frameCovector Z y p) ⬝ᵥ w).re := by
  set φ := extChartAt (𝓡 (moduliDim g n + 1)) p with hφ
  have hr : F.restrict = fun p : IrrTotal Q => Z y p.1 := funext fun p => congrFun hFZ p.1
  have hb : ∀ p : IrrTotal Q, frameCovector Z y p ⬝ᵥ F.restrict p = 1 := fun p => by
    rw [hr]; exact hF.frameCovector_dotProduct_self hy hm p
  have hb' : ∀ (p : IrrTotal Q) v, frameCovector Z y p ⬝ᵥ F.differential p v =
      -(Q.θ p v : ℝ) * Complex.I := fun p v => by
    rw [ProjectiveFrame.differential, hr, neg_mul]
    exact hF.frameCovector_dotProduct_rawDeriv hy hm p v
  have hcone : F.coneMap p (1, φ p) = F.restrict p := by
    rw [ProjectiveFrame.coneMap, Function.comp_apply, extChartAt_to_inv, one_smul]
  have hE : DifferentiableAt ℝ (fderiv ℝ u) (F.coneMap p (1, φ p)) := by
    rw [hcone]
    exact ((contDiffAt_infty.1 (F.contDiffAt_potential hm hu hp).1 2).fderiv_right (m := 1)
      le_rfl).differentiableAt one_ne_zero
  have h5 : ∀ᶠ x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) in 𝓝 (1, φ p),
      F.restrict (φ.symm x.2) F.base ≠ 0 := by
    have h6 : ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
        F.restrict (φ.symm x.2) F.base) (1, φ p) :=
      ContinuousAt.comp (g := fun p => F.restrict p F.base)
        (f := fun x : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) => φ.symm x.2)
        ((continuous_apply F.base).comp F.contMDiff_restrict.continuous).continuousAt
        (ContinuousAt.comp (g := φ.symm) (f := Prod.snd) (x := ((1 : ℝ), φ p))
          (continuousAt_extChartAt_symm p) continuousAt_snd)
    refine h6.eventually_ne ?_
    rwa [extChartAt_to_inv]
  have h := fderiv_fderiv_cone (F.hasStrictFDerivAt_coneMap p).hasFDerivAt
    (hasStrictFDerivAt_extChartAt_symm (hF.contMDiff_frameCovector hy hm p)).hasFDerivAt hE (by
      filter_upwards [h5, continuousAt_fst.eventually_ne one_ne_zero] with x hx hx0 w
      have h6 := (F.fderiv_potential hm hu hx (hb _) (hb' _) (Complex.ofReal_ne_zero.2 hx0)).2 w
      rw [Complex.coe_smul] at h6
      refine h6.trans ?_
      rw [smul_dotProduct, Complex.real_smul, Complex.ofReal_inv]
      rfl) (t, v) w
  rw [hcone, Function.comp_apply, extChartAt_to_inv] at h
  exact h

/-- **The logarithm of the norm is plurisubharmonic** as a function of the coordinates. -/
theorem levi_potential_nonneg {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m}
    (hFZ : F.toFun = Z y) {u : (Fin m → ℂ) → ℝ}
    (hu : ∀ (a : ℂ) p, u (a • F.toFun p) = 2 * Real.log ‖a‖) {p : IrrTotal Q}
    (hp : F.toFun p.1 F.base ≠ 0) (w : Fin m → ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ u) (F.restrict p) w w +
      fderiv ℝ (fderiv ℝ u) (F.restrict p) (Complex.I • w) (Complex.I • w) := by
  have hr : F.restrict = fun p : IrrTotal Q => Z y p.1 := funext fun p => congrFun hFZ p.1
  obtain ⟨e, he⟩ := exists_equiv_of_injective (F.injective_coneDeriv hp) (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega)
  obtain ⟨⟨t, v⟩, rfl⟩ := e.surjective w
  have hw : e (t, v) = t • F.restrict p + F.differential p v :=
    DFunLike.congr_fun he (t, v)
  obtain ⟨v', hv'⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v), -t)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
  have h2 : (Q.θ p v' : ℝ) = -t := h2
  have h3 := hF.rawDeriv_frame_eq hy h1
  rw [← hr] at h3
  have h4 : Complex.I • e (t, v) = (Q.θ p v : ℝ) • F.restrict p + F.differential p v' := by
    have h5 : F.differential p =
        rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) F.restrict p := rfl
    rw [hw, h5, eq_sub_of_add_eq h3, h2, hr]
    funext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination (-(Q.θ p v : ℝ) * Z y p.1 a : ℂ) * Complex.I_sq
  have hβ := hF.isFrameCovector_formDbar hy hm h1
  set w := e (t, v)
  have h5 := hF.fderiv_fderiv_potential hy hm hFZ hu hp t v w
  have h6 := hF.fderiv_fderiv_potential hy hm hFZ hu hp (Q.θ p v) v' (Complex.I • w)
  rw [← hw] at h5
  rw [← h4] at h6
  have h7 : formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' ⬝ᵥ w =
      ((Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.dproj p v) : ℂ) -
        Complex.I * Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.complexStructure (C.lift y)
          (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p v))) / 2 := by
    have hd : F.differential p = rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p := by
      rw [ProjectiveFrame.differential, hr]
      rfl
    rw [hw, dotProduct_add, dotProduct_smul, hr, hβ.apply_self, smul_zero, zero_add, hd]
    exact hβ.apply_mfderiv v
  have h8 : (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v -
        t • frameCovector Z y p) ⬝ᵥ w +
      (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v' -
        (Q.θ p v : ℝ) • frameCovector Z y p) ⬝ᵥ Complex.I • w =
      2 * Complex.I * formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p v v' ⬝ᵥ w := by
    have h9 : formCovector Q.θ (fun p : IrrTotal Q => Z y p.1) = frameCovector Z y := rfl
    simp only [formDbar, h9, smul_dotProduct, sub_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.real_smul, h2]
    push_cast
    linear_combination
      (rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (frameCovector Z y) p v ⬝ᵥ w -
        (t + Complex.I * (Q.θ p v : ℝ)) * frameCovector Z y p ⬝ᵥ w) * Complex.I_sq
  have h9 := congrArg Complex.re h8
  rw [Complex.add_re, h7] at h9
  have h10 : ∀ X : EuclideanSpace ℝ (Fin (moduliDim g n)), 0 ≤ Q.curvatureForm (Q.projIrr p) X
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) X) := fun X => by
    rcases eq_or_ne X 0 with rfl | hX
    · change 0 ≤ curvatureMap Q (Q.projIrr p) 0 _
      rw [map_zero]
      exact le_rfl
    · exact mul_nonneg Real.two_pi_pos.le (form_complexStructure_pos Q _ _ _ hX).le
  rw [h5, h6, ← mul_add, h9]
  refine mul_nonneg zero_le_two ((h10 (Q.dproj p v)).trans_eq ?_)
  simp
  ring

/-- The logarithm of the norm is plurisubharmonic at the multiples of the coordinates. -/
theorem levi_potential_smul_nonneg [Nonempty (IrrTotal Q)]
    {F : ProjectiveFrame Q (C.lift y) (C.isTeichmullerPoint_lift y) m}
    (hFZ : F.toFun = Z y) {u : (Fin m → ℂ) → ℝ}
    (hu : ∀ (a : ℂ) p, u (a • F.toFun p) = 2 * Real.log ‖a‖) {p : IrrTotal Q}
    (hp : F.toFun p.1 F.base ≠ 0) {a : ℂ} (ha : a ≠ 0) (w : Fin m → ℂ) :
    0 ≤ fderiv ℝ (fderiv ℝ u) (a • F.restrict p) w w +
      fderiv ℝ (fderiv ℝ u) (a • F.restrict p) (Complex.I • w) (Complex.I • w) := by
  have h1 : u =ᶠ[𝓝 (a • F.restrict p)] fun z =>
      u ((a⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℂ)) z) + 2 * Real.log ‖a‖ := by
    filter_upwards [isOpen_ne.mem_nhds (smul_ne_zero ha (F.ne_zero p.1))] with z hz
    obtain ⟨c, q, rfl⟩ := F.exists_eq_smul hm z
    have hc : c ≠ 0 := fun hc => hz (by rw [hc, zero_smul])
    change _ = u (a⁻¹ • c • F.toFun q) + _
    rw [smul_smul, hu, hu, norm_mul, norm_inv, Real.log_mul (by simpa) (by simpa), Real.log_inv]
    ring
  have h2 : (a⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℂ)) (a • F.restrict p) = F.restrict p := by
    change a⁻¹ • a • F.restrict p = _
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have h3 := fderiv_fderiv_comp (h2.symm ▸ contDiffAt_infty.1 (F.contDiffAt_potential hm hu hp).1 2)
    h1
  rw [h3, h3, h2]
  have h4 : (a⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℂ)) (Complex.I • w) =
      Complex.I • (a⁻¹ • ContinuousLinearMap.id ℝ (Fin m → ℂ)) w := smul_comm a⁻¹ Complex.I w
  rw [h4]
  exact hF.levi_potential_nonneg hy hm hFZ hu hp _

end IsHitchinFrame

end FurtherTheory.Faithful

end

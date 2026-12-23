/-
The pairing of the periods of two maps as an integral over the relator polygon.
-/
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Area
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Equivariant

/-!
# Periods of two maps round the relator polygon

Two maps of the half-plane are equivariant for affine actions of the surface group with the same
linear part, which keeps a pairing `B` of the values.  Then the sum over the edges of the relator
polygon of the pairings of the values at the corners is twice the integral over the cones of the
polygon of the density of `B(dP ∧ dQ)`.

## Main definitions

* `FurtherTheory.Faithful.crossDensity`: the density of `B(dP ∧ dQ)`.

## Main results

* `FurtherTheory.Faithful.sum_corner_eq`: the sum over the corners.
-/

open Complex Set MeasureTheory FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
  {P Q : ℂ → V} {z : ℂ}

/-- The density of the product of the differentials of two maps for a pairing of their values. -/
def crossDensity (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : ℂ → V) (z : ℂ) : ℝ :=
  B (fderiv ℝ P z 1) (fderiv ℝ Q z I) - B (fderiv ℝ P z I) (fderiv ℝ Q z 1)

/-- The velocity of the pairing of the values of two maps, one at a time. -/
def crossVelocity (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : ℂ → V) (z v : ℂ) : ℝ :=
  B (P z) (fderiv ℝ Q z v) - B (fderiv ℝ P z v) (Q z)

/-- A form of type `(1, 0)` with the velocity as its real part. -/
def crossForm (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : ℂ → V) (z : ℂ) : ℂ :=
  crossVelocity B P Q z 1 - I * crossVelocity B P Q z I

/-- The real part of the form is the velocity. -/
theorem re_crossForm_mul (v : ℂ) : (crossForm B P Q z * v).re = crossVelocity B P Q z v := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv]
  simp only [crossVelocity, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  simp [crossForm, crossVelocity]
  ring

/-- The derivative of the velocity in a fixed direction. -/
theorem hasFDerivAt_crossVelocity (hP : ContDiffAt ℝ 2 P z) (hQ : ContDiffAt ℝ 2 Q z) (v : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => crossVelocity B P Q w v) L z ∧ ∀ w, L w =
      B (fderiv ℝ P z w) (fderiv ℝ Q z v) + B (P z) (fderiv ℝ (fderiv ℝ Q) z w v) -
        (B (fderiv ℝ (fderiv ℝ P) z w v) (Q z) + B (fderiv ℝ P z v) (fderiv ℝ Q z w)) := by
  have h1 : ∀ {F : ℂ → V}, ContDiffAt ℝ 2 F z → HasFDerivAt F (fderiv ℝ F z) z := fun hF =>
    (hF.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : ∀ {F : ℂ → V}, ContDiffAt ℝ 2 F z → HasFDerivAt (fun w => fderiv ℝ F w v)
      ((fderiv ℝ (fderiv ℝ F) z).flip v) z := fun hF => by
    have := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using this
  refine ⟨_, (B.hasFDerivAt_of_bilinear (h1 hP) (h2 hQ)).sub
    (B.hasFDerivAt_of_bilinear (h2 hP) (h1 hQ)), fun w => ?_⟩
  simp
  ring

/-- The form is smooth and the real part of its differential is twice the density. -/
theorem crossForm_spec (hP : ContDiffOn ℝ 2 P upperHalfPlaneSet)
    (hQ : ContDiffOn ℝ 2 Q upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (crossForm B P Q) upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      (2 * I * dzbar (crossForm B P Q) z).re = 2 * crossDensity B P Q z := by
  have hU := isOpen_upperHalfPlaneSet
  have hd : ∀ {F : ℂ → V}, ContDiffOn ℝ 2 F upperHalfPlaneSet → ∀ v,
      ContDiffOn ℝ 1 (fun w => fderiv ℝ F w v) upperHalfPlaneSet := fun hF v =>
    (hF.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hv : ∀ v, ContDiffOn ℝ 1 (fun w => crossVelocity B P Q w v) upperHalfPlaneSet := fun v =>
    (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
      ((hP.of_le (by norm_num)).prodMk (hd hQ v))).sub
      (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
        ((hd hP v).prodMk (hQ.of_le (by norm_num))))
  refine ⟨(ofRealCLM.contDiff.comp_contDiffOn (hv 1)).sub
    (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (hv I))), fun z hz => ?_⟩
  have hPz := hP.contDiffAt (hU.mem_nhds hz)
  have hQz := hQ.contDiffAt (hU.mem_nhds hz)
  obtain ⟨L₁, h₁, e₁⟩ := hasFDerivAt_crossVelocity (B := B) hPz hQz 1
  obtain ⟨L₂, h₂, e₂⟩ := hasFDerivAt_crossVelocity (B := B) hPz hQz I
  have h : HasFDerivAt (crossForm B P Q)
      (ofRealCLM.comp L₁ - I • ofRealCLM.comp L₂) z :=
    (ofRealCLM.hasFDerivAt.comp z h₁).sub ((ofRealCLM.hasFDerivAt.comp z h₂).const_mul I)
  have sP := hPz.isSymmSndFDerivAt (by simp) 1 I
  have sQ := hQz.isSymmSndFDerivAt (by simp) 1 I
  rw [dzbar, h.fderiv]
  simp [e₁, e₂, crossDensity, sP, sQ]
  ring

/-- The invariant defect of the velocity against chords. -/
def crossDefect (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : ℂ → V) (a z v : ℂ) : ℝ :=
  B (P z - P a) (fderiv ℝ Q z v) - B (fderiv ℝ P z v) (Q z - Q a)

/-- Along an edge the integral of the form is the pairing of the ends and the defect. -/
theorem re_edgeIntegral_crossForm (hP : ContDiffOn ℝ 2 P upperHalfPlaneSet)
    (hQ : ContDiffOn ℝ 2 Q upperHalfPlaneSet) {e e' : ℝ → ℂ} (he : IsEdge e e') :
    (edgeIntegral (crossForm B P Q) e e').re = B (P (e 0)) (Q (e 1)) - B (P (e 1)) (Q (e 0)) +
      ∫ t in (0 : ℝ)..1, crossDefect B P Q (e 0) (e t) (e' t) := by
  have hU := isOpen_upperHalfPlaneSet
  have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (he.hasDerivAt t).continuousAt
  have hT : Continuous fun t => crossForm B P Q (e t) * e' t :=
    ((crossForm_spec hP hQ).1.continuousOn.comp_continuous hec he.mem).mul he.continuous_deriv
  have hd : ∀ {F : ℂ → V}, ContDiffOn ℝ 2 F upperHalfPlaneSet → ∀ t,
      HasDerivAt (fun t => F (e t)) (fderiv ℝ F (e t) (e' t)) t := fun hF t =>
    ((hF.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (he.mem t))).hasFDerivAt.comp_hasDerivAt t (he.hasDerivAt t)
  have hc : ∀ {F : ℂ → V}, ContDiffOn ℝ 2 F upperHalfPlaneSet →
      Continuous fun t => fderiv ℝ F (e t) (e' t) := fun hF =>
    ((hF.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous hec he.mem).clm_apply
      he.continuous_deriv
  have hv : ∀ {F : ℂ → V}, ContDiffOn ℝ 2 F upperHalfPlaneSet → Continuous fun t => F (e t) :=
    fun hF => hF.continuousOn.comp_continuous hec he.mem
  have hB : ∀ {x y : ℝ → V}, Continuous x → Continuous y → Continuous fun t => B (x t) (y t) :=
    fun hx hy => (B.continuous.comp hx).clm_apply hy
  have hG : Continuous fun t => crossDefect B P Q (e 0) (e t) (e' t) :=
    (hB ((hv hP).sub continuous_const) (hc hQ)).sub
      (hB (hc hP) ((hv hQ).sub continuous_const))
  have hTr : Continuous fun t => (crossForm B P Q (e t) * e' t).re := continuous_re.comp hT
  have hre : ∫ t in (0 : ℝ)..1, (crossForm B P Q (e t) * e' t).re =
      (edgeIntegral (crossForm B P Q) e e').re :=
    reCLM.intervalIntegral_comp_comm (hT.intervalIntegrable 0 1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t => B (P (e 0)) (Q (e t)) - B (P (e t)) (Q (e 0)))
    (f' := fun t => (crossForm B P Q (e t) * e' t).re - crossDefect B P Q (e 0) (e t) (e' t))
    (fun t _ => by
      have h1 := (B (P (e 0))).hasFDerivAt.comp_hasDerivAt t (hd hQ t)
      have h2 := (B.flip (Q (e 0))).hasFDerivAt.comp_hasDerivAt t (hd hP t)
      refine (h1.sub h2).congr_deriv ?_
      rw [re_crossForm_mul]
      simp only [crossVelocity, crossDefect, map_sub, _root_.sub_apply,
        ContinuousLinearMap.flip_apply]
      ring) ((hTr.sub hG).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hTr.intervalIntegrable 0 1)
    (hG.intervalIntegrable 0 1), hre] at h
  linarith

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ι : RelatorGroup g →* SL(2, ℝ)}
  {R : RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {c c' : RelatorGroup g → V}

/-- The differential of an equivariant map at a translated point. -/
theorem fderiv_moebius_apply {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)}
    {c : Γ → V} (hP : IsAffineEquivariant ι R c P) (hd : ContDiffOn ℝ 1 P upperHalfPlaneSet) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) (v : ℂ) :
    fderiv ℝ P (moebius (ι γ) z) (deriv (moebius (ι γ)) z * v) = R γ (fderiv ℝ P z v) := by
  obtain ⟨h1, h2⟩ := hP.dz_moebius hd γ hz
  rw [fderiv_apply_eq_dz, fderiv_apply_eq_dz, map_add, map_smul, map_smul, ← h1, ← h2, smul_smul,
    smul_smul, map_mul, mul_comm v, mul_comm (conj v)]

/-- The real part of an integral over a cone. -/
theorem re_coneIntegral {b : ℂ} {e e' : ℝ → ℂ} (he : IsEdge e e') (hb : b ∈ upperHalfPlaneSet)
    {η : ℂ → ℂ} (hη : ContinuousOn η upperHalfPlaneSet) :
    coneIntegral b e e' (fun z => ((η z).re : ℂ)) = ((coneIntegral b e e' η).re : ℂ) := by
  have h1 : ∀ w : ℂ, (w.re : ℂ) = 2⁻¹ * (w + conj w) := fun w => by
    rw [add_conj]; push_cast; ring
  simp only [h1]
  rw [coneIntegral_const_mul, he.coneIntegral_add (η' := fun z => conj (η z)) hb hη
    (continuous_conj.comp_continuousOn hη), coneIntegral_conj]

/-- **The sum over the corners of the relator polygon** of the pairings of the values of two
equivariant maps is twice the integral over its cones of the density of `B(dP ∧ dQ)`. -/
theorem sum_corner_eq (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hP : IsAffineEquivariant ι R c P) (hQ : IsAffineEquivariant ι R c' Q)
    (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) (hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet)
    (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y) :
    ∑ l : Fin (surfaceWord g).length,
      (B (P (relatorCorner ι l)) (Q (relatorCorner ι (l + 1))) -
        B (P (relatorCorner ι (l + 1))) (Q (relatorCorner ι l))) =
      2 * (∑ l, coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l)
        fun z => (crossDensity B P Q z : ℂ)).re := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨hq, hqd⟩ := crossForm_spec (B := B) hPd hQd
  have hP1 : ContDiffOn ℝ 1 P upperHalfPlaneSet := hPd.of_le (by norm_num)
  have hQ1 : ContDiffOn ℝ 1 Q upperHalfPlaneSet := hQd.of_le (by norm_num)
  have hstokes : ∀ l, 2 * (coneIntegral I (relatorEdge h ι l) (relatorEdgeDeriv h ι l)
      fun z => (crossDensity B P Q z : ℂ)).re =
      (edgeIntegral (crossForm B P Q) (relatorEdge h ι l) (relatorEdgeDeriv h ι l)).re +
        ((rayIntegral I (crossForm B P Q) (relatorCorner ι l)).re -
          (rayIntegral I (crossForm B P Q) (relatorCorner ι (l + 1))).re) := fun l => by
    have he := isEdge_relatorEdge h ι l
    have h1 := congrArg re (he.cone_stokes hI hq)
    rw [(relatorEdge_ends hι l).1, (relatorEdge_ends hι l).2, ← coneIntegral_const_mul,
      sub_re, add_re] at h1
    have h2 := re_coneIntegral he hI (η := fun z => 2 * I * dzbar (crossForm B P Q) z)
      (continuousOn_const.mul (continuousOn_dz isOpen_upperHalfPlaneSet hq).2)
    rw [coneIntegral_congr (η' := fun z => 2 * (crossDensity B P Q z : ℂ)) fun z hz => by
      simp only [hqd z (he.coneSet_subset hI hz), ofReal_mul, ofReal_ofNat],
      coneIntegral_const_mul] at h2
    rw [add_sub, ← h1, ← ofReal_re (coneIntegral _ _ _ fun z => 2 * I * dzbar _ z).re, ← h2]
    simp
  rw [re_sum, Finset.mul_sum]
  simp only [hstokes, Finset.sum_add_distrib]
  rw [sum_relatorCorner_sub fun w => (rayIntegral I (crossForm B P Q) w).re, add_zero,
    eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← sum_letterSign_eq_zero fun x =>
    ∫ t in (0 : ℝ)..1, crossDefect B P Q I (basePath (moebius (markedGenerator h x) I) t)
      (basePathDeriv (moebius (markedGenerator h x) I) t)]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨h0, h1⟩ := forwardEdge_ends hι l
  rw [edgeIntegral_relatorEdge]
  unfold forwardEdge forwardEdgeDeriv at *
  generalize hp : moebius (markedGenerator h ((surfaceWord g).get l).1) I = p at *
  have hb := isEdge_basePath p
  have hd : ∫ t in (0 : ℝ)..1, crossDefect B P Q (movedPath (ι (letterShift g l)) (basePath p) 0)
      (movedPath (ι (letterShift g l)) (basePath p) t)
      (movedPathDeriv (ι (letterShift g l)) (basePath p) (basePathDeriv p) t) =
      ∫ t in (0 : ℝ)..1, crossDefect B P Q I (basePath p t) (basePathDeriv p t) :=
    intervalIntegral.integral_congr fun t _ => by
      simp only [movedPath, movedPathDeriv, basePath_zero, crossDefect,
        fderiv_moebius_apply hP hP1 _ (hb.mem t), fderiv_moebius_apply hQ hQ1 _ (hb.mem t),
        hP _ _ (hb.mem t), hQ _ _ (hb.mem t), hP _ _ hI, hQ _ _ hI, add_sub_add_left_eq_sub]
      rw [← map_sub, ← map_sub, hB, hB]
  have hf := re_edgeIntegral_crossForm (B := B) hPd hQd (hb.moved (ι (letterShift g l)))
  rw [hd, h0, h1] at hf
  unfold letterSign
  revert hf
  cases ((surfaceWord g).get l).2 <;> intro hf
  · simp only [cond_false] at hf ⊢
    rw [neg_re, hf, hp]
    ring
  · simp only [cond_true] at hf ⊢
    rw [hf, hp]
    ring

end FurtherTheory.Faithful

/-
The volume of a hyperbolic manifold from a signed covering by ideal simplices.
-/
import Canon.Lemmas.Checks.Lobachevsky.IdealTetrahedron
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerAngles
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ImaginaryPart
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Kleinian.Deformation.Moebius

/-!
# Volumes of ideal simplices and of signed coverings by them

The volume of the ideal simplex with four distinct vertices is the absolute value of the
Bloch–Wigner function at its shape, and the sign of the function is that of the imaginary part of
the shape. If finitely many ideal simplices with integer weights cover hyperbolic 3-space, together
with their translates by the group of a complete hyperbolic manifold, once when counted with signs,
then the Bloch–Wigner function of the weighted sum of their shapes is the volume of the manifold.

## Main results

* `Hyperbolic.volume_idealSimplex`, `Hyperbolic.sign_blochWignerHom_symbol`
* `Hyperbolic.CompleteStructure.sum_blochWignerHom_eq_volume`
-/

noncomputable section

open MeasureTheory Checks.IdealTetrahedronVolume FiniteTypeFoundations
open scoped Real OnePoint Pointwise MatrixGroups

namespace Hyperbolic

/-- Every point above the real line is the third vertex of a triangle with angles. -/
theorem exists_angleVertex_eq {w : ℂ} (hw : 0 < w.im) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = π ∧ angleVertex α β γ = w := by
  have hα : 0 < w.arg := (Complex.arg_nonneg_iff.2 hw.le).lt_of_ne fun e =>
    hw.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have hβ : (1 - w).arg < 0 := Complex.arg_neg_iff.2 (by simpa using hw)
  have hα' : w.arg < π := Complex.arg_lt_pi_iff.2 (.inr hw.ne')
  have hβ' := Complex.neg_pi_lt_arg (1 - w)
  have h1 := Complex.norm_mul_sin_arg w
  have h2 := Complex.norm_mul_cos_arg w
  have h3 := Complex.norm_mul_sin_arg (1 - w)
  have h4 := Complex.norm_mul_cos_arg (1 - w)
  have hs : 0 < ‖1 - w‖ := norm_pos_iff.2 fun e => hβ.ne (by rw [e, Complex.arg_zero])
  have h5 : ‖w‖ * Real.sin (w.arg - (1 - w).arg) = -Real.sin (1 - w).arg := by
    refine mul_left_cancel₀ hs.ne' ?_
    rw [Real.sin_sub]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h3 h4
    linear_combination h1 * (‖1 - w‖ * Real.cos (1 - w).arg) - h2 * (‖1 - w‖ * Real.sin (1 - w).arg)
      + w.im * h4 - w.re * h3 + h3
  have h6 := Real.sin_neg_of_neg_of_neg_pi_lt hβ hβ'
  have h7 : w.arg - (1 - w).arg < π := by
    by_contra! h
    have h8 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h) (by linarith)
    rw [Real.sin_sub_pi] at h8
    nlinarith [norm_nonneg w]
  have h9 := Real.sin_pos_of_pos_of_lt_pi (by linarith) h7
  refine ⟨w.arg, -(1 - w).arg, π - (w.arg - (1 - w).arg), hα, by linarith, by linarith, by ring, ?_⟩
  rw [angleVertex, Real.sin_neg, Real.sin_pi_sub, ← h5, mul_div_cancel_right₀ _ h9.ne',
    Complex.norm_mul_exp_arg_mul_I]

/-- The sum of the values of the Lobachevsky function at the angles of a triangle is positive. -/
theorem sum_lobachevsky_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) : 0 < lobachevsky α + lobachevsky β + lobachevsky γ := by
  rw [← integral_density h]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_density 0 α)
    (fun θ hθ => ?_) hα
  have sc := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have s0 := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sb : 0 < Real.sin (β + θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have st := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have sa : 0 < Real.sin (α - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
  have hpos : 0 < Real.sin (γ + θ) / Real.sin γ - Real.sin β / Real.sin (β + θ) := by
    rw [circle_sub_side hβ hγ h hθ.1 hθ.2]
    positivity
  have hR : 0 < Real.sin β / Real.sin (β + θ) := by positivity
  rw [density_eq hβ hγ h hθ.1 hθ.2]
  have := Real.log_lt_log hpos (sub_lt_self _ hR)
  linarith

/-- A matrix moves the first, the second and the last vertex to `∞`, `0` and `1`, and then the third
one to the shape. -/
theorem exists_smul_idealSimplex_eq (a : Fin 4 → OnePoint ℂ) (ha : Function.Injective a) :
    ∃ g : SL(2, ℂ), g • idealSimplex a = idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ),
      ((PreBloch.shape a ha).1 : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] := by
  obtain ⟨g, h1, h3, h0⟩ := Kleinian.Deformation.exists_moebiusAtInfinity_three
    (p := a 1) (q := a 3) (r := a 0) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  refine ⟨g, ?_⟩
  rw [smul_idealSimplex]
  congr 1
  have hinj := (Kleinian.Deformation.moebiusHomeomorph g).injective
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 fun e : moebiusAtInfinity g (a 2) = ∞ =>
    ha.ne (a₁ := 2) (a₂ := 0) (by decide) (hinj (e.trans h0.symm))
  have hcr := crossRatio_moebiusAtInfinity g (a 0) (a 1) (a 2) (a 3)
  rw [h0, h1, h3, ← hc] at hcr
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · refine hc.symm.trans (congrArg _ ?_)
    refine Eq.trans ?_ hcr
    simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
  · exact h3

/-- A set with a measurable translate is measurable and has the volume of the translate. -/
theorem volume_of_smul_eq {g : SL(2, ℂ)} {T U : Set UpperHalfSpace} (h : g • T = U)
    (hU : NullMeasurableSet U) : NullMeasurableSet T ∧ volume T = volume U := by
  have hg := UpperHalfSpace.measurePreserving_isometryEquiv (moebius g)
  have e : T = moebius g ⁻¹' U := by
    rw [← h]
    exact Set.ext fun p => Set.smul_mem_smul_set_iff.symm
  exact ⟨e ▸ hU.preimage hg.quasiMeasurePreserving, e ▸ hg.measure_preimage hU⟩

/-- The tetrahedron of a triangle is measurable. -/
theorem measurableSet_idealTetrahedronOfAngles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) : MeasurableSet (idealTetrahedronOfAngles α β γ) := by
  convert! UpperHalfSpace.measurableSet_setOf_mem_and_le (measurableSet_triangle (α := α) (β := β))
    (measurable_heightSq (γ := γ)).sqrt
  ext p
  rw [mem_idealTetrahedronOfAngles_iff hα hβ hγ h, ← Real.sqrt_le_left p.t_pos.le]
  rfl

/-- The order of the vertices does not matter. -/
theorem idealSimplex_angleVertex (α β γ : ℝ) :
    idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), (angleVertex α β γ : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ)] = idealTetrahedronOfAngles α β γ := by
  rw [idealTetrahedronOfAngles, ← idealSimplex_comp_equiv _ (Equiv.swap 2 3)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The sign of the Bloch–Wigner function** is the side of the real line. -/
theorem sign_blochWignerHom_symbol (z : PreBloch.Shape) :
    SignType.sign (blochWignerHom (PreBloch.Group.symbol z)) = SignType.sign z.1.im := by
  rw [blochWignerHom_symbol]
  rcases lt_trichotomy z.1.im 0 with him | him | him
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq
      (w := (starRingEnd ℂ) z.1) (by simpa using him)
    rw [wignerShape_eq_neg_sum_lobachevsky hα hβ hγ h him hw.symm, sign_neg him,
      sign_neg (neg_neg_of_pos (sum_lobachevsky_pos hα hβ hγ h))]
  · rw [wignerShape_eq_zero him, him]
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq him
    rw [wignerShape_eq_sum_lobachevsky hα hβ hγ h hw.symm, sign_pos him,
      sign_pos (sum_lobachevsky_pos hα hβ hγ h)]

/-- The volume when three of the vertices are `∞`, `0` and `1`. -/
theorem volume_idealSimplex_standard (z : PreBloch.Shape) :
    NullMeasurableSet (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), (z.1 : OnePoint ℂ),
        ((1 : ℂ) : OnePoint ℂ)]) ∧
      volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), (z.1 : OnePoint ℂ),
        ((1 : ℂ) : OnePoint ℂ)]) = ENNReal.ofReal |wignerShape z| := by
  rcases lt_trichotomy z.1.im 0 with him | him | him
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq
      (w := (starRingEnd ℂ) z.1) (by simpa using him)
    have h' : α + γ + β = π := by linarith
    obtain ⟨g, hg⟩ := exists_smul_idealSimplex_similarity (inv_ne_zero z.2.1) 0 0 z.1 1
    have e : z.1⁻¹ = angleVertex α γ β := by
      have sb := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
      have sc := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
      refine inv_eq_of_mul_eq_one_right ?_
      have hz := congrArg (starRingEnd ℂ) hw
      rw [Complex.conj_conj, angleVertex, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg] at hz
      rw [← hz, angleVertex, mul_mul_mul_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        mul_one, ← Complex.ofReal_mul, div_mul_div_cancel₀ sc.ne', div_self sb.ne',
        Complex.ofReal_one]
    simp only [mul_zero, add_zero, inv_mul_cancel₀ z.2.1, mul_one] at hg
    rw [e] at hg
    have hm := measurableSet_idealTetrahedronOfAngles hα hγ hβ h'
    obtain ⟨h1, h2⟩ := volume_of_smul_eq hg hm.nullMeasurableSet
    refine ⟨h1, h2.trans ((volume_idealTetrahedronOfAngles hα hγ hβ h').trans ?_)⟩
    rw [wignerShape_eq_neg_sum_lobachevsky hα hβ hγ h him hw.symm, abs_neg,
      abs_of_pos (sum_lobachevsky_pos hα hβ hγ h), add_right_comm]
  · have h0 : volume (idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), (z.1 : OnePoint ℂ),
        ((1 : ℂ) : OnePoint ℂ)]) = 0 := by
      refine measure_mono_null (fun p hp => ?_)
        (UpperHalfSpace.volume_setOf_z_mem_eq_zero (N := {w : ℂ | w.im = 0}) ?_)
      · obtain ⟨w, -, -, hw, -⟩ := (mem_idealSimplex_infty_iff _ _ _ p).1 hp
        show p.z.im = 0
        simp [hw, him]
      · exact Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => one_ne_zero
          (α := ℝ) (LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) Complex.I)
    rw [wignerShape_eq_zero him, h0, abs_zero, ENNReal.ofReal_zero]
    exact ⟨.of_null h0, rfl⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, h, hw⟩ := exists_angleVertex_eq him
    rw [wignerShape_eq_sum_lobachevsky hα hβ hγ h hw.symm, ← hw, idealSimplex_angleVertex,
      abs_of_pos (sum_lobachevsky_pos hα hβ hγ h)]
    exact ⟨(measurableSet_idealTetrahedronOfAngles hα hβ hγ h).nullMeasurableSet,
      volume_idealTetrahedronOfAngles hα hβ hγ h⟩

/-- An ideal simplex is measurable up to a null set, and its volume is the absolute value of the
Bloch–Wigner function at its shape. -/
theorem nullMeasurableSet_and_volume_idealSimplex (a : Fin 4 → OnePoint ℂ)
    (ha : Function.Injective a) :
    NullMeasurableSet (idealSimplex a) ∧ volume (idealSimplex a) =
      ENNReal.ofReal |blochWignerHom (PreBloch.Group.symbol (PreBloch.shape a ha))| := by
  obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq a ha
  obtain ⟨h1, h2⟩ := volume_idealSimplex_standard (PreBloch.shape a ha)
  rw [blochWignerHom_symbol, ← h2]
  exact volume_of_smul_eq hg h1

/-- **The volume of an ideal simplex.** -/
theorem volume_idealSimplex (a : Fin 4 → OnePoint ℂ) (ha : Function.Injective a) :
    volume (idealSimplex a) =
      ENNReal.ofReal |blochWignerHom (PreBloch.Group.symbol (PreBloch.shape a ha))| :=
  (nullMeasurableSet_and_volume_idealSimplex a ha).2

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The integral over a fundamental domain of the number of the translates of a point that lie in a
set is the volume of the set. -/
theorem setIntegral_ncard {F T : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    (hT : NullMeasurableSet T) (hT' : volume T ≠ ⊤) :
    IntegrableOn (fun p => ({γ : S.Γ | γ • p ∈ T}.ncard : ℂ)) F ∧
      ∫ p in F, ({γ : S.Γ | γ • p ∈ T}.ncard : ℂ) = (volume T).toReal := by
  have hi : Integrable (T.indicator fun _ => (1 : ℂ)) :=
    (integrableOn_const hT').integrable_indicator₀ hT
  have h := setIntegral_tsum_apply hF hi
  have e (p : UpperHalfSpace) : ∑' γ : S.Γ, T.indicator (fun _ => (1 : ℂ)) (γ.1 p) =
      ({γ : S.Γ | γ • p ∈ T}.ncard : ℂ) := by
    refine (tsum_subtype {γ : S.Γ | γ • p ∈ T} fun _ => (1 : ℂ)).symm.trans ?_
    rw [tsum_const, nsmul_one, Nat.card_coe_set_eq]
  simp only [e] at h
  exact ⟨h.1, h.2.trans (by rw [integral_indicator₀ hT]; simp [Measure.real])⟩

/-- **The volume from a signed covering by ideal simplices.** -/
theorem CompleteStructure.sum_blochWignerHom_eq_volume {ι : Type*} [Fintype ι] (ε : ι → ℤ)
    (a : ι → Fin 4 → OnePoint ℂ) (ha : ∀ t, Function.Injective (a t))
    (hdeg : ∀ᵐ p : UpperHalfSpace, ∑ t, ε t *
      (SignType.sign (PreBloch.shape (a t) (ha t)).1.im : ℤ) *
        ({γ : S.Γ | γ • p ∈ idealSimplex (a t)}.ncard : ℤ) = 1) :
    blochWignerHom (∑ t, ε t • PreBloch.Group.symbol (PreBloch.shape (a t) (ha t))) =
      S.volume.toReal := by
  obtain ⟨F, -, -, hF, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, S.Γ.one_mem, trivial⟩
  have hT t := setIntegral_ncard (S := S) hF (nullMeasurableSet_and_volume_idealSimplex _ (ha t)).1
    (by rw [volume_idealSimplex _ (ha t)]; exact ENNReal.ofReal_ne_top)
  have h : ∫ p in F, (∑ t, ((ε t * SignType.sign (PreBloch.shape (a t) (ha t)).1.im : ℤ) : ℂ) *
      ({γ : S.Γ | γ • p ∈ idealSimplex (a t)}.ncard : ℂ)) = ∫ p in F, (1 : ℂ) := by
    refine integral_congr_ae (ae_restrict_of_ae (hdeg.mono fun p hp => ?_))
    beta_reduce
    exact_mod_cast hp
  rw [integral_finsetSum _ fun t _ => (hT t).1.const_mul _] at h
  have hr : ∑ t, ((ε t * SignType.sign (PreBloch.shape (a t) (ha t)).1.im : ℤ) : ℝ) *
      |blochWignerHom (PreBloch.Group.symbol (PreBloch.shape (a t) (ha t)))| =
        (MeasureTheory.volume F).toReal := by
    simp only [integral_const_mul, (hT _).2, volume_idealSimplex _ (ha _),
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
    rw [integral_const, measureReal_restrict_apply_univ] at h
    simp only [Measure.real, Complex.real_smul, mul_one] at h
    refine Complex.ofReal_injective (Eq.trans ?_ h)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [volume_eq_of_isFundamentalDomain hF, ← hr, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ← sign_blochWignerHom_symbol, Int.cast_mul, mul_assoc]
  congr 1
  rw [SignType.intCast_cast, sign_mul_abs]

end Hyperbolic

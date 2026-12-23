/-
The circle action of a curve on the representations of a surface group in `SU(2)`.
-/
import Canon.Lemmas.Links2.Proofs.GoldmanTwist.TwistFlow
import Canon.Lemmas.SU2Rep.Ergodicity.FlowInvariance

/-!
# The circle action of a curve

The twist flow along a curve becomes an action of the circle when its time is divided by the sine of
the angle of the class on the curve.  The proofs define the action on classes of representations by
this change of the time; officially the surface is cut open along the curve and glued with an
element which has the eigenvectors of the value at the curve.  The two actions agree, the circle
running in the other direction.

## Main results

* `Published2.Links.GoldmanTwist.classSine_eq_sin_angle`: the sine of the angle.
* `Published2.Links.GoldmanTwist.isCircleElement_iff`: the elements with which one glues.
* `Published2.Links.GoldmanTwist.periodTwist_eq_iff`: the circle action.
* `Published2.Links.GoldmanTwist.periodTwist_of_mem_center`: it is trivial at the other classes.
-/

open Matrix SU2Rep Published2.GoldmanTwist
open scoped ComplexConjugate

noncomputable section

namespace Published2.Links.GoldmanTwist

variable {Γ : Type*} [Group Γ]

/-- **The sine of the angle.**  The sine of a class of representations on an element of the group is
the sine of its official angle. -/
theorem classSine_eq_sin_angle (c : Γ) (x : RepSpace Γ) :
    classSine c x = Real.sin (angle c x) :=
  (Real.sin_arccos _).symm

variable {t : ℝ} {h r : specialUnitaryGroup (Fin 2) ℂ}

/-- The angle of an element of `SU(2)` is that of its upper eigenvalue. -/
private theorem exp_arccos (h : specialUnitaryGroup (Fin 2) ℂ) :
    Complex.exp (Real.arccos (h.1.trace.re / 2) * Complex.I) = upperEigenvalue h := by
  have hr : h.1.trace.re / 2 = (h.1 0 0).re := by
    rw [trace_su2, Complex.ofReal_re]
    ring
  have h1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (re_sq_le_one h))
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, hr, Real.cos_arccos h1.1 h1.2]
    rfl
  · rw [Complex.exp_ofReal_mul_I_im, hr, Real.sin_arccos]
    rfl

/-- An element of `SU(2)` is central exactly when its eigenvalues are real. -/
private theorem mem_center_iff : h ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) ↔
    (upperEigenvalue h).im = 0 := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag h
  have hc : h ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) ↔
      k * h * k⁻¹ ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) := by
    rw [(inferInstance : (Subgroup.center _).Normal).mem_comm_iff, inv_mul_cancel_left]
  rw [hc, hk, Subgroup.mem_center_iff, ← Complex.conj_eq_iff_im]
  constructor
  · intro H
    have h1 : (su2Mk 0 1 (by simp)).1 * _ = _ * (su2Mk 0 1 (by simp)).1 :=
      congrArg Subtype.val (H (su2Mk 0 1 (by simp)))
    have h2 := congrFun (congrFun h1 0) 1
    rw [coe_su2Diag] at h2
    simpa [su2Mk, mul_apply, Fin.sum_univ_two] using h2
  · intro h0 g
    have hs : (su2Diag _ (normSq_upperEigenvalue h)).1 =
        upperEigenvalue h • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [coe_su2Diag, h0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine Subtype.ext ?_
    show g.1 * _ = _ * g.1
    rw [hs]
    simp

/-- A diagonal element acts on vectors by its two entries. -/
private theorem su2Diag_mulVec {w : ℂ} (hw : Complex.normSq w = 1) (u : Fin 2 → ℂ) :
    (su2Diag w hw).1 *ᵥ u = ![w * u 0, conj w * u 1] := by
  rw [coe_su2Diag]
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

/-- The element with which the official circle action glues is on the one-parameter subgroup of the
twist flow, at the time that is the given fraction of the period. -/
theorem isCircleElement_iff (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    IsCircleElement t h r ↔ r = twistPower (t * (2 * Real.pi / (upperEigenvalue h).im)) h := by
  have hz := mt mem_center_iff.2 hh
  have hexp := exp_arccos h
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag h
  have hw : Complex.exp ((t * (2 * Real.pi / (upperEigenvalue h).im) *
      (upperEigenvalue h).im : ℝ) * Complex.I) = Complex.exp (2 * Real.pi * t * Complex.I) := by
    rw [mul_assoc, div_mul_cancel₀ _ hz]
    push_cast
    ring_nf
  have hact : ∀ (A B : specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ),
      (A * B).1 *ᵥ v = A.1 *ᵥ (B.1 *ᵥ v) := fun A B v => (mulVec_mulVec v A.1 B.1).symm
  have hinv : ∀ v, (k⁻¹).1 *ᵥ (k.1 *ᵥ v) = v := fun v => by
    rw [← hact, inv_mul_cancel]
    exact one_mulVec v
  have hinv' : ∀ v, k.1 *ᵥ ((k⁻¹).1 *ᵥ v) = v := fun v => by
    rw [← hact, mul_inv_cancel]
    exact one_mulVec v
  have hneg : ∀ b : ℝ, Complex.exp (-(b * Complex.I)) = conj (Complex.exp (b * Complex.I)) :=
    fun b => by rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hzz : conj (upperEigenvalue h) ≠ upperEigenvalue h := fun e =>
    hz (Complex.conj_eq_iff_im.1 e)
  have hdiag : ∀ v, (su2Diag _ (normSq_upperEigenvalue h)).1 *ᵥ (k.1 *ᵥ v) = k.1 *ᵥ (h.1 *ᵥ v) :=
    fun v => by rw [← hk, hact, hact, hinv]
  have hW : Complex.normSq (Complex.exp (2 * Real.pi * t * Complex.I)) = 1 := by
    rw [← hw, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [twistPower_eq _ hk, su2Diag_congr (hw := hW) hw]
  unfold IsCircleElement
  constructor
  · rintro ⟨-, H⟩
    have key : ∀ (s : ℤˣ) v, (su2Diag _ (normSq_upperEigenvalue h)).1 *ᵥ v =
        Complex.exp (s * Real.arccos (h.1.trace.re / 2) * Complex.I) • v →
        (k * r * k⁻¹).1 *ᵥ v = Complex.exp (s * (2 * Real.pi * t) * Complex.I) • v := by
      intro s v hv
      have h1 := hdiag ((k⁻¹).1 *ᵥ v)
      rw [hinv', hv] at h1
      rw [hact, hact, H s ((k⁻¹).1 *ᵥ v) (by rw [← hinv (h.1 *ᵥ _), ← h1, mulVec_smul]),
        mulVec_smul, hinv']
    have h1 := congrFun (key 1 ![1, 0] (by
      rw [su2Diag_mulVec, Units.val_one, Int.cast_one, one_mul, exp_arccos]
      ext i
      fin_cases i <;> simp)) 0
    have h2 := congrFun (key (-1) ![0, 1] (by
      rw [su2Diag_mulVec, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_mul, hneg, exp_arccos]
      ext i
      fin_cases i <;> simp)) 0
    have h3 : k * r * k⁻¹ = su2Diag (Complex.exp (2 * Real.pi * t * Complex.I)) hW :=
      su2_ext (by simpa [mulVec, dotProduct, Fin.sum_univ_two, su2Diag, su2Mk] using h1)
        (by simpa [mulVec, dotProduct, Fin.sum_univ_two, su2Diag, su2Mk] using h2)
    rw [← h3]
    group
  · rintro rfl
    refine ⟨hh, fun s v hv => ?_⟩
    have h1 := hdiag v
    rw [hv, su2Diag_mulVec, mulVec_smul] at h1
    rw [hact, hact, su2Diag_mulVec]
    suffices hs : ![Complex.exp (2 * Real.pi * t * Complex.I) * (k.1 *ᵥ v) 0,
        conj (Complex.exp (2 * Real.pi * t * Complex.I)) * (k.1 *ᵥ v) 1] =
          Complex.exp (s * (2 * Real.pi * t) * Complex.I) • (k.1 *ᵥ v) by
      rw [hs, mulVec_smul, hinv]
    generalize k.1 *ᵥ v = u at h1 ⊢
    have hb := hneg (2 * Real.pi * t)
    push_cast at hb
    rcases Int.units_eq_one_or s with rfl | rfl
    · have h0 : u 1 = 0 := by
        have := congrFun h1 1
        rw [Units.val_one, Int.cast_one, one_mul, exp_arccos] at this
        exact (mul_eq_mul_right_iff.1 this).resolve_left hzz
      ext i
      fin_cases i <;> simp [h0]
    · have h0 : u 0 = 0 := by
        have := congrFun h1 0
        rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul, hneg,
          exp_arccos] at this
        exact (mul_eq_mul_right_iff.1 this).resolve_left hzz.symm
      ext i
      fin_cases i <;> simp [h0, hb]

variable {g : ℕ} {a b : Fin g → Γ}

/-- **The circle action.**  At the class of a representation `ρ` whose value at the curve is not
central, the circle action of the proofs is the official one: at the time `t` the class goes to that
of the official twist of `ρ` along the curve by the official circle element at the time `-t`. -/
theorem periodTwist_eq_iff (hab : IsStandardGenerators a b) (T : TwistCurve g)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ρ (curveValue T (standardTuple a b)) ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ))
    {y : RepSpace Γ} : hab.periodTwist T t (RepSpace.mk ρ) = y ↔
      ∃ ζ ρ', IsCircleElement (-t) (ρ (curveValue T (standardTuple a b))) ζ ∧
        IsTwist (Subgroup.closure (cutLoops (standardTuple a b) T))
          (crossingLoop (standardTuple a b) T) ζ ρ ρ' ∧ RepSpace.mk ρ' = y := by
  simp only [isCircleElement_iff hρ, neg_mul, exists_and_left, exists_eq_left,
    isTwist_iff_twistHom hab]
  rw [hab.periodTwist_coe, hab.twistClass_mk, twistPeriod, classSine_mk]

/-- At the classes of the other representations the circle action of the proofs is trivial. -/
theorem periodTwist_of_mem_center (hab : IsStandardGenerators a b) (T : TwistCurve g)
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ρ (curveValue T (standardTuple a b)) ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    hab.periodTwist T t (RepSpace.mk ρ) = RepSpace.mk ρ := by
  rw [hab.periodTwist_coe, twistPeriod, classSine_mk, mem_center_iff.1 hρ, div_zero, mul_zero,
    hab.twistClass_zero]

end Published2.Links.GoldmanTwist

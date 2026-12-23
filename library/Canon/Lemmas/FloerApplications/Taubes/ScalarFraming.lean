/-
The empty border is a canonical framing of the end operator with a nondegenerate scalar
potential.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation
import Canon.Lemmas.InstantonFloer.Framing

/-!
# Framings of scalar end operators

For `c` outside `2π ℤ` the operator `∂ₛ + i ∂ₜ + c` is complex linear and bijective on the
admitted functions, so the border without unknowns and equations is a complex framing and is
canonical.

## Main results

* `FarFloer.Taubes.isFraming_emptyBorder`, `isCanonicalFraming_emptyBorder`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter SingularInstanton

noncomputable section

namespace FarFloer.Taubes

/-- The border without unknowns and equations. -/
def emptyBorder : Border CylinderField CylinderField :=
  Border.ofComplex (fun f s t => Complex.I * f s t) 0 0 Fin.elim0 (fun _ => Fin.elim0) 0

/-- The admitted functions form a real vector space. -/
def cylinderSubmodule : Submodule ℝ CylinderField where
  carrier := cylinderFields
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl, ⟨1, one_pos, 0, fun _ _ _ => by simp⟩,
    fun _ _ => ⟨0, fun _ _ _ => by simp⟩⟩
  add_mem' := fun {f g} hf hg => by
    obtain ⟨δ, hδ, h⟩ := exists_exp_bound hf
    obtain ⟨δ', hδ', h'⟩ := exists_exp_bound hg
    refine mem_cylinderFields ⟨hf.1.add hg.1, fun s => (hf.2.1 s).add (hg.2.1 s)⟩
      (lt_min hδ hδ') fun a ha had => ?_
    obtain ⟨C, hC⟩ := h a ha (had.trans (min_le_left _ _))
    obtain ⟨D, hD⟩ := h' a ha (had.trans (min_le_right _ _))
    exact ⟨C + D, fun s t => (norm_add_le _ _).trans
      ((add_le_add (hC s t) (hD s t)).trans (add_mul _ _ _).ge)⟩
  smul_mem' := fun r f hf => by
    obtain ⟨δ, hδ, h⟩ := exists_exp_bound hf
    refine mem_cylinderFields ⟨hf.1.const_smul r, fun s t => congrArg (r • ·) (hf.2.1 s t)⟩ hδ
      fun a ha had => ?_
    obtain ⟨C, hC⟩ := h a ha had
    exact ⟨‖r‖ * C, fun s t => (norm_smul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hC s t) (norm_nonneg r)).trans (mul_assoc _ _ _).ge)⟩

/-- The subspace of admitted functions has the admitted functions as its elements. -/
theorem coe_cylinderSubmodule : (cylinderSubmodule : Set CylinderField) = cylinderFields := rfl

variable {c : ℝ}

/-- On the admitted functions the scalar operator is linear. -/
theorem isLinearOn_scalar (c : ℝ) :
    IsLinearOn (cylinderOperator fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ) cylinderFields
      cylinderFields := by
  refine ⟨⟨cylinderSubmodule, rfl, ?_, ?_⟩, cylinderSubmodule, rfl⟩
  · intro u v
    funext s t
    have hu := isPeriodicField_of_mem u.2
    have hv := isPeriodicField_of_mem v.2
    show cylinderOperator _ ((u : CylinderField) + v) s t = _
    rw [Pi.add_apply, Pi.add_apply, cylinderOperator_scalar, cylinderOperator_scalar,
      cylinderOperator_scalar]
    have e1 : timeDerivative ((u : CylinderField) + v) s t =
        timeDerivative u s t + timeDerivative v s t :=
      ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt.add
        (hv.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
    have e2 : circleDerivative ((u : CylinderField) + v) s t =
        circleDerivative u s t + circleDerivative v s t :=
      ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.add
        (hv.hasDerivAt_snd s t).differentiableAt.hasDerivAt).deriv
    rw [e1, e2]
    simp only [Pi.add_apply]
    ring
  · intro r u
    funext s t
    have hu := isPeriodicField_of_mem u.2
    show cylinderOperator _ (r • (u : CylinderField)) s t = _
    rw [Pi.smul_apply, Pi.smul_apply, cylinderOperator_scalar, cylinderOperator_scalar]
    have e1 : timeDerivative (r • (u : CylinderField)) s t = r • timeDerivative u s t :=
      ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt.const_smul r).deriv
    have e2 : circleDerivative (r • (u : CylinderField)) s t = r • circleDerivative u s t :=
      ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_smul r).deriv
    rw [e1, e2]
    simp only [Pi.smul_apply, Complex.real_smul]
    ring

/-- The empty border frames every real scalar operator. -/
theorem isFraming_emptyBorder (c : ℝ) :
    emptyBorder.IsFraming (cylinderOperator fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      cylinderFields cylinderFields cylinderForms := by
  have h0 : ∀ p : Fin emptyBorder.m → ℝ, p = Fin.elim0 := fun p => funext fun i => i.elim0
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun u _ v _ => funext fun i => i.elim0,
    fun r u _ => funext fun i => i.elim0, fun f hf y => ?_⟩
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := existsUnique_cylinderFields c hf
  refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun x hx => Prod.ext ?_
    (h0 x.2)⟩
  · simp only [Border.extend, hu']
    exact add_eq_left.2 (Finset.sum_eq_zero fun j _ => j.elim0)
  · refine huniq x.1 ⟨hx.1, ?_⟩
    have h := congrArg Prod.fst hx.2
    simp only [Border.extend] at h
    rwa [Finset.sum_eq_zero fun j _ => j.elim0, add_zero] at h

/-- It is a complex framing. -/
theorem isComplexFraming_emptyBorder (c : ℝ) :
    emptyBorder.IsComplexFraming (cylinderOperator fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms :=
  ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0, rfl, fun _ _ i => i.elim0, isFraming_emptyBorder c⟩

/-- Along a constant path of scalar operators the empty border is carried to itself with sign
one. -/
theorem transportSign_emptyBorder (c : ℝ) :
    TransportSign (fun _ => cylinderOperator fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      cylinderFields cylinderFields cylinderForms emptyBorder emptyBorder 1 := by
  refine ⟨fun t _ => isLinearOn_scalar c, 0, ![0, 1], fun _ => emptyBorder, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ _ _ => isFraming_emptyBorder c,
    fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩, ?_⟩
  rw [relSign_self (isFraming_emptyBorder c) cylinderSubmodule.zero_mem]
  · simp
  · exact cylinderSubmodule.zero_mem
  · funext s t
    simp [cylinderOperator, deriv_const]

/-- A scalar switched potential is constant. -/
theorem switchedPotential_scalar (c : ℝ) :
    switchedPotential (fun _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ)
        (fun _ => complexPart ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ)) =
      fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  funext s t
  have h : complexPart ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ) =
      (c : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
    ext z
    simp only [complexPart, mulI, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination (-(1 / 2) * (c : ℂ) * z) * Complex.I_mul_I
  simp only [switchedPotential, h]
  module

/-- The scalar potential is nondegenerate off `2π ℤ`. -/
theorem isNondegeneratePotential_const (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    IsNondegeneratePotential fun _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  intro ξ hd hp h
  have hz : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp ((-c * t : ℝ) * Complex.I) * ξ t) 0 t :=
    fun t => by
      have h1 := ((((hasDerivAt_id t).const_mul (-c)).ofReal_comp).mul_const Complex.I).cexp.fun_mul
        (hd t).hasDerivAt
      have h2 := h t
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h2
      refine h1.congr_deriv ?_
      simp only [id]
      push_cast
      linear_combination (Complex.exp (-(c : ℂ) * t * Complex.I) * -Complex.I) * h2 +
        (Complex.exp (-(c : ℂ) * t * Complex.I) * deriv ξ t) * Complex.I_mul_I
  have hconst : ∀ t, Complex.exp ((-c * t : ℝ) * Complex.I) * ξ t = ξ 0 := fun t => by
    simpa using is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) t 0
  have h1 := hconst 1
  rw [show ξ 1 = ξ 0 by simpa using hp 0] at h1
  have h0 : ξ 0 = 0 := by
    by_contra h0
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 ((mul_eq_right₀ h0).1 h1)
    have h2 := congrArg Complex.im hm
    simp at h2
    exact hc (-m) (by push_cast; linarith)
  funext t
  simpa [h0, Complex.exp_ne_zero] using hconst t

/-- The empty border is a canonical framing of a nondegenerate scalar potential. -/
theorem isCanonicalFraming_emptyBorder (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    IsCanonicalFraming (fun _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ) emptyBorder := by
  refine ⟨fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ, ⟨rfl, continuous_const,
    fun r _ => ⟨contDiff_const, fun t => rfl, fun t v w => ?_, isNondegeneratePotential_const hc⟩,
    fun t v => ?_⟩, emptyBorder, ?_, ?_⟩
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← Complex.real_smul,
      real_inner_smul_left, real_inner_smul_right]
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  · simp only [switchedPotential_scalar]
    exact isComplexFraming_emptyBorder c
  · simp only [switchedPotential_scalar]
    exact transportSign_emptyBorder c

end FarFloer.Taubes

end

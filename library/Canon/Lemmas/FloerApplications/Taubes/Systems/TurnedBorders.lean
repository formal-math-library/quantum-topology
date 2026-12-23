/-
Functions on the cylinder in any frame that turns.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FramedLoop
import Canon.Lemmas.FloerApplications.Taubes.Signs.TurnedBorders
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns

/-!
# Framings on the cylinder in turning frames

Functions on the cylinder can be moved in the angle and read in a frame given by a periodic function
with values in the unit circle. This carries the operators of ends to each other, together with
their framings, and does not change relative signs. Canonical framings become canonical ones.

## Main definition

* `FarFloer.Taubes.turnedField θ u`: the functions in the new frame.

## Main results

* `FarFloer.Taubes.isFraming_turnedBorder`, `FarFloer.Taubes.relSign_turnedBorder`
* `FarFloer.Taubes.IsCanonicalFraming.turnedBorder`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Function Set
open SingularInstanton (Border relSign)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FarFloer.Taubes

/-- The functions on the cylinder at another time and in a frame that turns. -/
def turnedField (θ : ℝ) (u : ℝ → ℂ) : CylinderField →ₗ[ℝ] CylinderField where
  toFun f s t := conj (u t) * f s (t + θ)
  map_add' _ _ := funext fun _ => funext fun _ => mul_add _ _ _
  map_smul' c _ := funext fun _ => funext fun _ => mul_smul_comm c _ _

variable {θ : ℝ} {u : ℝ → ℂ} {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A A₀ : ℝ → ℂ →L[ℝ] ℂ}
  {b c : Border CylinderField CylinderField} {f : CylinderField}

/-- A frame that turns with constant speed. -/
theorem turnBorder_eq (k : ℤ) (θ : ℝ) (b : Border CylinderField CylinderField) :
    turnBorder k θ b = turnedBorder θ (fun t => exp (2 * Real.pi * k * t * I)) b := by
  have h (t : ℝ) : conj (exp (2 * Real.pi * k * t * I)) = exp (-(2 * Real.pi * k * t * I)) := by
    rw [← exp_conj]
    simp [conj_ofNat]
  refine congrArg (Sigma.mk b.m) (congrArg (Sigma.mk b.n) (congrArg₂ Prod.mk (funext fun j =>
    funext fun s => funext fun t => ?_) (congrArg (·, b.M) (funext fun f => congrArg b.Q ?_))))
  · exact congrArg (· * _) (h t).symm
  · funext s t
    change exp (2 * Real.pi * k * (t - θ) * I) * _ = exp (2 * Real.pi * k * (t - θ : ℝ) * I) * _
    rw [ofReal_sub]

theorem complexPart_framedLoop (c θ : ℝ) (u : ℝ → ℂ) (A : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) :
    complexPart (framedLoop c θ u A t) = framedLoop c θ u (fun t => complexPart (A t)) t := by
  have h (L : ℂ →L[ℝ] ℂ) (z : ℂ) : complexPart L z = 1 / 2 * (L z - I * L (I * z)) := by
    simp [complexPart, mulI]
  refine ContinuousLinearMap.ext fun z => ?_
  rw [framedLoop_apply, h, h, framedLoop_apply, framedLoop_apply, mul_left_comm _ I z]
  linear_combination -(1 / 2) * (I * conj (u t) * deriv u t * z) * I_mul_I

/-- A frame that turns in a frame that turns. -/
theorem framedLoop_framedLoop (c θ φ : ℝ) {u' : ℝ → ℂ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ u') (h1 : ∀ t, ‖u' t‖ = 1) (A : ℝ → ℂ →L[ℝ] ℂ) :
    framedLoop 1 θ u (framedLoop c φ u' A) =
      framedLoop c (c * θ + φ) (fun t => u' (t + θ) * u t) A := by
  refine funext fun t => ContinuousLinearMap.ext fun z => ?_
  have h2 : deriv (fun t => u' (t + θ) * u t) t =
      deriv u' (t + θ) * u t + u' (t + θ) * deriv u t :=
    (((hu' (t + θ)).hasDerivAt.comp_add_const t θ).fun_mul (hu t).hasDerivAt).deriv
  have h3 : conj (u' (t + θ)) * u' (t + θ) = 1 := by
    rw [conj_mul', h1]
    simp
  have h4 : c * (1 * t + θ) + φ = c * t + (c * θ + φ) := by ring
  rw [framedLoop_apply, framedLoop_apply, framedLoop_apply, h2, h4, one_mul, ofReal_one, one_mul,
    map_mul conj, mul_assoc (u' _)]
  linear_combination -(I * conj (u t) * deriv u t * z) * h3

theorem switchedPotential_framedLoop (θ : ℝ) (u : ℝ → ℂ) (A A₀ : ℝ → ℂ →L[ℝ] ℂ) :
    switchedPotential (framedLoop 1 θ u A) (framedLoop 1 θ u A₀) =
      fun s => framedLoop 1 θ u (switchedPotential A A₀ s) := by
  refine funext fun s => funext fun t => ContinuousLinearMap.ext fun z => ?_
  simp only [switchedPotential, add_apply, smul_apply, framedLoop_apply, real_smul]
  push_cast
  ring

/-- A frame that turns in a frame that turns. -/
theorem turnedBorder_turnedBorder (θ θ' : ℝ) (u u' : ℝ → ℂ)
    (b : Border CylinderField CylinderField) : turnedBorder θ u (turnedBorder θ' u' b) =
      turnedBorder (θ + θ') (fun t => u' (t + θ) * u t) b := by
  refine congrArg (Sigma.mk b.m) (congrArg (Sigma.mk b.n) (congrArg₂ Prod.mk (funext fun j =>
    funext fun s => funext fun t => ?_) (congrArg (·, b.M) (funext fun f => congrArg b.Q ?_))))
  · change conj (u t) * (conj (u' (t + θ)) * b.ψ j s (t + θ + θ')) = _
    rw [map_mul, add_assoc]
    ring
  · funext s t
    have h : t - θ' - θ = t - (θ + θ') := by ring
    have h' : t - θ' = t - (θ + θ') + θ := by ring
    change u' (t - θ') * (u (t - θ' - θ) * f s (t - θ' - θ)) = _
    rw [h, h', mul_assoc]

section Frame

variable (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1)

include h1 in
private theorem conj_mul_self (t : ℝ) : conj (u t) * u t = 1 := by
  rw [conj_mul', h1]
  simp

include h1 in
theorem turnedField_left_inv (θ : ℝ) (f : CylinderField) :
    (fun s t => u (t - θ) * turnedField θ u f s (t - θ)) = f := by
  funext s t
  change u (t - θ) * (conj (u (t - θ)) * f s (t - θ + θ)) = f s t
  rw [sub_add_cancel, ← mul_assoc, mul_comm (u _), conj_mul_self h1, one_mul]

include h1 in
theorem turnedField_right_inv (θ : ℝ) (f : CylinderField) :
    turnedField θ u (fun s t => u (t - θ) * f s (t - θ)) = f := by
  funext s t
  change conj (u t) * (u (t + θ - θ) * f s (t + θ - θ)) = f s t
  rw [add_sub_cancel_right, ← mul_assoc, conj_mul_self h1, one_mul]

include hu hp h1

theorem turnedField_mem_cylinderFields_iff :
    turnedField θ u f ∈ cylinderFields ↔ f ∈ cylinderFields := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← turnedField_left_inv h1 θ f]
    simp only [sub_eq_add_neg]
    exact mul_comp_add_mem_cylinderFields (hu.comp (contDiff_id.add contDiff_const))
      (fun t => (congrArg u (add_right_comm t 1 _)).trans (hp _)) (fun t => h1 _) h (-θ)
  · exact mul_comp_add_mem_cylinderFields (conjCLE.contDiff.comp hu)
      (fun t => congrArg conj (hp t)) (fun t => by simp [h1]) h θ

omit hp in
/-- The operators correspond. -/
theorem cylinderOperator_turnedField (hf : f ∈ cylinderFields) :
    cylinderOperator (fun s => framedLoop 1 θ u (S s)) (turnedField θ u f) =
      turnedField θ u (cylinderOperator S f) := by
  funext s t
  have h2 := (isPeriodicField_of_mem hf).hasDerivAt_fst s (t + θ)
  have h3 := (isPeriodicField_of_mem hf).hasDerivAt_snd s (t + θ)
  have h4 : HasDerivAt (fun t => conj (u t)) (conj (deriv u t)) t :=
    conjCLE.hasFDerivAt.comp_hasDerivAt t (hu.differentiable (by simp) t).hasDerivAt
  have h5 : deriv (fun s' => turnedField θ u f s' t) s =
      conj (u t) * deriv (fun s' => f s' (t + θ)) s :=
    (h2.const_mul (conj (u t))).deriv.trans (congrArg _ h2.deriv.symm)
  have h6 : deriv (turnedField θ u f s) t =
      conj (deriv u t) * f s (t + θ) + conj (u t) * deriv (f s) (t + θ) :=
    (h4.mul (h3.comp_add_const t θ)).deriv.trans (by rw [h3.deriv])
  have h7 : conj (deriv u t) * u t + conj (u t) * deriv u t = 0 := by
    have h := (h4.fun_mul (hu.differentiable (by simp) t).hasDerivAt).unique
      ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (.of_forall (conj_mul_self h1)))
    simpa using h
  have h8 := conj_mul_self h1 t
  change deriv (fun s' => turnedField θ u f s' t) s + I * deriv (turnedField θ u f s) t +
    framedLoop 1 θ u (S s) t (conj (u t) * f s (t + θ)) = conj (u t) *
      (deriv (fun s' => f s' (t + θ)) s + I * deriv (f s) (t + θ) + S s (t + θ) (f s (t + θ)))
  have h9 : u t * (conj (u t) * f s (t + θ)) = f s (t + θ) := by
    linear_combination f s (t + θ) * h8
  rw [h5, h6, framedLoop_apply, h9, one_mul, ofReal_one, one_mul]
  linear_combination (I * conj (u t) * f s (t + θ)) * h7 -
    (I * conj (deriv u t) * f s (t + θ)) * h8

/-- Functions, right-hand sides and all forms correspond. -/
theorem isIdentification_turnedField_univ (θ : ℝ) :
    IsIdentification (turnedField θ u) (turnedField θ u) cylinderSubmodule cylinderSubmodule univ
      cylinderFields cylinderFields univ := by
  have h : BijOn (turnedField θ u) cylinderFields cylinderFields :=
    ⟨fun f => (turnedField_mem_cylinderFields_iff hu hp h1).2,
      fun f _ g _ hfg => by
        rw [← turnedField_left_inv h1 θ f, hfg, turnedField_left_inv h1],
      fun f hf => ⟨_, (turnedField_mem_cylinderFields_iff hu hp h1).1
        (by rwa [turnedField_right_inv h1]), turnedField_right_inv h1 θ f⟩⟩
  exact ⟨h, h, eq_univ_of_forall fun q => ⟨fun f => q fun s t => u (t - θ) * f s (t - θ), trivial,
    funext fun f => congrArg q (turnedField_left_inv h1 θ f)⟩⟩

/-- Functions, right-hand sides and evaluations correspond. -/
theorem isIdentification_turnedField (θ : ℝ) :
    IsIdentification (turnedField θ u) (turnedField θ u) cylinderSubmodule cylinderSubmodule
      cylinderForms cylinderFields cylinderFields cylinderForms := by
  refine { isIdentification_turnedField_univ hu hp h1 θ with
    image_eq := Subset.antisymm ?_ ?_ }
  · rintro _ ⟨_, ⟨s, t, w, rfl⟩, rfl⟩
    exact ⟨s, t + θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (conj (u t))), rfl⟩
  · rintro _ ⟨s, t, w, rfl⟩
    exact ⟨_, ⟨s, t - θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (u (t - θ))), rfl⟩,
      funext fun f => congrArg w (congrFun (congrFun (turnedField_left_inv h1 θ f) s) t)⟩

omit hu hp in
theorem isReading_turnedBorder (θ : ℝ) (b : Border CylinderField CylinderField) :
    IsReading (turnedField θ u) (turnedField θ u) b (turnedBorder θ u b) :=
  ⟨_, rfl, fun f => congrArg b.Q (turnedField_left_inv h1 θ f)⟩

omit hu hp h1 in
/-- The forms of a border in the new frame are admitted. -/
private theorem turnedBorder_mem_cylinderForms (θ : ℝ) (u : ℝ → ℂ)
    (hb : ∀ i, (fun f => b.Q f i) ∈ cylinderForms) (i : Fin b.n) :
    (fun f => (turnedBorder θ u b).Q f i) ∈ cylinderForms := by
  obtain ⟨s, t, w, h⟩ := hb i
  exact ⟨s, t - θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (u (t - θ))), funext fun f => congrFun h _⟩

/-- **Framings in turning frames.** -/
theorem isFraming_turnedBorder (θ : ℝ) (hb : b.IsFraming (cylinderOperator (switchedPotential A A₀))
      cylinderFields cylinderFields cylinderForms) :
    (turnedBorder θ u b).IsFraming (cylinderOperator
      (switchedPotential (framedLoop 1 θ u A) (framedLoop 1 θ u A₀))) cylinderFields cylinderFields
        cylinderForms := by
  rw [switchedPotential_framedLoop]
  exact (isReading_turnedBorder h1 θ b).isFraming' (isIdentification_turnedField hu hp h1 θ)
    (fun _ hf => ⟨cylinderOperator_turnedField hu h1 hf,
      (turnedField_mem_cylinderFields_iff hu hp h1).1⟩)
    (turnedBorder_mem_cylinderForms θ u hb.2.1) hb

/-- **Relative signs** do not change in turning frames. -/
theorem relSign_turnedBorder (θ : ℝ) (hb : b.IsFraming (cylinderOperator (switchedPotential A A₀))
      cylinderFields cylinderFields cylinderForms)
    (hc : c.IsFraming (cylinderOperator (switchedPotential A A₀)) cylinderFields cylinderFields
      cylinderForms) :
    relSign (cylinderOperator (switchedPotential (framedLoop 1 θ u A) (framedLoop 1 θ u A₀)))
      cylinderFields cylinderFields cylinderForms (turnedBorder θ u b) (turnedBorder θ u c) =
      relSign (cylinderOperator (switchedPotential A A₀)) cylinderFields cylinderFields
        cylinderForms b c := by
  have h2 := isFraming_turnedBorder hu hp h1 θ hb
  have h3 := isFraming_turnedBorder hu hp h1 θ hc
  rw [switchedPotential_framedLoop] at h2 h3 ⊢
  exact (isReading_turnedBorder h1 θ b).relSign_eq (isIdentification_turnedField hu hp h1 θ)
    (fun _ hf => ⟨cylinderOperator_turnedField hu h1 hf,
      (turnedField_mem_cylinderFields_iff hu hp h1).1⟩) (isReading_turnedBorder h1 θ c) hb hc h2 h3

/-- Symmetric loops in a turning frame. -/
theorem _root_.EmbeddedContact.Ends.IsSymmetricLoop.framedLoop (hA : IsSymmetricLoop A) (θ : ℝ) :
    IsSymmetricLoop (framedLoop 1 θ u A) := by
  have hd (t : ℝ) : HasDerivAt u (deriv u t) t := (hu.differentiable (by simp) t).hasDerivAt
  refine ⟨?_, fun t => ?_, fun t v w => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun t => A (1 * t + θ) :=
      hA.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
    have h3 : ContDiff ℝ ∞ fun t => conj (u t) := conjCLE.contDiff.comp hu
    have h4 : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.1 hu).2
    have h5 : ContDiff ℝ ∞ fun t => u t • ContinuousLinearMap.id ℝ ℂ := hu.smul contDiff_const
    exact ((h3.smul (h2.clm_comp h5)).const_smul (1 : ℝ)).add
      (((contDiff_const.mul h3).mul h4).smul contDiff_const)
  · have h2 : deriv u (t + 1) = deriv u t := by
      rw [← deriv_comp_add_const, funext hp]
    rw [EmbeddedContact.framedLoop, EmbeddedContact.framedLoop, hp t, h2, mul_add, add_right_comm,
      mul_one, hA.periodic]
  · have h2 : conj (deriv u t) * u t + conj (u t) * deriv u t = 0 := by
      have h := ((conjCLE.hasFDerivAt.comp_hasDerivAt t (hd t)).fun_mul (hd t)).unique
        ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq (.of_forall (conj_mul_self h1)))
      simpa using h
    have h3 : conj (I * conj (u t) * deriv u t) = I * conj (u t) * deriv u t := by
      simp only [map_mul, conj_I, conj_conj]
      linear_combination -I * h2
    have h4 := hA.inner_apply (1 * t + θ) (u t * v) (u t * w)
    rw [framedLoop_apply, framedLoop_apply]
    generalize A (1 * t + θ) (u t * v) = x at h4
    generalize A (1 * t + θ) (u t * w) = y at h4
    generalize I * conj (u t) * deriv u t = r at h3
    rw [Complex.inner, Complex.inner] at h4 ⊢
    have h5 : w * conj ((1 : ℝ) * (conj (u t) * x) + r * v) =
        u t * w * conj x + r * (w * conj v) := by
      simp only [map_add, map_mul, conj_conj, conj_ofReal, h3]
      push_cast
      ring
    have h6 : ((1 : ℝ) * (conj (u t) * y) + r * w) * conj v =
        y * conj (u t * v) + r * (w * conj v) := by
      rw [map_mul]
      push_cast
      ring
    rw [h5, h6, add_re, add_re, h4]

omit hp in
/-- Nondegenerate loops in a turning frame. -/
theorem IsNondegeneratePotential.framedLoop (hp : Periodic u 1) (hA : IsNondegeneratePotential A)
    (θ : ℝ) : IsNondegeneratePotential (framedLoop 1 θ u A) := by
  intro ξ hξ hξp h
  have h2 (t : ℝ) : HasDerivAt (fun s => u (s - θ) * ξ (s - θ))
      (deriv u (t - θ) * ξ (t - θ) + u (t - θ) * deriv ξ (t - θ)) t :=
    ((hu.differentiable (by simp) _).hasDerivAt.comp_sub_const t θ).mul
      ((hξ _).hasDerivAt.comp_sub_const t θ)
  have h3 := hA (fun s => u (s - θ) * ξ (s - θ)) (fun t => (h2 t).differentiableAt) (fun t => ?_)
    fun t => ?_
  · funext t
    have h4 := congrFun h3 (t + θ)
    simp only [add_sub_cancel_right] at h4
    exact (mul_eq_zero.1 h4).resolve_left (norm_ne_zero_iff.1 (by simp [h1]))
  · simp only [add_sub_right_comm, hp _, hξp _]
  · have h4 := h (t - θ)
    rw [framedLoop_apply, one_mul, sub_add_cancel, ofReal_one, one_mul] at h4
    rw [(h2 t).deriv]
    linear_combination u (t - θ) * h4 - (A t (u (t - θ) * ξ (t - θ)) +
      I * deriv u (t - θ) * ξ (t - θ)) * conj_mul_self h1 (t - θ)

/-- **Canonical framings** in turning frames. -/
theorem IsCanonicalFraming.turnedBorder (h : IsCanonicalFraming A b)
    (hb : b.IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
      cylinderFields cylinderFields cylinderForms) (θ : ℝ) :
    IsCanonicalFraming (framedLoop 1 θ u A) (turnedBorder θ u b) := by
  obtain ⟨P, ⟨rfl, hP, hPr, hI⟩, c, ⟨k, l, ψ, Q, M, hc, hQ, hf⟩, ht⟩ := h
  have hF := isIdentification_turnedField hu hp h1 θ
  have hD (r : ℝ) (f : CylinderField) (hf : f ∈ cylinderSubmodule) :
      cylinderOperator (switchedPotential (framedLoop 1 θ u (P r)) fun t =>
        complexPart (framedLoop 1 θ u (P 0) t)) (turnedField θ u f) = turnedField θ u
          (cylinderOperator (switchedPotential (P r) fun t => complexPart (P 0 t)) f) ∧
        (turnedField θ u (cylinderOperator (switchedPotential (P r) fun t =>
          complexPart (P 0 t)) f) ∈ cylinderFields → cylinderOperator (switchedPotential (P r)
            fun t => complexPart (P 0 t)) f ∈ cylinderSubmodule) := by
    simp only [complexPart_framedLoop]
    rw [switchedPotential_framedLoop]
    exact ⟨cylinderOperator_turnedField hu h1 hf, (turnedField_mem_cylinderFields_iff hu hp h1).1⟩
  have h2 := isReading_turnedBorder h1 θ c
  have h3 := turnedBorder_mem_cylinderForms θ u hf.2.1
  refine ⟨fun r => framedLoop 1 θ u (P r), ⟨rfl, ?_, fun r hr => ?_, fun t v => ?_⟩, _,
    ⟨k, l, fun a => turnedField θ u (ψ a), fun f => Q fun s t => u (t - θ) * f s (t - θ), M, ?_,
      fun f hf i => ?_, h2.isFraming' hF (hD 1) h3 hf⟩, IsReading.transportSign hF (fun r _ => hD r)
        (isReading_turnedBorder h1 θ b) h2 (turnedBorder_mem_cylinderForms θ u hb.2.1) h3 hb hf ht⟩
  · have h4 : Continuous fun q : ℝ × ℝ => P q.1 (1 * q.2 + θ) :=
      hP.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const))
    have h5 : Continuous fun q : ℝ × ℝ => u q.2 := hu.continuous.comp continuous_snd
    have h6 : Continuous fun q : ℝ × ℝ => deriv u q.2 :=
      (hu.continuous_deriv (by simp)).comp continuous_snd
    unfold framedLoop
    fun_prop
  · obtain ⟨h4, h5, h6, h7⟩ := hPr r hr
    obtain ⟨h8, h9, h10⟩ := IsSymmetricLoop.framedLoop hu hp h1 ⟨h4, h5, h6⟩ θ
    exact ⟨h8, h9, h10, h7.framedLoop hu h1 hp θ⟩
  · rw [framedLoop_apply, framedLoop_apply, mul_left_comm (u t), hI]
    ring
  · rw [hc]
    refine congrArg (Sigma.mk (k * 2)) (congrArg (Sigma.mk (l * 2)) (congrArg (·, _)
      (funext fun j => ?_)))
    change turnedField θ u (if (j.modNat : ℕ) = 0 then _ else _) = _
    split
    · rfl
    · exact funext fun s => funext fun t => mul_left_comm _ _ _
  · have h4 : (fun s t => u (t - θ) * (I * f s (t - θ))) =
        fun s t => I * (u (t - θ) * f s (t - θ)) := funext fun s => funext fun t =>
      mul_left_comm _ _ _
    exact (congrArg (Q · i) h4).trans (hQ _ ((turnedField_mem_cylinderFields_iff hu hp h1).1
      (by rwa [turnedField_right_inv h1])) i)

end Frame

end FarFloer.Taubes

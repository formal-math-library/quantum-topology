/-
The framings of the ends of curves in turning frames.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.TurnedLoop
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CoverPotential
import Canon.Lemmas.FloerApplications.Taubes.Signs.Readings
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Main

/-!
# Framings in turning frames

Functions on the cylinder can be moved in the angle and read in a frame that turns.  This carries
the operators of ends to each other, together with their framings, and does not change relative
signs.  The framings that orientation data give to a cover of a closed orbit do not change when the
cover is turned over itself.

## Main definitions

* `FarFloer.Taubes.turnField k θ`: functions on the cylinder, moved and in a turning frame.
* `FarFloer.Taubes.turnBorder k θ b`: the border `b` after `turnField`.

## Main results

* `FarFloer.Taubes.isFraming_turnBorder`, `FarFloer.Taubes.relSign_turnBorder`
* `FarFloer.Taubes.OrientationData.relSign_turnBorder`: covers turned over themselves.
-/

universe u

open Complex EmbeddedContact Manifold3 Set
open SingularInstanton (Border relSign)
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- The function `f` on the cylinder moved by `θ` in the angle, in a frame that turns `k` times. -/
def turnField (k : ℤ) (θ : ℝ) : CylinderField ≃ₗ[ℝ] CylinderField where
  toFun f s t := exp (-(2 * Real.pi * k * t * I)) * f s (t + θ)
  invFun f s t := exp (2 * Real.pi * k * (t - θ) * I) * f s (t - θ)
  map_add' f g := by
    funext s t
    exact mul_add _ _ _
  map_smul' c f := by
    funext s t
    exact mul_smul_comm c _ _
  left_inv f := by
    funext s t
    simp only [sub_add_cancel]
    rw [← mul_assoc, ← exp_add]
    push_cast
    ring_nf
    simp
  right_inv f := by
    funext s t
    simp only [add_sub_cancel_right]
    rw [← mul_assoc, ← exp_add]
    push_cast
    ring_nf
    simp

/-- The border `b` on the cylinder after `turnField`. -/
def turnBorder (k : ℤ) (θ : ℝ) (b : Border CylinderField CylinderField) :
    Border CylinderField CylinderField :=
  ⟨b.m, b.n, fun j => turnField k θ (b.ψ j), fun f => b.Q ((turnField k θ).symm f), b.M⟩

variable {S S₀ : ℝ → ℂ →L[ℝ] ℂ} {b c : Border CylinderField CylinderField}

theorem complexPart_turnedLoop (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) :
    complexPart (turnedLoop k S t) = turnedLoop k (fun t => complexPart (S t)) t := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [turnedLoop_apply]
  have h1 (L : ℂ →L[ℝ] ℂ) (z : ℂ) : complexPart L z = 1 / 2 * (L z - I * L (I * z)) := by
    simp [complexPart, mulI]
  rw [h1, h1, turnedLoop_apply, turnedLoop_apply, mul_left_comm _ I z]
  linear_combination 1 / 2 * (2 * Real.pi * k : ℝ) * z * I_mul_I

/-- The admitted functions times a function of the angle with values on the circle. -/
theorem mul_comp_add_mem_cylinderFields {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g 1) (h1 : ∀ t, ‖g t‖ = 1) {f : CylinderField}
    (hf : f ∈ cylinderFields) (θ : ℝ) : (fun s t => g t * f s (t + θ)) ∈ cylinderFields := by
  obtain ⟨h2, h3, ⟨δ, hδ, C, h4⟩, h5⟩ := hf
  refine ⟨(hg.comp contDiff_snd).mul (h2.comp (contDiff_fst.prodMk
    (contDiff_snd.add contDiff_const))), fun s t => ?_, ⟨δ, hδ, C, fun s hs t => ?_⟩,
      fun η hη => ?_⟩
  · exact congrArg₂ (· * ·) (hp t) ((congrArg (f s) (add_right_comm t 1 θ)).trans (h3 s _))
  · rw [norm_mul, h1, one_mul]
    exact h4 s hs _
  · obtain ⟨C, h5⟩ := h5 η hη
    exact ⟨C, fun s hs t => by
      rw [norm_mul, h1, one_mul]
      exact h5 s hs _⟩

theorem turnField_mem_cylinderFields_iff (k : ℤ) (θ : ℝ) {f : CylinderField} :
    turnField k θ f ∈ cylinderFields ↔ f ∈ cylinderFields := by
  have key (k : ℤ) (θ θ' : ℝ) {f : CylinderField} (hf : f ∈ cylinderFields) :
      (fun s t => exp (2 * Real.pi * k * (t + θ' : ℝ) * I) * f s (t + θ)) ∈ cylinderFields := by
    refine mul_comp_add_mem_cylinderFields ?_ (fun t => ?_) (fun t => ?_) hf θ
    · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp
        (contDiff_id.add contDiff_const))).mul contDiff_const).cexp
    · rw [exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    · have h1 : 2 * Real.pi * k * (t + θ' : ℝ) * I = (2 * Real.pi * k * (t + θ') : ℝ) * I := by
        push_cast
        ring
      rw [h1, norm_exp_ofReal_mul_I]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← (turnField k θ).symm_apply_apply f]
    convert key k (-θ) (-θ) h using 3 with s t
    change exp (2 * Real.pi * k * (t - θ) * I) * turnField k θ f s (t - θ) = _
    rw [sub_eq_add_neg, ofReal_add, ofReal_neg, sub_eq_add_neg]
  · convert key (-k) θ 0 h using 3 with s t
    change exp (-(2 * Real.pi * k * t * I)) * f s (t + θ) = _
    push_cast
    ring_nf

/-- The operators correspond. -/
theorem cylinderOperator_turnField (k : ℤ) (θ : ℝ) {f : CylinderField} (hf : f ∈ cylinderFields) :
    cylinderOperator (switchedPotential (turnedLoop k fun t => S (t + θ))
      (turnedLoop k fun t => S₀ (t + θ))) (turnField k θ f) =
        turnField k θ (cylinderOperator (switchedPotential S S₀) f) := by
  funext s t
  let E (t : ℝ) : ℂ := exp (-(2 * Real.pi * k * t * I))
  have h1 : HasDerivAt E (-(2 * Real.pi * k * I) * E t) t := by
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (-(2 * Real.pi * k * I))).cexp
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => congrArg exp ?_)
    · simp only [E, id, ofReal_one, mul_one]
      ring_nf
    · simp only [id]
      ring
  have h2 := (isPeriodicField_of_mem hf).hasDerivAt_fst s (t + θ)
  have h3 := (isPeriodicField_of_mem hf).hasDerivAt_snd s (t + θ)
  have h4 : deriv (fun s' => turnField k θ f s' t) s = E t * deriv (fun s' => f s' (t + θ)) s :=
    (h2.const_mul (E t)).deriv.trans (congrArg _ h2.deriv.symm)
  have h5 : deriv (turnField k θ f s) t =
      -(2 * Real.pi * k * I) * E t * f s (t + θ) + E t * deriv (f s) (t + θ) :=
    (h1.mul (h3.comp_add_const t θ)).deriv.trans (by rw [h3.deriv])
  have h6 (S : ℝ → ℂ →L[ℝ] ℂ) (z : ℂ) : turnedLoop k (fun t => S (t + θ)) t (E t * z) =
      E t * S (t + θ) z - 2 * Real.pi * k * (E t * z) := by
    rw [turnedLoop_apply, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    push_cast
    rfl
  have h7 (S S₀ : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) (z : ℂ) : switchedPotential S S₀ s t z =
      (1 - Real.smoothTransition (-s) : ℝ) * S t z + Real.smoothTransition (-s) * S₀ t z := by
    simp [switchedPotential]
  change deriv (fun s' => turnField k θ f s' t) s + I * deriv (turnField k θ f s) t +
    switchedPotential _ _ s t (E t * f s (t + θ)) = E t * (deriv (fun s' => f s' (t + θ)) s +
      I * deriv (f s) (t + θ) + switchedPotential S S₀ s (t + θ) (f s (t + θ)))
  rw [h4, h5, h7, h7, h6, h6]
  push_cast
  linear_combination -(2 * Real.pi * k) * E t * f s (t + θ) * I_mul_I

theorem isIdentification_turnField (k : ℤ) (θ : ℝ) :
    IsIdentification (turnField k θ).toLinearMap (turnField k θ).toLinearMap cylinderSubmodule
      cylinderSubmodule cylinderForms cylinderFields cylinderFields cylinderForms := by
  have h : BijOn (turnField k θ) cylinderFields cylinderFields :=
    ⟨fun f => (turnField_mem_cylinderFields_iff k θ).2, (turnField k θ).injective.injOn,
      fun f hf => ⟨_, (turnField_mem_cylinderFields_iff k θ).1
        (by rwa [(turnField k θ).apply_symm_apply]), (turnField k θ).apply_symm_apply f⟩⟩
  refine ⟨h, h, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, t, w, rfl⟩, rfl⟩
    exact ⟨s, t + θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (exp (-(2 * Real.pi * k * t * I)))), rfl⟩
  · rintro _ ⟨s, t, w, rfl⟩
    exact ⟨_, ⟨s, t - θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (exp (2 * Real.pi * k * (t - θ) * I))),
      rfl⟩, funext fun f =>
        congrArg w (congrFun (congrFun ((turnField k θ).symm_apply_apply f) s) t)⟩

theorem isReading_turnBorder (k : ℤ) (θ : ℝ) (b : Border CylinderField CylinderField) :
    IsReading (turnField k θ).toLinearMap (turnField k θ).toLinearMap b (turnBorder k θ b) :=
  ⟨_, rfl, fun f => congrArg b.Q ((turnField k θ).symm_apply_apply f)⟩

/-- The forms of a turned border are admitted. -/
theorem turnBorder_mem_cylinderForms (k : ℤ) (θ : ℝ)
    (hb : ∀ i, (fun f => b.Q f i) ∈ cylinderForms) (i : Fin b.n) :
    (fun f => (turnBorder k θ b).Q f i) ∈ cylinderForms := by
  obtain ⟨s, t, w, h⟩ := hb i
  exact ⟨s, t - θ, w.comp (ContinuousLinearMap.mul ℝ ℂ (exp (2 * Real.pi * k * (t - θ) * I))),
    funext fun f => congrFun h ((turnField k θ).symm f)⟩

/-- **Framings in turning frames.** -/
theorem isFraming_turnBorder (k : ℤ) (θ : ℝ)
    (hb : b.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
      cylinderForms) : (turnBorder k θ b).IsFraming (cylinderOperator
        (switchedPotential (turnedLoop k fun t => S (t + θ)) (turnedLoop k fun t => S₀ (t + θ))))
      cylinderFields cylinderFields cylinderForms :=
  (isReading_turnBorder k θ b).isFraming' (isIdentification_turnField k θ) (fun _ hf =>
    ⟨cylinderOperator_turnField k θ hf, (turnField_mem_cylinderFields_iff k θ).1⟩)
      (turnBorder_mem_cylinderForms k θ hb.2.1) hb

/-- **Relative signs** do not change in turning frames. -/
theorem relSign_turnBorder (k : ℤ) (θ : ℝ)
    (hb : b.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
      cylinderForms) (hc : c.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields
        cylinderFields cylinderForms) : relSign (cylinderOperator
        (switchedPotential (turnedLoop k fun t => S (t + θ)) (turnedLoop k fun t => S₀ (t + θ))))
      cylinderFields cylinderFields cylinderForms (turnBorder k θ b) (turnBorder k θ c) =
      relSign (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
        cylinderForms b c :=
  (isReading_turnBorder k θ b).relSign_eq (isIdentification_turnField k θ) (fun _ hf =>
    ⟨cylinderOperator_turnField k θ hf, (turnField_mem_cylinderFields_iff k θ).1⟩)
      (isReading_turnBorder k θ c) hb hc (isFraming_turnBorder k θ hb) (isFraming_turnBorder k θ hc)

theorem turnField_add (k : ℤ) (θ θ' : ℝ) (f : CylinderField) :
    turnField k (θ + θ') f = turnField k θ (turnField 0 θ' f) := by
  funext s t
  change exp (-(2 * Real.pi * k * t * I)) * f s (t + (θ + θ')) = exp (-(2 * Real.pi * k * t * I)) *
    (exp (-(2 * Real.pi * (0 : ℤ) * (t + θ : ℝ) * I)) * f s (t + θ + θ'))
  simp [add_assoc]

theorem turnBorder_add (k : ℤ) (θ θ' : ℝ) (b : Border CylinderField CylinderField) :
    turnBorder k (θ + θ') b = turnBorder k θ (turnBorder 0 θ' b) := by
  have h (f : CylinderField) : (turnField k (θ + θ')).symm f =
      (turnField 0 θ').symm ((turnField k θ).symm f) := by
    rw [LinearEquiv.symm_apply_eq, turnField_add, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  exact congrArg (Sigma.mk b.m) (congrArg (Sigma.mk b.n) (congrArg₂ Prod.mk
    (funext fun j => turnField_add k θ θ' (b.ψ j)) (congrArg₂ Prod.mk
      (funext fun f => congrArg b.Q (h f)) rfl)))

/-- Borders whose equations agree on the admitted unknowns give one orientation. -/
theorem relSign_eq_one_of_eqOn {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}
    (hD : D 0 = 0) {b c : Border U T} {Q : U → Fin b.n → ℝ} (hcb : c = ⟨b.m, b.n, b.ψ, Q, b.M⟩)
    (h : EqOn Q b.Q U0) (hb : b.IsFraming D U0 T0 Q0) (hc : c.IsFraming D U0 T0 Q0) :
    relSign D U0 T0 Q0 c b = 1 := by
  let a : Border U0 T := ⟨b.m, b.n, b.ψ, fun u => b.Q u, b.M⟩
  have h1 : IsIdentification U0.subtype LinearMap.id ⊤ T0 ((fun q (u : U0) => q u) '' Q0) U0 T0
      Q0 :=
    ⟨⟨fun u _ => u.2, Subtype.val_injective.injOn, fun u hu => ⟨⟨u, hu⟩, trivial, rfl⟩⟩,
      bijOn_id _, rfl⟩
  have h2 : IsReading U0.subtype LinearMap.id a b := ⟨b.Q, rfl, fun _ => rfl⟩
  have h3 : IsReading U0.subtype LinearMap.id a c := ⟨Q, hcb, fun u => h u.2⟩
  have h4 := h2.isFraming h1 (D := fun u : U0 => D u) (fun _ _ => ⟨rfl, id⟩) hb.1 hb
  exact (h3.relSign_eq h1 (fun _ _ => ⟨rfl, id⟩) h2 h4 h4 hc hb).trans
    (SingularInstanton.relSign_self h4 trivial T0.zero_mem hD)

theorem turnedLoop_zero (S : ℝ → ℂ →L[ℝ] ℂ) : turnedLoop 0 S = S := by
  refine funext fun t => ContinuousLinearMap.ext fun z => ?_
  simp [turnedLoop_apply]

theorem cylinderOperator_turnField_zero {θ : ℝ} (hθ : Function.Periodic S₀ θ) {f : CylinderField}
    (hf : f ∈ cylinderFields) :
    cylinderOperator (switchedPotential (fun t => S (t + θ)) S₀) (turnField 0 θ f) =
      turnField 0 θ (cylinderOperator (switchedPotential S S₀) f) := by
  have h1 := cylinderOperator_turnField (S := S) (S₀ := S₀) 0 θ hf
  rwa [turnedLoop_zero, turnedLoop_zero, funext hθ] at h1

/-- A complex border is complex after it is turned. -/
theorem turnBorder_ofComplex (θ : ℝ) (k l : ℕ) (ψ : Fin k → CylinderField)
    (Q : CylinderField → Fin l → ℂ) (M : Matrix (Fin l) (Fin k) ℂ) :
    turnBorder 0 θ (.ofComplex (fun f s t => I * f s t) k l ψ Q M) =
      .ofComplex (fun f s t => I * f s t) k l (fun a => turnField 0 θ (ψ a))
        (fun f => Q ((turnField 0 θ).symm f)) M := by
  refine congrArg (Sigma.mk (k * 2)) (congrArg (Sigma.mk (l * 2)) (congrArg (·, _)
    (funext fun j => ?_)))
  change turnField 0 θ (if (j.modNat : ℕ) = 0 then _ else _) = _
  split
  · rfl
  · funext s t
    exact mul_left_comm _ _ _

/-- The canonical framing of a potential that is periodic under a turn does not change when it is
turned. -/
theorem IsCanonicalFraming.turnBorder (h : IsCanonicalFraming S b)
    (hb : b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
      cylinderFields cylinderFields cylinderForms) {θ : ℝ} (hθ : Function.Periodic S θ) :
    IsCanonicalFraming S (turnBorder 0 θ b) := by
  obtain ⟨P, ⟨rfl, hP, hPr, hI⟩, c, ⟨k, l, ψ, Q, M, hc, hQ, hf⟩, ht⟩ := h
  let D (r : ℝ) := cylinderOperator (switchedPotential (P r) fun t => complexPart (P 0 t))
  let D' (r : ℝ) := cylinderOperator
    (switchedPotential (fun t => P r (t + θ)) fun t => complexPart (P 0 t))
  have hF := isIdentification_turnField 0 θ
  have hD (r : ℝ) (f : CylinderField) (hf : f ∈ cylinderSubmodule) :
      D' r (turnField 0 θ f) = turnField 0 θ (D r f) ∧
        (turnField 0 θ (D r f) ∈ cylinderFields → D r f ∈ cylinderSubmodule) :=
    ⟨cylinderOperator_turnField_zero (S := P r) (hθ.comp complexPart) hf,
      (turnField_mem_cylinderFields_iff 0 θ).1⟩
  have h1 := isReading_turnBorder 0 θ c
  have h2 := turnBorder_mem_cylinderForms 0 θ hf.2.1
  have h3 := h1.isFraming' hF (hD 1) h2 hf
  have h4 := IsReading.transportSign (D' := D') hF (fun r _ => hD r) (isReading_turnBorder 0 θ b) h1
    (turnBorder_mem_cylinderForms 0 θ hb.2.1) h2 hb hf ht
  refine ⟨fun r t => P r (t + θ), ⟨funext hθ,
    hP.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)), fun r hr => ?_,
      fun t => hI (t + θ)⟩, _, ⟨k, l, fun a => turnField 0 θ (ψ a),
        fun f => Q ((turnField 0 θ).symm f), M, ?_, fun f hf i => ?_, h3⟩, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hPr r hr
    exact ⟨h1.comp (contDiff_id.add contDiff_const), fun t =>
      (congrArg (P r) (add_right_comm t 1 θ)).trans (h2 _), fun t => h3 _, h4.comp_add θ⟩
  · rw [hc, turnBorder_ofComplex]
  · have h5 : (turnField 0 θ).symm (fun s t => I * f s t) =
        fun s t => I * (turnField 0 θ).symm f s t := funext fun s => funext fun t =>
      mul_left_comm _ _ _
    exact (congrArg (Q · i) h5).trans (hQ _ ((turnField_mem_cylinderFields_iff 0 θ).1
      (by rwa [(turnField 0 θ).apply_symm_apply])) i)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The framings of orientation data** do not change when a cover is turned over itself. -/
theorem OrientationData.relSign_turnBorder [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (d : OrientationData α J)
    {C : Set M} (hC : C ∈ reebOrbits α) {m : ℕ} (hm : IsEndCover α C m) {φ : ℝ → M → M}
    (hφ : IsReebFlow α φ) {x : M} (hx : x ∈ d.start C) (k j : ℤ) (θ : ℝ) :
    relSign (cylinderOperator (switchedPotential
        (turnedLoop k fun t => asymptoticPotential α J (d.frame C) φ x (m * d.period C) (t + θ))
        fun t => complexPart (turnedLoop k (fun t =>
          asymptoticPotential α J (d.frame C) φ x (m * d.period C) (t + θ)) t)))
      cylinderFields cylinderFields cylinderForms (turnBorder k (θ + j / m) (d.framing C m))
      (turnBorder k θ (d.framing C m)) = 1 := by
  obtain ⟨γ, hγ, hγC, hγx⟩ := d.isReebOrbit C hC
  obtain rfl : γ 0 = x := Option.some_injective _ (hγx.symm.trans hx)
  obtain ⟨hψ, hψα, hψ1⟩ := d.isFrame C hC
  have h1 (t : ℝ) : φ t (γ 0) = γ t :=
    (flow_trajectory hα hφ hγ.2.1 t 0).trans (by rw [add_zero])
  obtain ⟨hS, hp, -⟩ := asymptoticPotential_spec hα hn hJ hφ hψ hψα
    (fun t => hψ1 _ (hγC ▸ ⟨t, (h1 t).symm⟩)) hγ.1 ((h1 _).trans hγ.2.2.1.eq) hm.1
  obtain ⟨hb, -⟩ := d.isFraming C hC m hm φ hφ _ hx
  have hp' := hp.int_mul j
  rw [mul_one_div] at hp'
  have h2 := isFraming_turnBorder 0 (j / m) hb
  simp only [turnedLoop_zero, hp' _] at h2
  simp only [turnBorder_add, complexPart_turnedLoop]
  refine (FarFloer.Taubes.relSign_turnBorder k θ h2 hb).trans ?_
  by_cases hh : IsHyperbolicOrbit α C
  · obtain rfl := hm.2 hh
    have h3 (f : CylinderField) (hf : f ∈ cylinderFields) : turnField 0 (j / (1 : ℕ)) f = f := by
      funext s t
      change exp (-(2 * Real.pi * (0 : ℤ) * t * I)) * f s (t + j / (1 : ℕ)) = f s t
      have h4 := (hf.2.1 s).int_mul j t
      simpa using h4
    refine relSign_eq_one_of_eqOn (U0 := cylinderSubmodule) (T0 := cylinderSubmodule) ?_
      (congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (congrArg (·, _)
        (funext fun i => h3 _ (hb.1 i))))) (fun f hf => congrArg (d.framing C 1).Q ?_) hb h2
    · funext s t
      simp [cylinderOperator]
    · rw [LinearEquiv.symm_apply_eq, h3 f hf]
  · have h3 := d.isCanonical C hC hh m hm.1 φ hφ _ hx
    exact GaugeAnalysis.relSign_eq_one_of_isCanonicalFraming (h3.turnBorder hb hp') h3

end FarFloer.Taubes

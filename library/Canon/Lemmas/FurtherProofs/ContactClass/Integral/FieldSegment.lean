/-
Lemmas only: the sign of a framing in two gauges joined by a segment.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation

/-!
# The sign in two gauges joined by a segment

Two invertible fields that carry `i` to the structure of one operator bring it to the normal form.
If the segment between them consists of invertible fields, up to the ends of the strip, it is a path
of normal forms, and a framing of the operator has the same sign in both.

## Main results

* `FurtherProofs.ContactClass.sgn_eq_of_segment`: the signs agree.
-/

open scoped ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {a b : Fin d → ℝ}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {A B Q Q' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field that carries `i` to `A`, read as a structure. -/
theorem gaugedLead_eq_of_intertwines {p : ℝ × ℝ} (hu : IsUnit (Q p))
    (h : A p * Q p = Q p * Gauge.mulI d) : gaugedLead Q p = A p := by
  rw [gaugedLead, ← h, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- Two fields that carry `i` to one structure and are joined by a segment of invertible fields
give a framing the same sign. -/
theorem sgn_eq_of_segment (ha : IsGeneric a) (hb : IsGeneric b) (hs : IsModelSign a b sgn)
    (hB : HasBoundedDeriv B strip) (hQ : ContDiffOn ℝ ∞ Q strip) (hQ' : ContDiffOn ℝ ∞ Q' strip)
    {m m' : ℤˣ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hm : ∀ ε, EndLimit Q (m ε) ε)
    (hm' : ∀ ε, EndLimit Q' (m' ε) ε) (hA : ∀ p ∈ strip, A p * Q p = Q p * Gauge.mulI d)
    (hA' : ∀ p ∈ strip, A p * Q' p = Q' p * Gauge.mulI d)
    (hu : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit ((1 - τ) • Q p + τ • Q' p))
    (hmu : ∀ ε, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - τ) • m ε s + τ • m' ε s))
    (hreal : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d,
      Q p v ∈ realVectors d ∧ Q' p v ∈ realVectors d)
    (hS : IsPotential a b (gaugedPotential Q B)) (hS' : IsPotential a b (gaugedPotential Q' B))
    {f : StripBorder d}
    (hf : f.IsFraming (fieldOperator A B) (stripSections d) (stripTargets d) (stripForms d)) :
    sgn (gaugedPotential Q' B) (changeBorder Q' (fun p => Ring.inverse (Q' p)) f) =
      sgn (gaugedPotential Q B) (changeBorder Q (fun p => Ring.inverse (Q p)) f) := by
  set P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • Q p + τ • Q' p with hP
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hP0 : P 0 = Q := funext fun p => show (1 - (0 : ℝ)) • Q p + (0 : ℝ) • Q' p = Q p by module
  have hP1 : P 1 = Q' := funext fun p => show (1 - (1 : ℝ)) • Q p + (1 : ℝ) • Q' p = Q' p by module
  have hPs : ∀ τ, ContDiffOn ℝ ∞ (P τ) strip := fun τ => (hQ.const_smul _).add (hQ'.const_smul _)
  have hPl : ∀ τ ε, EndLimit (P τ) (fun s => (1 - τ) • m ε s + τ • m' ε s) ε := fun τ ε =>
    (hm ε).combination (hm' ε) _ _
  have hmul : ∀ (c : ℝ) (R S : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), R * (c • S) = c • (R * S) :=
    fun c R S => ContinuousLinearMap.ext fun v => map_smul R c (S v)
  have hPA : ∀ τ, ∀ p ∈ strip, A p * P τ p = P τ p * Gauge.mulI d := fun τ p hp => by
    show A p * ((1 - τ) • Q p + τ • Q' p) = _
    rw [mul_add, hmul, hmul, hA p hp, hA' p hp]
    rfl
  have hlead : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, gaugedLead (P τ) p = A p := fun τ hτ p hp =>
    gaugedLead_eq_of_intertwines (hu τ hτ p hp) (hPA τ p hp)
  -- the potential of the segment
  have hpot : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, gaugedPotential (P τ) B p =
      Ring.inverse (P τ p) * ((1 - τ) • (Q p * gaugedPotential Q B p) +
        τ • (Q' p * gaugedPotential Q' B p)) := fun τ hτ p hp => by
    have e : ∀ {R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit (R p) →
        A p * R p = R p * Gauge.mulI d → R p * gaugedPotential R B p =
          fderivWithin ℝ R strip p (1, 0) + A p * fderivWithin ℝ R strip p (0, 1) + B p * R p :=
      fun hR hR' => by
        rw [gaugedPotential, Ring.mul_inverse_cancel_left _ _ hR,
          gaugedLead_eq_of_intertwines hR hR']
    have h0 := hu 0 h01 p hp
    have h1 := hu 1 h11 p hp
    rw [show (1 - (0 : ℝ)) • Q p + (0 : ℝ) • Q' p = Q p by module] at h0
    rw [show (1 - (1 : ℝ)) • Q p + (1 : ℝ) • Q' p = Q' p by module] at h1
    have hd : fderivWithin ℝ (P τ) strip p =
        (1 - τ) • fderivWithin ℝ Q strip p + τ • fderivWithin ℝ Q' strip p :=
      ((((hQ p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.const_smul (1 - τ)).add
        (((hQ' p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.const_smul τ)).fderivWithin
          (uniqueDiffOn_strip p hp)
    rw [gaugedPotential, hlead τ hτ p hp, e h0 (hA p hp), e h1 (hA' p hp), hd]
    congr 1
    show ((1 - τ) • fderivWithin ℝ Q strip p (1, 0) + τ • fderivWithin ℝ Q' strip p (1, 0)) +
      A p * ((1 - τ) • fderivWithin ℝ Q strip p (0, 1) + τ • fderivWithin ℝ Q' strip p (0, 1)) +
      B p * ((1 - τ) • Q p + τ • Q' p) = _
    rw [mul_add, mul_add, hmul, hmul, hmul, hmul]
    module
  have hbd : ∀ τ ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (P τ) strip ∧
      HasBoundedDeriv (fun p => Ring.inverse (P τ p)) strip := fun τ hτ =>
    ⟨hasBoundedDeriv_of_endLimits (hPs τ) (hPl τ 1) (hPl τ (-1)),
      hasBoundedDeriv_of_endLimits (contDiffOn_inverse (hPs τ) (hu τ hτ))
        ((hPl τ 1).inverse (hmu 1 τ hτ)) ((hPl τ (-1)).inverse (hmu (-1) τ hτ))⟩
  have hbound : ∀ {R : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, HasBoundedDeriv R strip →
      ∃ C, ∀ p ∈ strip, ‖R p‖ ≤ C := fun h => by
    obtain ⟨C, hC⟩ := h.2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  have hsub : ∀ {R R' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, HasBoundedDeriv R strip →
      HasBoundedDeriv R' strip → ∃ C, ∀ p ∈ strip, ‖R' p - R p‖ ≤ C := fun h h' => by
    obtain ⟨C, hC⟩ := hbound h
    obtain ⟨C', hC'⟩ := hbound h'
    exact ⟨C' + C, fun p hp => (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))⟩
  have hQb : HasBoundedDeriv Q strip := hP0 ▸ (hbd 0 h01).1
  have hQb' : HasBoundedDeriv Q' strip := hP1 ▸ (hbd 1 h11).1
  have hQS : HasBoundedDeriv (fun p => Q p * gaugedPotential Q B p) strip :=
    hasBoundedDeriv_of_endLimits (hQ.mul hS.contDiffOn) ((hm 1).mul hS.endLimit_right)
      ((hm (-1)).mul hS.endLimit_left)
  have hQS' : HasBoundedDeriv (fun p => Q' p * gaugedPotential Q' B p) strip :=
    hasBoundedDeriv_of_endLimits (hQ'.mul hS'.contDiffOn) ((hm' 1).mul hS'.endLimit_right)
      ((hm' (-1)).mul hS'.endLimit_left)
  obtain ⟨C, hC⟩ := hsub hQb hQb'
  obtain ⟨C', hC'⟩ := hsub hQS hQS'
  have hcont : IsSupContinuous P (Icc 0 1) := isSupContinuous_segment continuousOn_id hC
  have hlim : ∀ (ε : ℤˣ) (θ : Fin d → ℝ), EndLimit (gaugedPotential Q B) (fun _ => diagI θ) ε →
      EndLimit (gaugedPotential Q' B) (fun _ => diagI θ) ε → ∀ τ ∈ Icc (0 : ℝ) 1,
      EndLimit (gaugedPotential (P τ) B) (fun _ => diagI θ) ε := fun ε θ h h' τ hτ => by
    refine ((((hPl τ ε).inverse (hmu ε τ hτ)).mul
      (((hm ε).mul h).combination ((hm' ε).mul h') (1 - τ) τ)).congr (T₀ := 0)
        fun p hp _ => hpot τ hτ p hp).congr_limit fun s hs => ?_
    show diagI θ = Ring.inverse _ * ((1 - τ) • (m ε s * diagI θ) + τ • (m' ε s * diagI θ))
    rw [show (1 - τ) • (m ε s * diagI θ) + τ • (m' ε s * diagI θ) =
      ((1 - τ) • m ε s + τ • m' ε s) * diagI θ from rfl,
      Ring.inverse_mul_cancel_left _ _ (hmu ε τ hτ s hs)]
  have hpath : IsGaugedPath a b P fun _ => B :=
    { isUnit := hu
      hasBoundedDeriv := fun τ hτ => ⟨(hbd τ hτ).1, (hbd τ hτ).2, hB⟩
      mem_realVectors := fun τ hτ p hp he v hv => by
        have h : ∀ w ∈ realVectors d, P τ p w ∈ realVectors d := fun w hw k => by
          obtain ⟨h0, h1⟩ := hreal p hp he w hw
          show ((1 - τ) • Q p w k + τ • Q' p w k).im = 0
          simp [h0 k, h1 k]
        exact ⟨h v hv, inverse_mem_realVectors (hu τ hτ p hp) h hv⟩
      isPotential := fun τ hτ => isPotential_of_endLimits
        (contDiffOn_gaugedPotential (hPs τ) (hu τ hτ) hB.1)
        (hlim (-1) a hS.endLimit_left hS'.endLimit_left τ hτ)
        (hlim 1 b hS.endLimit_right hS'.endLimit_right τ hτ)
      continuous_field := hcont
      continuous_lead := (isSupContinuous_const A).congr fun τ hτ p hp => hlead τ hτ p hp
      continuous_term := isSupContinuous_const B
      continuous_potential := ((hcont.inverse hu fun τ hτ => hbound (hbd τ hτ).2).mul
        (isSupContinuous_segment continuousOn_id hC') (fun τ hτ => hbound (hbd τ hτ).2)
          fun τ hτ => hbound (hasBoundedDeriv_of_endLimits
            (((hQ.mul hS.contDiffOn).const_smul (1 - τ)).add
              ((hQ'.mul hS'.contDiffOn).const_smul τ))
            (((hm 1).mul hS.endLimit_right).combination ((hm' 1).mul hS'.endLimit_right) _ _)
            (((hm (-1)).mul hS.endLimit_left).combination ((hm' (-1)).mul hS'.endLimit_left)
              _ _))).congr fun τ hτ p hp => hpot τ hτ p hp }
  have hop : ∀ τ ∈ Icc (0 : ℝ) 1, f.IsFraming (gaugedOperator P (fun _ => B) τ) (stripSections d)
      (stripTargets d) (stripForms d) := fun τ hτ => by
    rwa [show gaugedOperator P (fun _ => B) τ = fieldOperator A B from funext fun ξ =>
      funext fun p => by
        by_cases hp : p ∈ strip
        · rw [gaugedOperator, fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp,
            hlead τ hτ p hp]
        · rw [gaugedOperator, fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp]]
  have key := sign_memberBorder_eq ha hb hs hpath h01 h11 zero_le_one hop
  simpa only [memberBorder, hP0, hP1] using key

end FurtherProofs.ContactClass
end

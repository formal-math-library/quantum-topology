/-
Canonical framings of the operators of elliptic ends exist.
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.SwitchedOperators
import Canon.Lemmas.GaugeAnalysis.CanonicalFraming.Main
import Canon.Lemmas.InstantonFloer.SobolevSections.Stabilise

/-!
# Canonical framings exist

If a loop of symmetric maps deforms through nondegenerate ones to a complex linear one, then the
operator at the end of the deformation has a complex framing, and it is carried back to a framing by
functions of compact support.

## Main results

* `FarFloer.Taubes.exists_isComplexFraming_switched`: complex framings.
* `FarFloer.Taubes.exists_even_isFraming_switched`: framings with evenly many unknowns.
* `FarFloer.Taubes.IsEllipticDeformation.exists_isCanonicalFraming`: canonical framings.
-/

open EmbeddedContact.Ends (IsSymmetricLoop)
open GaugeAnalysis
open Set SingularInstanton
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {S S₀ : ℝ → ℂ →L[ℝ] ℂ}

/-- A loop of symmetric complex linear maps is a loop of real numbers. -/
private theorem exists_eq_smul (hS : IsSymmetricLoop S)
    (hc : ∀ t v, S t (Complex.I * v) = Complex.I * S t v) : ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧
      Function.Periodic q 1 ∧ S = fun t => (q t : ℂ) • .id ℝ ℂ :=
  ⟨fun t => (S t 1).re, Complex.reCLM.contDiff.comp (hS.contDiff.clm_apply contDiff_const),
    fun t => congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1).re) (hS.periodic t), funext fun t =>
      eq_scalar_of_commutes (hc t) (im_apply_one_of_commutes (hS.inner_apply t) (hc t))⟩

/-- **Complex framings** of complex linear operators, with vectors of compact support. -/
theorem exists_isComplexFraming_switched (hS : IsSymmetricLoop S) (hn : IsNondegeneratePotential S)
    (hS₀ : IsSymmetricLoop S₀) (hc : ∀ t v, S t (Complex.I * v) = Complex.I * S t v)
    (hc₀ : ∀ t v, S₀ t (Complex.I * v) = Complex.I * S₀ t v) :
    ∃ b : Border CylinderField CylinderField,
      b.IsComplexFraming (cylinderOperator (switchedPotential S S₀))
        (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
          cylinderFields cylinderForms ∧ ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0 := by
  have h : IsEllipticDeformation (fun _ => S) S := ⟨rfl, hS.contDiff.continuous.comp continuous_snd,
    fun _ _ => ⟨hS.contDiff, hS.periodic, hS.inner_apply, hn⟩, hc⟩
  obtain ⟨q, hq, hqp, rfl⟩ := exists_eq_smul hS hc
  obtain ⟨q₀, hq₀, hqp₀, rfl⟩ := exists_eq_smul hS₀ hc₀
  obtain ⟨h1, h2⟩ := rotatesBelow_of_isEllipticDeformation h fun _ => rfl
  refine ⟨_, ⟨_, _, _, _, _, rfl, fun u _ i => rfl,
    isFraming_endBorder_scalar hq hqp hq₀ hqp₀ h1 (h2 0 ⟨le_rfl, zero_le_one⟩)⟩,
      fun j => ⟨3, fun s t hs => ?_⟩⟩
  have h3 : deriv (fun s' : ℝ => (Real.smoothTransition (s' + 3) : ℂ)) s = 0 := by
    rcases lt_abs.1 hs with h | h
    · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const _ _)
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hr]), Complex.ofReal_one]
    · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const _ _)
      filter_upwards [Iio_mem_nhds (lt_neg.1 h)] with r hr
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hr]), Complex.ofReal_zero]
  change (if (j.modNat : ℕ) = 0 then _ else _ : CylinderField) s t = 0
  split_ifs <;> simp [h3]

theorem isSymmetricLoop_complexPart (hS : IsSymmetricLoop S) :
    IsSymmetricLoop fun t => complexPart (S t) := by
  refine ⟨(hS.contDiff.sub (contDiff_const.clm_comp
    (hS.contDiff.clm_comp contDiff_const))).const_smul _, fun t => congrArg complexPart
      (hS.periodic t), fun t v w => ?_⟩
  have h1 (v w : ℂ) : ⟪Complex.I * v, w⟫ = -⟪v, Complex.I * w⟫ := by
    simp [Complex.inner]
    ring
  have h2 (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
      complexPart L v = (1 / 2 : ℝ) • (L v - Complex.I * L (Complex.I * v)) := rfl
  rw [h2, h2, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, h1,
    hS.inner_apply, hS.inner_apply, h1, neg_neg]

/-- **Framings with evenly many unknowns exist**, with vectors of compact support. -/
theorem exists_even_isFraming_switched (hS : IsSymmetricLoop S) (hn : IsNondegeneratePotential S)
    (hS₀ : IsSymmetricLoop S₀) : ∃ b : Border CylinderField CylinderField, Even b.m ∧ 0 < b.n ∧
      b.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
        cylinderForms ∧ ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0 := by
  let K (b : Border CylinderField CylinderField) : Prop :=
    b.IsFraming (cylinderOperator (switchedPotential S S₀)) cylinderFields cylinderFields
      cylinderForms ∧ ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0
  have hK {b : Border CylinderField CylinderField} (hb : K b) : K b.stabilise := by
    refine ⟨Border.IsFraming.stabilise (U0 := cylinderSubmodule) (T0 := cylinderSubmodule)
      ⟨0, 0, 0, rfl⟩ hb.1, fun j => ?_⟩
    by_cases h : (j : ℕ) < b.m
    · have h2 : b.stabilise.ψ j = b.ψ ⟨j, h⟩ := dif_pos h
      exact h2 ▸ hb.2 ⟨j, h⟩
    · have h2 : b.stabilise.ψ j = 0 := dif_neg h
      exact ⟨0, fun s t _ => congrFun₂ h2 s t⟩
  obtain ⟨b, hb⟩ := exists_isFraming_switched hS hn hS₀
  rcases Nat.even_or_odd b.m with h | h
  · exact ⟨_, h.add_one.add_one, Nat.succ_pos _, hK (hK hb)⟩
  · exact ⟨_, h.add_one, Nat.succ_pos _, hK hb⟩

/-- **Canonical framings exist**, with vectors of compact support. -/
theorem IsEllipticDeformation.exists_isCanonicalFraming {P : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hP : IsEllipticDeformation P S) :
    ∃ b : Border CylinderField CylinderField, IsCanonicalFraming S b ∧ Even b.m ∧
      b.IsFraming (cylinderOperator (switchedPotential S fun t => complexPart (S t)))
        cylinderFields cylinderFields cylinderForms ∧
      ∀ j, ∃ R : ℝ, ∀ s t : ℝ, R < |s| → b.ψ j s t = 0 := by
  obtain ⟨rfl, hc, hr, hI⟩ := id hP
  have hr' (r : ℝ) (h : r ∈ Icc (0 : ℝ) 1) :
      IsSymmetricLoop (P r) ∧ IsNondegeneratePotential (P r) := by
    obtain ⟨h1, h2, h3, h4⟩ := hr r h
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  have hS := hr' 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hr' 1 ⟨zero_le_one, le_rfl⟩
  have hS₀ := isSymmetricLoop_complexPart hS.1
  obtain ⟨b, hbm, hbn, hb, hb'⟩ := exists_even_isFraming_switched hS.1 hS.2 hS₀
  obtain ⟨c, hcf, -⟩ := exists_isComplexFraming_switched h1.1 h1.2 hS₀ hI fun t =>
    complexPart_commutes (P 0 t)
  obtain ⟨-, -, -, -, -, -, -, h2⟩ := id hcf
  obtain ⟨s, hs, ht⟩ := exists_transportSign_switched hc.continuousOn hr' hS₀ hb h2
  rcases hs with rfl | rfl
  · exact ⟨b, ⟨P, hP, c, hcf, ht⟩, hbm, hb, hb'⟩
  have hQ : ∀ q ∈ cylinderForms, (fun u => -q u) ∈ cylinderForms := by
    rintro _ ⟨s, t, w, rfl⟩
    exact ⟨s, t, -w, rfl⟩
  exact ⟨b.negRow ⟨0, hbn⟩, ⟨P, hP, c, hcf, ht.negRow_left hQ cylinderSubmodule.zero_mem
    (fun f hf g hg => cylinderSubmodule.sub_mem hf hg) _⟩, hbm,
      (Border.isFraming_negRow_iff hQ b _).2 hb, hb'⟩

end FarFloer.Taubes

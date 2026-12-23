/-
Linear maps of the values that intertwine two equations of the punctured strip.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.SectionMap
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation

/-!
# Intertwined equations

When a real linear map of the values carries the coefficients of one equation of the punctured
strip to those of another, its action on sections and on `L^p` intertwines the two equations, and
so their linearisations.

## Main results

* `FloerTheory.BorderedUniqueness.compLp_puncturedMap`: the equations.
* `FloerTheory.BorderedUniqueness.compLp_fderiv_puncturedMap`: the linearisations.
-/

open MeasureTheory Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal Topology ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m n : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (EuclideanSpace ℝ (Fin 0))} {ρ ρ' R R' : ℝ}
  {a : TR.LeadCoeff m (EuclideanSpace ℝ (Fin 0))} {b : TR.ZeroCoeff m (EuclideanSpace ℝ (Fin 0))}
  {a' : TR.LeadCoeff n (EuclideanSpace ℝ (Fin 0))} {b' : TR.ZeroCoeff n (EuclideanSpace ℝ (Fin 0))}
  {L : (Fin m → ℂ) →L[ℝ] (Fin n → ℂ)} {T : PuncturedSections m hC p →L[ℝ] PuncturedSections n hC p}
  {c : EuclideanSpace ℝ (Fin 0)} {ξ : PuncturedSections m hC p}

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
  (hab' : IsPuncturedCoeff C U ρ' R' a' b')
  (hT : ∀ η : PuncturedSections m hC p,
    (⇑(T η : Lp (TR.Jet n) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
      fun x => Stab.jetLift L ((η : Lp (TR.Jet m) p (puncturedMeasure C)) x)) ∧
    ∀ x, rep (T η) x = L (rep η x))
  (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (hρ : ρ ≤ ρ')
  (hform : ∀ x ∈ puncturedStrip C, ∀ v ∈ ball (0 : Fin m → ℂ) ρ, ∀ c ∈ U,
    (∀ w, a' x (c, L v) (L w) = L (a x (c, v) w)) ∧ b' x (c, L v) = L (b x (c, v)))

include hp hp' hab hab' hT hL hρ hform in
/-- The linear map carries one equation to the other. -/
theorem compLp_puncturedMap (hz : (c, ξ) ∈ puncturedDomain U ρ) :
    (c, T ξ) ∈ puncturedDomain U ρ' ∧
      L.compLpL p (puncturedMeasure C) (puncturedMap a b (c, ξ)) =
        puncturedMap a' b' (c, T ξ) := by
  obtain ⟨hc, r, hr, hle⟩ := id hz
  have hT' : (c, T ξ) ∈ puncturedDomain U ρ' :=
    ⟨hc, r, hr.trans_le hρ, fun x => by rw [(hT ξ).2]; exact (hL _).trans (hle x)⟩
  refine ⟨hT', Lp.ext ?_⟩
  filter_upwards [L.coeFn_compLpL (puncturedMap a b (c, ξ)), puncturedMap_ae hp hp' hab hz,
    puncturedMap_ae hp hp' hab' hT', (hT ξ).1, rep_ae_eq ξ, ae_mem_puncturedStrip C]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨ha, hb⟩ := hform x h₆ (rep ξ x) (mem_ball_zero_iff.2 ((hle x).trans_lt hr)) c hc
  rw [h₁, h₂, h₃, h₄]
  simp only [TR.jetExpr, scaledZero, map_add, map_smul]
  set j := (ξ : Lp (TR.Jet m) p (puncturedMeasure C)) x
  show L j.2.1 + L (a x (c, j.1) j.2.2) + scale C x • L (b x (c, j.1)) =
    L j.2.1 + a' x (c, L j.1) (L j.2.2) + scale C x • b' x (c, L j.1)
  rw [h₅, ha, hb]

include hp hp' hab hab' hT hL hρ hform in
/-- The linear map carries one linearisation to the other. -/
theorem compLp_fderiv_puncturedMap (hz : (c, ξ) ∈ puncturedDomain U ρ)
    (h : PuncturedSections m hC p) :
    L.compLpL p (puncturedMeasure C)
        (((fderiv ℝ (puncturedMap a b) (c, ξ)).comp (ContinuousLinearMap.inr ℝ _ _)) h) =
      ((fderiv ℝ (puncturedMap a' b') (c, T ξ)).comp (ContinuousLinearMap.inr ℝ _ _)) (T h) := by
  obtain ⟨hT', -⟩ := compLp_puncturedMap hp hp' hab hab' hT hL hρ hform hz
  have hopen := isOpen_puncturedDomain (d := m) (hC := hC) hp hp' hab.isOpen ρ
  have hopen' := isOpen_puncturedDomain (d := n) (hC := hC) hp hp' hab'.isOpen ρ'
  have hd := ((contDiffOn_puncturedMap hp hp' hab).contDiffAt (hopen.mem_nhds hz)).differentiableAt
    (by simp)
  have hd' := ((contDiffOn_puncturedMap hp hp' hab').contDiffAt
    (hopen'.mem_nhds hT')).differentiableAt (by simp)
  set Λ := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 0))).prodMap T
  have h1 := (L.compLpL p (puncturedMeasure C)).hasFDerivAt.comp (c, ξ) hd.hasFDerivAt
  have h2 := hd'.hasFDerivAt.comp (c, ξ) Λ.hasFDerivAt
  have he := h1.unique (h2.congr_of_eventuallyEq (eventually_of_mem (hopen.mem_nhds hz)
    fun z hz' => (compLp_puncturedMap hp hp' hab hab' hT hL hρ hform hz').2))
  have := congrArg (fun A : _ →L[ℝ] _ => A (0, h)) he
  simpa [Λ] using this

end FloerTheory.BorderedUniqueness

end

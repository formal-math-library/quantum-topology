/-
When do identifications carry Hitchin's connection to the connection of Tsuchiya, Ueno and Yamada?
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.Scalings
import Canon.QuantumRep.SUn.Laszlo

/-!
# Horizontal lines of vacua and covariantly constant sections

Fibrewise identifications carry Hitchin's connection to the connection of the vacua as soon as the
images of covariantly constant sections are horizontal near each time after scaling, there are
enough such sections, and the vacua have local frames that their connection moves by one number.

## Main results

* `LaszloRoute.carriesHitchinToWZW_of`: the criterion.
-/

noncomputable section

open scoped MatrixGroups Topology
open FlatConnection QuantumRep.SUn QuantisationTheory Filter

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ) →ₗ[ℂ]
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g N 0} → ℂ)}
  {hu : Q.IsProjectiveHitchinConnection k u}
  {e : ∀ h hh, Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h)}

/-- **A criterion for identifications to carry Hitchin's connection to that of the vacua**: the
images of covariantly constant sections are horizontal near each time after scaling, each vector
of a fibre is a value of such a section, and near each time the vacua have a frame that their
connection moves by one number. -/
theorem carriesHitchinToWZW_of
    (hF : ∀ c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ), IsSmoothMarkingCurve c → ∀ t₀,
      ∃ (d : ℕ) (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN k)),
        ∀ᶠ t in 𝓝 t₀, IsFrameAt hN k (fun t => mirrorMarking (c t)) F t)
    (hS : ∀ (S : _) (s : ∀ h hh, Q.verlindeFibre k h hh), (∀ h hh, (s h hh).1 = S h) →
      Q.IsCovariantConstant k u hu.toIsHitchinOperator S → ∀ c, ∀ hc : IsSmoothMarkingCurve c,
        ∀ t₀, ∃ a : ℝ → ℂ, ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN k (fun t => mirrorMarking (c t))
          (fun τ => a τ • vacuaForm hN k (mirrorMarking (c τ))
            (e (c τ) (hc.1 τ) (s (c τ) (hc.1 τ)))) t)
    (hex : ∀ h hh, ∀ x : Q.verlindeFibre k h hh, x ≠ 0 →
      ∃ (S : _) (s : ∀ h hh, Q.verlindeFibre k h hh), (∀ h hh, (s h hh).1 = S h) ∧
        Q.IsCovariantConstant k u hu.toIsHitchinOperator S ∧ s h hh = x) :
    CarriesHitchinToWZW Q hN k u hu e := by
  intro c hc Φ
  constructor
  · rintro ⟨a, ha, h⟩
    let x : vacua hN k (mirrorMarking (c 0)) := ⟨_, (h.1 0).1⟩
    have hx : x ≠ 0 := fun h₀ => (h.1 0).2 (congrArg Subtype.val h₀)
    obtain ⟨S, s, hs, hS', hs₀⟩ := hex (c 0) (hc.1 0) ((e (c 0) (hc.1 0)).symm x)
      fun h₀ => hx ((e (c 0) (hc.1 0)).symm.map_eq_zero_iff.1 h₀)
    obtain ⟨b, hb, h'⟩ := exists_scaling (hS S s hs hS' c hc)
    refine ⟨_, ⟨S, s, hs, hS', rfl⟩, fun t => ?_⟩
    obtain ⟨r, hr, ht⟩ := exists_eq_smul (hF c hc) h h' (t₀ := 0) ⟨(b 0)⁻¹, by
      rw [inv_smul_smul₀ (hb 0), hs₀]
      exact congrArg (vacuaForm hN k (mirrorMarking (c 0)))
        ((e (c 0) (hc.1 0)).apply_symm_apply x).symm⟩ t
    refine ⟨(a t)⁻¹ * (r * b t), mul_ne_zero (inv_ne_zero (ha t)) (mul_ne_zero hr (hb t)), ?_⟩
    rw [mul_smul, mul_smul, ← ht, inv_smul_smul₀ (ha t)]
  · rintro ⟨Ψ, ⟨S, s, hs, hS', rfl⟩, h⟩
    obtain ⟨a, ha, h'⟩ := exists_scaling (hS S s hs hS' c hc)
    choose b hb hΦ using h
    refine ⟨fun t => a t / b t, fun t => div_ne_zero (ha t) (hb t), ?_⟩
    convert h' using 2 with t
    rw [hΦ, smul_smul, div_mul_cancel₀ _ (hb t)]

end LaszloRoute

end

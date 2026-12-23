/-
Coherent lifts with normalised coefficients.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Twist

/-!
# Normalised coherent lifts

A suitable twist makes all coefficients of the 2-unitors trivial. The function of four degrees
of the pentagonator is then a normalised cocycle.

## Main results

* `HigherFusion.IsSimpleGroup.CoherentLifts.exists_unitNormalised`: the twist.
* `HigherFusion.IsSimpleGroup.CoherentLifts.isNormalizedCocycle_chartOmega`: the cocycle.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] {X : G → D}

/-- A function of five arguments satisfying the 4-cocycle equation is a cocycle. -/
theorem isMulCocycleOf_of_eq {M : Type*} [CommGroup M] (ω : (Fin 4 → G) → M)
    (H : ∀ a b c d e : G, ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
      ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e]) :
    groupCohomology.IsMulCocycleOf (1 : G →* MulAut M) ω := by
  intro g
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, g = ![a, b, c, d, e] :=
    ⟨g 0, g 1, g 2, g 3, g 4, by funext i; fin_cases i <;> rfl⟩
  have h₀ : (fun i : Fin 4 => (![a, b, c, d, e] : Fin 5 → G) i.succ) = ![b, c, d, e] := by
    funext i; fin_cases i <;> rfl
  have c₀ : Fin.contractNth (0 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a * b, c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₁ : Fin.contractNth (1 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b * c, d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₂ : Fin.contractNth (2 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c * d, e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₃ : Fin.contractNth (3 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c, d * e] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have c₄ : Fin.contractNth (4 : Fin 5) (· * ·) ![a, b, c, d, e] = ![a, b, c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  change ω (fun i : Fin 4 => (![a, b, c, d, e] : Fin 5 → G) i.succ) *
    ∏ j : Fin 5, ω (Fin.contractNth j (· * ·) ![a, b, c, d, e]) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1)) = 1
  rw [Fin.prod_univ_five, h₀, c₀, c₁, c₂, c₃, c₄]
  norm_num
  have h := H a b c d e
  rw [← div_eq_one] at h
  rw [← inv_eq_one, ← h]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- The cocycle equation of the pentagonator on shapes. -/
theorem chartOmega_cocycle_eq (a b c d e : G) :
    L.chartOmega ![a, b, c, d] * L.chartOmega ![a, b, c * d, e] *
        L.chartOmega ![a * b, c, d, e] =
      L.chartOmega ![b, c, d, e] * L.chartOmega ![a, b * c, d, e] *
        L.chartOmega ![a, b, c, d * e] :=
  GradedTwoVect.cocycle_eq_of_associahedron L.pentagonator_chartOmega_associahedron a b c d e

/-- The ratio of `λ` and `μ` on `(1, b)` is the ratio of `ρ` and `μ` on `(a, 1)`. -/
theorem chartLambda_mul_chartMu (a b : G) :
    L.chartMu a 1 * L.chartLambda 1 b = L.chartMu 1 b * L.chartRho a 1 := by
  have h₂ := L.chartOmega_unit₂ a 1 b
  have h₃ := L.chartOmega_unit₃ a 1 b
  rw [one_mul, mul_inv_eq_iff_eq_mul] at h₂
  rw [mul_one] at h₃
  rw [← eq_inv_mul_iff_mul_eq] at h₂
  rw [h₂] at h₃
  generalize L.chartMu a b = x at h₃
  generalize L.chartMu a 1 = y at h₃ ⊢
  generalize L.chartMu 1 b = z at h₃ ⊢
  generalize L.chartLambda 1 b = l at h₃ ⊢
  generalize L.chartRho a 1 = r at h₃ ⊢
  rw [Units.ext_iff] at h₃ ⊢
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at h₃ ⊢
  field_simp at h₃
  linear_combination -h₃

/-- `λ` on `(c, 1)` is `ρ` on `(1, c)`. -/
theorem chartLambda_one_eq_chartRho (c : G) : L.chartLambda c 1 = L.chartRho 1 c := by
  have h := L.chartOmega_cocycle_eq 1 1 c 1 1
  have h₂ := L.chartOmega_unit₂ 1 c 1
  have h₃ := L.chartOmega_unit₃ 1 c 1
  simp only [one_mul, mul_one] at h h₂ h₃
  rw [mul_inv_eq_iff_eq_mul, inv_mul_cancel, mul_eq_one_iff_inv_eq] at h₂
  rw [← h₂] at h
  have h' : (L.chartLambda c 1)⁻¹ = L.chartOmega ![1, c, 1, 1] := by
    generalize L.chartOmega ![1, c, 1, 1] = w at h
    generalize (L.chartLambda c 1)⁻¹ = m at h
    have := congrArg (fun q => q * w⁻¹ * m⁻¹) h
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  rw [← h', mul_comm (L.chartRho 1 c)⁻¹] at h₃
  exact inv_injective (mul_left_cancel h₃)

/-- Twisted coherent lifts have trivial 2-unitor coefficients for a suitable twist. -/
theorem exists_unitNormalised : ∃ (φ : G → G → G → kˣ) (s : kˣ), ∀ a b : G,
    (L.twist φ s).chartLambda a b = 1 ∧ (L.twist φ s).chartMu a b = 1 ∧
      (L.twist φ s).chartRho a b = 1 := by
  let t := L.chartLambda 1 1 / L.chartMu 1 1
  have ht₁ : ∀ b, L.chartLambda 1 b = L.chartMu 1 b * t := fun b => by
    have h := L.chartLambda_mul_chartMu 1 b
    rw [← L.chartLambda_one_eq_chartRho 1] at h
    rw [← mul_left_cancel_iff (a := L.chartMu 1 1), h]
    rw [mul_comm (L.chartMu 1 b), mul_comm (L.chartMu 1 b), ← mul_assoc]
    simp [t]
  have ht₂ : ∀ a, L.chartRho a 1 = L.chartMu a 1 * t := fun a => by
    have h := L.chartLambda_mul_chartMu a 1
    rw [ht₁ 1, ← mul_assoc, mul_comm (L.chartMu a 1), mul_assoc, mul_left_cancel_iff] at h
    exact h.symm
  let φ : G → G → G → kˣ := fun a b c => if a = 1 then (L.chartLambda b c)⁻¹
    else if b = 1 then (L.chartMu a c * t)⁻¹ else if c = 1 then (L.chartRho a b)⁻¹ else 1
  refine ⟨φ, t, fun a b => ⟨?_, ?_, ?_⟩⟩
  · simp [chartLambda_twist, φ]
  · rw [chartMu_twist]
    by_cases ha : a = 1
    · subst ha
      simp [φ, ht₁, mul_comm]
    · simp [φ, ha, mul_comm]
  · rw [chartRho_twist]
    by_cases ha : a = 1
    · subst ha
      simp [φ, L.chartLambda_one_eq_chartRho b]
    · by_cases hb : b = 1
      · subst hb
        simp [φ, ha, ht₂]
      · simp [φ, ha, hb]

variable (hl : ∀ a b : G, L.chartLambda a b = 1) (hm : ∀ a b : G, L.chartMu a b = 1)
  (hr : ∀ a b : G, L.chartRho a b = 1)

include hl hm hr in
/-- With trivial 2-unitor coefficients the pentagonator gives a normalised cocycle. -/
theorem isNormalizedCocycle_chartOmega : IsNormalizedCocycle L.chartOmega := by
  have h₂ : ∀ a c d, L.chartOmega ![a, 1, c, d] = 1 := fun a c d => by
    simpa [hl, hm] using L.chartOmega_unit₂ a c d
  have h₃ : ∀ a b d, L.chartOmega ![a, b, 1, d] = 1 := fun a b d => by
    simpa [hm, hr] using L.chartOmega_unit₃ a b d
  have h₁ : ∀ c d e, L.chartOmega ![1, c, d, e] = 1 := fun c d e => by
    simpa [h₂] using L.chartOmega_cocycle_eq 1 1 c d e
  have h₄ : ∀ a b c, L.chartOmega ![a, b, c, 1] = 1 := fun a b c => by
    simpa [h₃] using L.chartOmega_cocycle_eq a b c 1 1
  refine ⟨isMulCocycleOf_of_eq _ L.chartOmega_cocycle_eq, fun g hg => ?_⟩
  have hg' : g = ![g 0, g 1, g 2, g 3] := by funext i; fin_cases i <;> rfl
  rw [hg']
  obtain ⟨i, hi⟩ := hg
  fin_cases i
  · rw [show g 0 = 1 from hi]; exact h₁ _ _ _
  · rw [show g 1 = 1 from hi]; exact h₂ _ _ _
  · rw [show g 2 = 1 from hi]; exact h₃ _ _ _
  · rw [show g 3 = 1 from hi]; exact h₄ _ _ _

end IsSimpleGroup.CoherentLifts

end HigherFusion

end

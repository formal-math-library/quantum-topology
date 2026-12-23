/-
Explicit solutions of the linearised Kapustin–Witten equations at the Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Values
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Solutions of the linearised equations at the Nahm pole

At the pole `Φ = y⁻¹ ∑ tₐ dxᵃ` the gauge-fixed linearised equations have the solutions
`a = y⁻¹ (t₀ dx⁰ - t₁ dx¹)` and `ϕ = y (t₀ dx⁰ - t₁ dx¹)`.

## Main results

* `KapustinWitten.HalfSpace.jetLinearization_poleComponents`: both solutions, on jets.
-/

noncomputable section

namespace KapustinWitten

open Filter
open scoped Topology

/-- A vector whose multiples by a negative power stay bounded at zero is zero. -/
theorem eq_zero_of_rpow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    {r C : ℝ} (hr : r < 0) (hv : ∀ᶠ c : ℝ in 𝓝[>] 0, ‖c ^ r • v‖ ≤ C) : v = 0 := by
  by_contra h0
  obtain ⟨c, h1, h2, h3⟩ := (hv.and ((((tendsto_rpow_neg_nhdsGT_zero hr).atTop_mul_const
    (norm_pos_iff.2 h0)).eventually_gt_atTop C).and self_mem_nhdsWithin)).exists
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt h3) _)] at h1
  exact h2.not_ge h1

section Algebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The two-form of the linearised equations in the Euclidean metric vanishes when six components
do. -/
theorem jetLinearization_one_fst {A φ : Fin 4 → 𝔸} {j : OneJet 𝔸 × OneJet 𝔸}
    {α β : Fin 4 → Fin 4 → 𝔸}
    (hα : ∀ μ ν, α μ ν = j.1.2 μ ν - j.1.2 ν μ + (A μ * j.1.1 ν - j.1.1 ν * A μ) -
      (A ν * j.1.1 μ - j.1.1 μ * A ν) -
      ((φ μ * j.2.1 ν - j.2.1 ν * φ μ) - (φ ν * j.2.1 μ - j.2.1 μ * φ ν)))
    (hβ : ∀ κ l, β κ l = j.2.2 κ l - j.2.2 l κ + (A κ * j.2.1 l - j.2.1 l * A κ) -
        (A l * j.2.1 κ - j.2.1 κ * A l) + ((j.1.1 κ * φ l - φ l * j.1.1 κ) -
        (j.1.1 l * φ κ - φ κ * j.1.1 l)))
    (h : α 0 3 + β 1 2 = 0 ∧ α 1 3 + β 2 0 = 0 ∧ α 2 3 + β 0 1 = 0 ∧ α 1 2 + β 0 3 = 0 ∧
      α 2 0 + β 1 3 = 0 ∧ α 0 1 + β 2 3 = 0) : (jetLinearization 1 0 A φ j).1 = 0 := by
  have hβs : ∀ μ ν, β ν μ = -β μ ν := fun μ ν => by rw [hβ, hβ]; abel
  have hv : (jetLinearization 1 0 A φ j).1 = fun μ ν => α μ ν + starTwo 1 β μ ν := by
    funext μ ν
    simp only [jetLinearization, hα μ ν, show β = _ from funext₂ hβ]
  obtain ⟨s03, s13, s23, s12, s20, s01⟩ := starTwo_one_values hβs
  obtain ⟨h03, h13, h23, h12, h20, h01⟩ := h
  have key := blockValue_valueBlock (v := (fun μ ν => α μ ν + starTwo 1 β μ ν, 0, 0)) fun μ ν => by
    simp only [hα, starTwo_swap 1 β μ ν]
    abel
  simp only [valueBlock, LinearMap.coe_mk, AddHom.coe_mk, s03, s13, s23, s12, s20, s01, h03, h13,
    h23, h12, h20, h01, neg_zero] at key
  rw [show ((![0, 0, 0, 0], ![0, 0, 0, 0]) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) = 0 from
    Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl), map_zero] at key
  exact hv.trans (congrArg Prod.fst key).symm

/-- The two scalars of the linearised equations in the Euclidean metric. -/
theorem jetLinearization_one_snd (A φ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) :
    (jetLinearization 1 0 A φ j).2 =
      (∑ μ, (j.2.2 μ μ + (A μ * j.2.1 μ - j.2.1 μ * A μ) + (j.1.1 μ * φ μ - φ μ * j.1.1 μ)),
        -∑ μ, (j.1.2 μ μ + (A μ * j.1.1 μ - j.1.1 μ * A μ) +
          (φ μ * j.2.1 μ - j.2.1 μ * φ μ))) := by
  simp only [jetLinearization, divergence, inv_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply, Finset.sum_const_zero, zero_add,
    Finset.sum_add_distrib]

end Algebra

namespace HalfSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The jet of a constant form times a function of `y`. -/
theorem jet_smul_const {f : ℝ → ℝ} {f' : ℝ} {z : Coord} (hf : HasDerivAt f f' (z 3))
    (p : Fin 4 → 𝔸) :
    jet (fun w => f (w 3) • p) z = (f (z 3) • p, Pi.single 3 (f' • p)) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h := ((hf.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3
    z)).smul_const (p ν)).fderiv
  simp only [jet, Function.comp_def, Pi.smul_apply] at h ⊢
  rw [h]
  by_cases hμ : μ = 3
  · subst hμ; simp
  · simp [Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne (Ne.symm hμ)]

/-- **Solutions at the pole**: `a = r y⁻¹ (t₀ dx⁰ - t₁ dx¹)` and `ϕ = s y (t₀ dx⁰ - t₁ dx¹)`. -/
theorem jetLinearization_poleComponents {t : Fin 3 → 𝔸} (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1) {z : Coord} (hz : z 3 ≠ 0) (r s : ℝ) :
    jetLinearization 1 0 0 (poleComponents t z)
      (jet (fun w => (r * (w 3)⁻¹) • ![t 0, -t 1, 0, 0]) z,
        jet (fun w => (s * w 3) • ![t 0, -t 1, 0, 0]) z) = 0 := by
  have hφ : poleComponents t z = ![(z 3)⁻¹ • t 0, (z 3)⁻¹ • t 1, (z 3)⁻¹ • t 2, 0] := by
    funext μ
    fin_cases μ <;> simp [poleComponents, Fin.snoc, Fin.castLT]
  rw [hφ, jet_smul_const ((hasDerivAt_inv hz).const_mul r),
    jet_smul_const ((hasDerivAt_id' (z 3)).const_mul s)]
  refine Prod.ext (jetLinearization_one_fst (fun _ _ => rfl) (fun _ _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) ((jetLinearization_one_snd _ _ _).trans ?_)
  all_goals
    simp [Fin.sum_univ_four, smul_smul, mul_assoc, mul_inv_cancel₀ hz, mul_comm (z 3)⁻¹ (s * _)]
  · linear_combination (norm := module) -(r * (z 3 ^ 2)⁻¹) • h12
  · linear_combination (norm := module) (r * (z 3 ^ 2)⁻¹) • h20
  · module
  · linear_combination (norm := module) s • h12
  · linear_combination (norm := module) -s • h20
  · module

end HalfSpace

end KapustinWitten

end

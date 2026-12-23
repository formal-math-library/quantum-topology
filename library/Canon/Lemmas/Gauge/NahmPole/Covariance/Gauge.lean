/-
The linearised Kapustin–Witten equations at a point after a change of gauge.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.Algebra.Algebra.Bilinear

/-!
# The linearised equations under a change of gauge, at a point

Let `σ` be the conjugation by the value of a gauge transformation `τ` and `θ μ = τ⁻¹ ∂_μ τ`.  The
connection becomes `σ A + θ`, the one-form `σ φ`, and a jet `(p, q)` becomes
`(σ p, σ q + [σ p, θ])`.  The linearisation is then moved by `σ`.

## Main results

* `KapustinWitten.linearization_conjugate`: the rule for the linearisation.
-/

open Matrix

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The first jet of a one-form after a change of gauge with value `σ` and derivative `θ`. -/
def conjJet (σ : 𝔸 →ₗ[ℝ] 𝔸) (θ : Fin 4 → 𝔸) (j : OneJet 𝔸) : OneJet 𝔸 :=
  (fun ν => σ (j.1 ν), fun μ ν => σ (j.2 μ ν) + (σ (j.1 ν) * θ μ - θ μ * σ (j.1 ν)))

/-- A value of the equations after a change of gauge. -/
def conjTarget (σ : 𝔸 →ₗ[ℝ] 𝔸) (v : Target 𝔸) : Target 𝔸 :=
  (fun μ ν => σ (v.1 μ ν), σ v.2.1, σ v.2.2)

/-- A linear map of the values commutes with the Hodge star. -/
theorem starTwo_map (σ : 𝔸 →ₗ[ℝ] 𝔸) (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) :
    starTwo g (fun κ l => σ (ω κ l)) = fun α β => σ (starTwo g ω α β) := by
  funext α β
  simp [starTwo, map_sum]

variable {σ : 𝔸 →ₗ[ℝ] 𝔸} (hσ : ∀ X Y, σ (X * Y) = σ X * σ Y) (θ : Fin 4 → 𝔸)

include hσ

/-- The covariant derivative of a moved jet is the moved covariant derivative. -/
theorem covariantDeriv_conj (A : Fin 4 → 𝔸) (j : OneJet 𝔸) (μ ν : Fin 4) :
    (conjJet σ θ j).2 μ ν + ((σ (A μ) + θ μ) * σ (j.1 ν) - σ (j.1 ν) * (σ (A μ) + θ μ)) =
      σ (j.2 μ ν + (A μ * j.1 ν - j.1 ν * A μ)) := by
  simp only [conjJet, map_add, map_sub, hσ, add_mul, mul_add]
  abel

/-- The divergence of a moved jet is the moved divergence. -/
theorem divergence_conj (h : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (A : Fin 4 → 𝔸)
    (j : OneJet 𝔸) :
    divergence h c (fun μ => σ (A μ) + θ μ) (conjJet σ θ j) = σ (divergence h c A j) := by
  simp only [divergence, map_add, map_sum, map_smul]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
  rw [← map_add]
  exact congrArg _ (covariantDeriv_conj hσ θ A j μ ν)

/-- **The linearised equations under a change of gauge**, at a point. -/
theorem linearization_conjugate (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ)
    (A φ : Fin 4 → 𝔸) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c (fun μ => σ (A μ) + θ μ) (fun μ => σ (φ μ))
        (conjJet σ θ j.1, conjJet σ θ j.2) =
      conjTarget σ (jetLinearization g c A φ j) := by
  have hd : ∀ (i : OneJet 𝔸) μ ν,
      (conjJet σ θ i).2 μ ν - (conjJet σ θ i).2 ν μ +
          ((σ (A μ) + θ μ) * σ (i.1 ν) - σ (i.1 ν) * (σ (A μ) + θ μ)) -
          ((σ (A ν) + θ ν) * σ (i.1 μ) - σ (i.1 μ) * (σ (A ν) + θ ν)) =
        σ (i.2 μ ν - i.2 ν μ + (A μ * i.1 ν - i.1 ν * A μ) - (A ν * i.1 μ - i.1 μ * A ν)) :=
    fun i μ ν => by
      simp only [conjJet, map_add, map_sub, hσ, add_mul, mul_add]
      abel
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · show (conjJet σ θ j.1).2 μ ν - (conjJet σ θ j.1).2 ν μ + _ - _ - _ + starTwo g _ μ ν = _
    simp only [show (conjJet σ θ j.1).1 = fun ν => σ (j.1.1 ν) from rfl,
      show (conjJet σ θ j.2).1 = fun ν => σ (j.2.1 ν) from rfl]
    rw [show (fun κ l => (conjJet σ θ j.2).2 κ l - (conjJet σ θ j.2).2 l κ +
        ((σ (A κ) + θ κ) * σ (j.2.1 l) - σ (j.2.1 l) * (σ (A κ) + θ κ)) -
        ((σ (A l) + θ l) * σ (j.2.1 κ) - σ (j.2.1 κ) * (σ (A l) + θ l)) +
        ((σ (j.1.1 κ) * σ (φ l) - σ (φ l) * σ (j.1.1 κ)) -
        (σ (j.1.1 l) * σ (φ κ) - σ (φ κ) * σ (j.1.1 l)))) =
      fun κ l => σ (j.2.2 κ l - j.2.2 l κ + (A κ * j.2.1 l - j.2.1 l * A κ) -
        (A l * j.2.1 κ - j.2.1 κ * A l) + ((j.1.1 κ * φ l - φ l * j.1.1 κ) -
        (j.1.1 l * φ κ - φ κ * j.1.1 l))) from funext₂ fun κ l => by
      rw [hd]; simp only [map_add, map_sub, hσ], starTwo_map, hd]
    simp only [conjTarget, jetLinearization, map_add, map_sub, hσ]
  · show divergence g⁻¹ c _ _ + _ = _
    rw [divergence_conj hσ]
    simp [conjTarget, jetLinearization, conjJet, map_add, map_sum, map_smul, map_sub, hσ]
  · show -(divergence g⁻¹ c _ _ + _) = _
    rw [divergence_conj hσ]
    simp [conjTarget, jetLinearization, conjJet, map_add, map_sum, map_smul, map_sub, hσ]

end KapustinWitten

end

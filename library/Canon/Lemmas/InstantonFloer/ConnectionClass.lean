/-
Solutions over a family of cobordisms as points of the moduli space.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.GaugeClass

/-!
# Solutions over a family as points of the moduli space

## Main result

* `Supplements.InstantonFamilies.mem_moduliSpace`: the gauge class of a solution over a family of
  cobordisms is a point of the moduli space.
-/

open SingularInstanton TranslationFamily
open scoped Quaternion

namespace Supplements

/-- **Solutions are points.**  Over a family of cobordisms the gauge class of every solution between
critical points is a point of the moduli space. -/
theorem InstantonFamilies.mem_moduliSpace {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty}
    {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
    {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath} {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} (h : IsFamilyBetween I hI W G P A₀ a₁ a₀)
    {τ : parameterSpace I} (h₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (h₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) {A : PairPath}
    (hA : IsSolution I hI W G P A₀ a₁ a₀ τ β₁ β₀ A) :
    (τ, cobordismGaugeOrbit (W τ) A) ∈ moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀ :=
  ⟨h, β₁, AuxData.mem_gaugeClass_self h₁, β₀, AuxData.mem_gaugeClass_self h₀, A, hA, rfl⟩

end Supplements

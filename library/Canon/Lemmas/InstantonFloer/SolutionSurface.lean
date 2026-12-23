/-
The surface of the solutions over a family of cobordisms.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.FurtherProofs.SingularCobordism.MetricSurface

/-!
# The surface of the solutions over a family

The metric of a cobordism of pairs has the cone angle `π` along one surface only.  So the solutions
at a parameter of a family are singular along the surface of the family at this parameter, and along
no other.

## Main result

* `SingularInstanton.TranslationFamily.exists_isOrbifoldForm`: the points of the moduli space over a
  family are classes of orbifold connections along the surfaces of the family.
-/

open scoped Quaternion

namespace SingularInstanton.TranslationFamily

variable {N : ℕ} {I : Finset (Fin N)} {hI : I.Nonempty} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin N → ℝ) → Gram4} {P : (Fin N → ℝ) → ℝ → Form → Form} {A₀ : (Fin N → ℝ) → PairPath}
  {n₁ n₀ : ℕ} {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {τ : parameterSpace I} {O : Set PairPath}
  {S : Set (ℝ × ℍ[ℝ])} {P' : ℝ → Form → Form} {s₁ s₀ : ℝ}

/-- **The surface of a solution is that of the family.**  If `S` is the surface of the cobordism at
`τ`, then the points of the moduli space over `τ` are classes of orbifold connections along `S`. -/
theorem exists_isOrbifoldForm (hO : (τ, O) ∈ moduliSpace I hI W G P A₀ a₁ a₀ β₁ β₀)
    (hS : IsSingularCobordism (W τ) (G τ) P' (A₀ τ) S s₁ s₀ a₁ a₀) :
    ∃ A ∈ O, IsOrbifoldForm S (W τ) (G τ) (A₀ τ) (A - A₀ τ) := by
  obtain ⟨-, _, -, _, -, A, ⟨⟨S', -, ⟨-, -, -, -, ⟨hS', -, -, hG'⟩, -⟩, hA⟩, -⟩, hO⟩ := hO
  obtain ⟨-, -, -, -, ⟨hS, -, -, hG⟩, -⟩ := hS
  refine ⟨A, hO.superset ⟨fun _ _ => 1, contDiffOn_const, by simp, fun t x _ => ?_⟩,
    (hG'.subset hG hS'.1).antisymm (hG.subset hG' hS.1) ▸ hA⟩
  simp [gaugeTransform, frameDeriv]

end SingularInstanton.TranslationFamily

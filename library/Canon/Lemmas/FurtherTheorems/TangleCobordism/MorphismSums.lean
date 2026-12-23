import Canon.Lemmas.FurtherTheorems.TangleCobordism.GradedChains
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Morphism

/-!
# Sums and multiples of morphisms of marked tangle diagrams

## Main results

* `FurtherTheorems.TangleCobordism.IsMorphism.add`, `FurtherTheorems.TangleCobordism.IsMorphism.smul`:
  sums and rational multiples of morphisms.
* `FurtherTheorems.TangleCobordism.IsNullMorphism.smul`: rational multiples of null morphisms.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ D₁ : MarkedCode ε} {p : ZMod 2} {h q : ℤ}
  {f f' : D₀.Chain n →ₗ[ℚ] D₁.Chain n}

theorem IsEndLinear.add (hf : IsEndLinear f) (hf' : IsEndLinear f') : IsEndLinear (f + f') :=
  fun i v => by rw [LinearMap.add_apply, LinearMap.add_apply, smul_add, hf, hf']

theorem IsEndLinear.smul (hf : IsEndLinear f) (u : ℚ) : IsEndLinear (u • f) := fun i v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, smul_comm]

/-- Sums of homogeneous maps are homogeneous. -/
theorem isHomogeneous_add (hf : IsHomogeneous n p h q f) (hf' : IsHomogeneous n p h q f') :
    IsHomogeneous n p h q (f + f') := fun e i j v hv => hasTridegree_iff_hasDegreeIn.2
  ((hasTridegree_iff_hasDegreeIn.1 (hf e i j v hv)).add
    (hasTridegree_iff_hasDegreeIn.1 (hf' e i j v hv)))

/-- Rational multiples of homogeneous maps are homogeneous. -/
theorem isHomogeneous_smul (hf : IsHomogeneous n p h q f) (u : ℚ) : IsHomogeneous n p h q (u • f) :=
  fun e i j v hv => hasTridegree_iff_hasDegreeIn.2
    ((hasTridegree_iff_hasDegreeIn.1 (hf e i j v hv)).smul u)

/-- Sums of morphisms are morphisms. -/
theorem IsMorphism.add (hf : IsMorphism p q f) (hf' : IsMorphism p q f') :
    IsMorphism p q (f + f') := by
  obtain ⟨K, h₁, h₂, h₃⟩ := hf.edge
  obtain ⟨K', h₁', h₂', h₃'⟩ := hf'.edge
  refine ⟨hf.linear.add hf'.linear, isHomogeneous_add hf.homogeneous hf'.homogeneous, fun v => ?_,
    K + K', h₁.add h₁', isHomogeneous_add h₂ h₂', fun v => ?_⟩
  · simp only [LinearMap.add_apply, map_add, hf.factor, hf'.factor, smul_add]
  · simp only [LinearMap.add_apply, map_add, smul_add]
    rw [add_sub_add_comm, h₃, h₃']
    abel

/-- Rational multiples of morphisms are morphisms. -/
theorem IsMorphism.smul (hf : IsMorphism p q f) (u : ℚ) : IsMorphism p q (u • f) := by
  obtain ⟨K, h₁, h₂, h₃⟩ := hf.edge
  refine ⟨hf.linear.smul u, isHomogeneous_smul hf.homogeneous u, fun v => ?_, u • K, h₁.smul u,
    isHomogeneous_smul h₂ u, fun v => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, hf.factor, smul_comm u]
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, ← smul_sub, h₃, smul_add,
      smul_comm u]

/-- Rational multiples of null morphisms are null. -/
theorem IsNullMorphism.smul (hf : IsNullMorphism p q f) (u : ℚ) : IsNullMorphism p q (u • f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  refine ⟨u • η, u • K, h₁.smul u, isHomogeneous_smul h₂ u, fun v => ?_, h₄.smul u,
    isHomogeneous_smul h₅ u, fun v => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, h₃, smul_comm u]
  · simp only [LinearMap.smul_apply, LinearMap.map_smul_of_tower, h₆, smul_add, smul_comm u]

end FurtherTheorems.TangleCobordism

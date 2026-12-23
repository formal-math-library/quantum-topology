import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Algebra
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.KostantSlice

/-!
# Normality of the algebras of Ginzburg and Kazhdan

## Main results

* `FurtherTheory.GinzburgKazhdan.isGenericallySymplecticNormalVariety_balancedAlgebra`: an algebra
  of Ginzburg and Kazhdan of finite type is the coordinate ring of a normal, generically symplectic
  variety of the expected dimension.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- The derivative of the composition with the inverse. -/
theorem unitDerivative_inv {φ : PointGroup G → ℂ} {f : G.functions} (hf : ∀ g, φ g = g.ofConv f)
    (x : G.LieAlg) : unitDerivative x (fun g ↦ φ g⁻¹) = -unitDerivative x φ := by
  rw [unitDerivative_eq hf, unitDerivative_eq (φ := fun g ↦ φ g⁻¹)
    (f := HopfAlgebra.antipode ℂ f) fun g ↦ hf g⁻¹, PointDerivation.toForm_antipode]

variable [IsSemisimple ℂ G.LieAlg] [ConnectedSpace (PrimeSpectrum G.functions)]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
  {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]

/-- **The varieties of Ginzburg and Kazhdan** are normal and generically symplectic, of the
expected dimension, if they are of finite type. -/
theorem isGenericallySymplecticNormalVariety_balancedAlgebra
    (hfin : Algebra.FiniteType ℂ (balancedAlgebra hehf α).carrier) :
    (balancedAlgebra hehf α).poisson.IsGenericallySymplecticNormalVariety ∧
      ringKrullDim (balancedAlgebra hehf α).carrier +
          (Fintype.card α * rank ℂ G.LieAlg : ℕ) =
        (Fintype.card α * finrank ℂ G.LieAlg + 2 * rank ℂ G.LieAlg : ℕ) := by
  have : Algebra.FiniteType ℂ (balancedFunctions (kostantSlice hehf) α) := hfin
  refine isGenericallySymplecticNormalVariety_of_finiteType hehf (P := balancedPoisson hehf α)
    (μ := legMomentMap hehf) (legMomentMap_apply hehf)
    (fun a ↦ (legAction hehf a).comoment_lie) fun a ξ F s ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_legFunction F.2.1 a 1 s
  rw [balancedPoisson_legMomentMap, bundlePoisson_bundleMoment, legDerivative,
    ← unitDerivative_inv hφ]
  refine congrArg _ (funext fun k ↦ ?_)
  rw [legFunction_self]
  simp [Pi.mulSingle]

end FurtherTheory.GinzburgKazhdan

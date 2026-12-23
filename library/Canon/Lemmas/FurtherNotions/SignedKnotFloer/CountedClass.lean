/-
Counted classes off two basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.HeegaardFloer.IntegralHomology

/-!
# Counted classes off two basepoints
-/

open Set HeegaardFloer
open AnalyticDiagram.integralHomology (IsCounted)
open scoped Manifold

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b : Fin d → Set S} {w z : S} {M A : ↥(torus a ∩ torus b) → ℤ}

/-- Where there are relative gradings, the counted classes off both basepoints are those with index
one and multiplicities zero. -/
theorem isCounted_and_iff
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk a b w z M A)
    {x y : ↥(torus a ∩ torus b)} (φ : WhitneyClass (torus a) (torus b) x.1 y.1) :
    IsCounted SymmetricProductSpace.mk a b w φ 0 ∧ IsCounted SymmetricProductSpace.mk a b z φ 0 ↔
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 ∧
        HasClassMultiplicity SymmetricProductSpace.mk a b w φ 0 ∧
          HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0 := by
  refine ⟨fun h' => ⟨(h'.1.1 1).2 rfl, (h'.1.2 0).2 rfl, (h'.2.2 0).2 rfl⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  have hμ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 1 := fun μ =>
    ⟨fun hμ => by
      have e₁ := h.1 x y φ μ 0 hμ h₂
      have e₂ := h.1 x y φ 1 0 h₁ h₂
      omega, fun hμ => hμ ▸ h₁⟩
  refine ⟨⟨hμ, fun k => ⟨fun hk => ?_, fun hk => hk ▸ h₂⟩⟩,
    hμ, fun k => ⟨fun hk => ?_, fun hk => hk ▸ h₃⟩⟩
  · have e₁ := h.1 x y φ 1 k h₁ hk
    have e₂ := h.1 x y φ 1 0 h₁ h₂
    omega
  · have e₁ := h.2 x y φ 0 k h₂ hk
    have e₂ := h.2 x y φ 0 0 h₂ h₃
    omega

end FurtherNotions.SignedKnotFloer

end

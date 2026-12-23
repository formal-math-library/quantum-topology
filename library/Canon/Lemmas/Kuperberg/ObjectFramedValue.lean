/-
Values of framed 3-manifolds for a Hopf object in terms of one framing.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Kuperberg.PresentedPair

/-!
# Values in terms of one framing

A value of a framed 3-manifold is the scalar of a framed Heegaard diagram which presents the mean of
two framings, one of them homotopic to the given one. The other framing always exists.

## Main results

* `Kuperberg.Integrals.isFramedValue_iff`: the values of a framed manifold by a framing in the
  position of `Kuperberg.Integrals.IsFramedValue.IsPresented`.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe v u

namespace Kuperberg.Integrals

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H : C}
  [HopfObj H] {P : Integrals H} {k : Type*} [Field k] [Linear k C] {z : k}

/-- A value of a framed manifold is the scalar of a framed Heegaard diagram for a homotopic framing
in the position of `Kuperberg.Integrals.IsFramedValue.IsPresented`. -/
theorem isFramedValue_iff :
    P.IsFramedValue k o F z ↔
      ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ) (H₁ H₂ : Set M)
        (α β : Fin g → Circle → M), Manifold.FramingHomotopic o F F' ∧
          IsFramedValue.IsPresented o F' H₁ H₂ α β ∧
          IsDiagramValue P.typed k o F' H₁ H₂ α β z := by
  constructor
  · rintro ⟨F', G, g, H₁, H₂, α, β, hF, ⟨-, -, -, χ, -, hχ, -⟩, hz⟩
    exact ⟨F', g, H₁, H₂, α, β, hF, ⟨χ, hχ⟩, hz⟩
  · rintro ⟨F', g, H₁, H₂, α, β, hF, hP, hz⟩
    obtain ⟨G, hG⟩ := isPresentedFraming_iff.2
      ⟨let ⟨_, _, _, c, lower, upper, n, t, _, hc, _⟩ := hz; ⟨c, lower, upper, n, t, hc⟩, hP⟩
    exact ⟨F', G, g, H₁, H₂, α, β, hF, hG, hz⟩

end Kuperberg.Integrals

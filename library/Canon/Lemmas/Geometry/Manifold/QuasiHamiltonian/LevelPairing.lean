/-
The fused form on the level set is the pairing of parabolic cocycles.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LevelTangent
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ParabolicPairing

/-!
# The fused form on the level set

At a point of the level set of the word of handles and punctures, a two-form that is half the
pairing along the word plus the forms of the conjugacy classes takes on tangent vectors of the
level set the values of the parabolic pairing of their cocycles.

## Main results

* `LieGroup.toBilin_eq_parabolicPairing`: for given cocycles.
-/

open Set Function QuasiHamiltonian
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  {m : OrthogonalStructure I G} {g r : ℕ} {a b : Fin g → M → G} {c : Fin r → M → G}

/-- A form given by the word and the terms of the conjugacy classes is the parabolic pairing. -/
theorem toBilin_eq_parabolicPairing {Γ : Type*} [Group Γ] {x : M}
    (hda : ∀ i, MDifferentiableAt J I (a i) x) (hdb : ∀ i, MDifferentiableAt J I (b i) x)
    {φ : Γ →* G} {A B : Fin g → Γ} {C : Fin r → Γ} (hA : ∀ i, φ (A i) = a i x)
    (hB : ∀ i, φ (B i) = b i x) (hC : ∀ j, φ (C j) = c j x)
    (h : Goldman.commutatorPrefix A B g * (List.ofFn C).prod = 1)
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {v w : TangentSpace J x} {U W : Γ → E}
    (hU : ∀ γ δ, U (γ * δ) = U γ + adjointEquiv I (φ γ) (U δ))
    (hW : ∀ γ δ, W (γ * δ) = W γ + adjointEquiv I (φ γ) (W δ))
    (hUA : ∀ i, U (A i) = rightMomentDeriv I J (a i) x v)
    (hUB : ∀ i, U (B i) = rightMomentDeriv I J (b i) x v)
    (hUC : ∀ j, U (C j) = rightMomentDeriv I J (c j) x v)
    (hWA : ∀ i, W (A i) = rightMomentDeriv I J (a i) x w)
    (hWB : ∀ i, W (B i) = rightMomentDeriv I J (b i) x w)
    (hWC : ∀ j, W (C j) = rightMomentDeriv I J (c j) x w)
    {ξ η : Fin r → E}
    (hξ : ∀ j, rightMomentDeriv I J (c j) x v = ξ j - adjointEquiv I (c j x) (ξ j))
    (hη : ∀ j, rightMomentDeriv I J (c j) x w = η j - adjointEquiv I (c j x) (η j))
    (hσ : (σ x).toBilin v w = 2⁻¹ * (m.momentPairing J (handleLetters a b ++ List.ofFn c) x v w +
      ∑ j, (m.bilin (adjointEquiv I (c j x) (ξ j)) (η j) -
        m.bilin (adjointEquiv I (c j x) (η j)) (ξ j)))) :
    (σ x).toBilin v w = parabolicPairing ((adjointModelRep G I).comp φ) m.bilin A B C U W ξ := by
  rw [hσ, momentPairing_handleLetters_append hda hdb hA hB hC h hU hW hUA hUB hUC hWA hWB hWC
    ξ η hξ hη, inv_mul_cancel_left₀ (two_ne_zero (α := ℝ))]
  rfl

end LieGroup

end

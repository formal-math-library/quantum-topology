import Canon.Lemmas.LieSuper.Ladder.Basic
import Canon.Lemmas.LieSuper.Ladder.RungCalc
import Canon.Lemmas.Links2.LieSuper.OspVogel
import Canon.Lemmas.Links2.Proofs.LieSuper.Rung
import Canon.Published2.LieSuper.VogelParameters

/-!
# The cubic relation of the rung operator and the Vogel parameters

The proofs on ladders in a metrized Lie superalgebra write the relation of degree three of the rung
operator, and with it the Vogel parameters, in a homogeneous basis.  The relation is the official
characteristic identity of the split Casimir operator for a polynomial of degree three, and the
parameters are the official ones.

## Main results

* `Published2.Links.VogelParameters.hasRungCubic_iff`
* `Published2.Links.VogelParameters.hasVogelParameters_iff`
-/

open LieSuperalgebraB Published2.LieSuper Polynomial
open scoped TensorProduct

namespace Published2.Links.VogelParameters

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L] [Fintype ι]
  [DecidableEq ι] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The two Casimir tensors agree. -/
theorem casimirTensor_eq (hB : g.IsMetrized B) (b : g.HomogeneousBasis ι) :
    casimirTensor B b.basis = LieAlgebra.casimirTensor B.flip := by
  rw [casimirTensor_flip_eq_sum hB.nondegenerate (B.flip.dualBasis hB.nondegenerate.flip b.basis),
    LinearMap.BilinForm.dualBasis_dualBasis_flip, Rung.flip_dualBasis_eq_dualVec hB, casimirTensor]

/-- **The cubic relation of the rung operator is a characteristic identity.**  For a metrized Lie
superalgebra of finite dimension the relation with the coefficients `e₁`, `e₂`, `e₃` in any
homogeneous basis is the official characteristic identity of the split Casimir operator for the
polynomial `X³ - e₁ X² + e₂ X - e₃`. -/
theorem hasRungCubic_iff (hB : g.IsMetrized B) (b : g.HomogeneousBasis ι) (e₁ e₂ e₃ κ : K) :
    g.HasRungCubic B b e₁ e₂ e₃ κ ↔
      HasCharacteristicIdentity hB (X ^ 3 - C e₁ * X ^ 2 + C e₂ * X - C e₃) κ := by
  have hP : (g.rung B b ^ 3 - e₁ • g.rung B b ^ 2 + e₂ • g.rung B b - e₃ • 1 :
      Module.End K (L ⊗[K] L)) = aeval (splitCasimir hB g.isCompl g.bracket g.bracket)
        (X ^ 3 - C e₁ * X ^ 2 + C e₂ * X - C e₃) := by
    simp [Rung.rung_eq_splitCasimir hB b, Algebra.smul_def]
  have hs {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
      superSwap g (x ⊗ₜ[K] y) = (-1 : K) ^ (i.val * j.val) • y ⊗ₜ[K] x := by
    rw [RungCalc.superSwap_tmul g hx hy]
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp [Jacobi.Diagram.ksgn, ZMod.val_one]
  rw [HasRungCubic, hP, casimirTensor_eq hB b]
  refine ⟨fun h i j x hx y hy => hs hx hy ▸ h x y, fun h x y => ?_⟩
  have := RungCalc.tensor_ext (g := g)
    (F := aeval (splitCasimir hB g.isCompl g.bracket g.bracket)
      (X ^ 3 - C e₁ * X ^ 2 + C e₂ * X - C e₃) ∘ₗ (LinearMap.id + superSwap g))
    (G := (2 * κ) • (TensorProduct.lift B).smulRight (LieAlgebra.casimirTensor B.flip))
    fun i j x y hx hy => by simpa [hs hx hy, smul_smul] using h i j x hx y hy
  simpa [smul_smul] using LinearMap.congr_fun this (x ⊗ₜ y)

/-- **The Vogel parameters agree** for every metrized Lie superalgebra of finite dimension. -/
theorem hasVogelParameters_iff (hB : g.IsMetrized B) (a b c : K) :
    g.HasVogelParameters B a b c ↔ HasVogelParameters hB a b c := by
  have hP : (X ^ 3 - C (-(a + b + c)) * X ^ 2 + C (a * b + b * c + c * a) * X - C (-(a * b * c)) :
      K[X]) = (X + C a) * (X + C b) * (X + C c) := by
    simp only [map_neg, map_add, map_mul]
    ring
  constructor
  · rintro ⟨h, n, w, hw⟩
    exact ⟨h, hP ▸ (hasRungCubic_iff hB w _ _ _ _).1 hw⟩
  · rintro ⟨h, hw⟩
    obtain ⟨n, ⟨w⟩⟩ := g.nonempty_homogeneousBasis
    exact ⟨h, n, w, (hasRungCubic_iff hB w _ _ _ _).2 (hP ▸ hw)⟩

end Published2.Links.VogelParameters

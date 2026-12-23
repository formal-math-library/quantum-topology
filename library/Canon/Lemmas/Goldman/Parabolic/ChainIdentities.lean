/-
The pairing of parabolic cocycles with values in the Lie algebra of a Lie group.
-/
import Canon.Lemmas.Supplements.GoldmanBracket.ParabolicPairing

/-!
# The parabolic pairing on any chain bounded by the boundary loops

For a chain `c` with boundary `∑ⱼ [ℓⱼ]` and an invariant symmetric form on the Lie algebra, the
pairing of parabolic cocycles is alternating and kills coboundaries.  This fixes the sign of the
boundary terms.

## Main results

* `Goldman.parabolicCupPairing_add_swap`: the pairing is skew.
* `Goldman.parabolicCupPairing_coboundary`: it kills coboundaries.
-/

open Supplements
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type} [Group π] {B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)} {φ : π →* G}
  {c : π × π →₀ ℤ} {r : ℕ} {ℓ : Fin r → π}

/-- **The pairing of parabolic cocycles is skew** on any chain bounded by the loops. -/
theorem parabolicCupPairing_add_swap
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ (a : π) x y, B (LieGroup.adRepresentation I G (φ a) x)
      (LieGroup.adRepresentation I G (φ a) y) = B x y)
    (hsymm : ∀ x y, B x y = B y x) {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    {ξ η : Fin r → GroupLieAlgebra I G}
    (hξ : ∀ j, u (ℓ j) = ξ j - LieGroup.adRepresentation I G (φ (ℓ j)) (ξ j))
    (hη : ∀ j, v (ℓ j) = η j - LieGroup.adRepresentation I G (φ (ℓ j)) (η j)) :
    parabolicCupPairing I B φ c ℓ ξ u v + parabolicCupPairing I B φ c ℓ η v u = 0 :=
  relativeCup_add_swap (ρ := (LieGroup.adRepresentation I G).comp φ) hc hB hsymm hu hv hξ hη

/-- **The pairing kills coboundaries** `u γ = z - γ • z` with every `ξⱼ = z`. -/
theorem parabolicCupPairing_coboundary
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ π ℤ)).hom c = ∑ j, Finsupp.single (ℓ j) 1)
    (hB : ∀ (a : π) x y, B (LieGroup.adRepresentation I G (φ a) x)
      (LieGroup.adRepresentation I G (φ a) y) = B x y)
    (z : GroupLieAlgebra I G) {v : π → GroupLieAlgebra I G}
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y)) :
    parabolicCupPairing I B φ c ℓ (fun _ ↦ z)
      (fun γ ↦ z - LieGroup.adRepresentation I G (φ γ) z) v = 0 :=
  relativeCup_coboundary (ρ := (LieGroup.adRepresentation I G).comp φ) hc hB z hv

end Goldman

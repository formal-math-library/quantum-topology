import Canon.Lemmas.HQFT.Cover.Theory
import Canon.Lemmas.HQFT.Cover.Doubling
import Canon.Lemmas.HQFT.Cover.Swap

/-!
# The theory of the double cover of the circle

The homotopy quantum field theory of dimension `1 + 1` with target the circle `ℝ/ℤ` that counts
the lifts through the double cover `θ ↦ 2 θ`. The module of a circle depends on the class of its
loop: it is zero for the circle wound an odd number of times around the target, and free of rank
two for the circle wound an even number of times. The annulus whose segment over the base point
goes once around the target, between two circles with the constant map, exchanges the two lifts,
so its homomorphism is not the identity.

## Main definitions

* `HQFT.Model.dblHQFT K`: the theory of the double cover of the circle.
-/

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus

universe w

variable (K : Type w) [CommRing K]

/-- The homotopy quantum field theory of dimension `1 + 1` with target the circle `ℝ/ℤ` that
counts the lifts through the double cover `θ ↦ 2 θ`. -/
def dblHQFT : HQFT.{0} Circ 0 1 K :=
  coverHQFT (windCirc 2) (isCoveringMap_windCirc two_ne_zero) (finite_fiber_windCirc two_ne_zero) K

/-- In the theory of the double cover, the module of the circle wound an odd number of times
around the target is zero: its loop has no lift. -/
theorem subsingleton_space_dblHQFT {m : ℤ} (hm : Odd m) :
    Subsingleton ((dblHQFT K).space (circleX (windCirc m) (windCirc_zero m))) := by
  have : IsEmpty (Lifts (windCirc 2) (windCirc m)) := isEmpty_lifts_windCirc_two hm
  exact inferInstanceAs (Subsingleton (Lifts (windCirc 2) (windCirc m) →₀ K))

/-- In the theory of the double cover, the module of the circle wound an even number of times
around the target is free of rank two: its loop has two lifts. -/
theorem nonempty_linearEquiv_space_dblHQFT {m : ℤ} (hm : Even m) :
    Nonempty ((dblHQFT K).space (circleX (windCirc m) (windCirc_zero m)) ≃ₗ[K] (Fin 2 → K)) := by
  have hc : Nat.card (Lifts (windCirc 2) (windCirc m)) = 2 := card_lifts_windCirc_two hm
  have : Finite (Lifts (windCirc 2) (windCirc m)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact two_ne_zero)
  exact ⟨(Finsupp.domLCongr (Finite.equivFinOfCardEq hc)).trans
    (Finsupp.linearEquivFunOnFinite K K (Fin 2))⟩

/-- In the theory of the double cover, the homomorphism of the annulus with the characteristic
map `(θ, t) ↦ t`, from the circle with the constant map to itself, is not the identity. -/
theorem τ_dblHQFT_heightMap_ne [Nontrivial K] :
    (dblHQFT K).τ (annulusX heightMap (heightMap_bot 0) (heightMap_top 0)) ∘ₗ
        ((dblHQFT K).act (circleToBase₀ (g := ContinuousMap.const Circ (0 : Circ)) (hg := rfl)
          heightMap_bot)).toLinearMap ≠
      ((dblHQFT K).act (circleToBase₁ (g := ContinuousMap.const Circ (0 : Circ)) (hg := rfl)
        heightMap_top)).toLinearMap :=
  coverTau_heightMap_ne K

end HQFT.Model

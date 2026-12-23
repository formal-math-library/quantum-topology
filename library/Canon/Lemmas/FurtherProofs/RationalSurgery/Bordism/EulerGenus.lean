/-
The Euler characteristic of a connected surface with empty incoming end.
-/
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.SurfaceWeightHandle

/-!
# The Euler characteristic of a connected surface in terms of its genus

A connected two-dimensional oriented bordism `W` from the empty manifold to a one-manifold `N`
is a compact connected oriented surface whose boundary circles are the circles of `N`.  Its
Euler characteristic, that of singular homology, is `2 - 2 g - n`, where `g` is the genus
`BordismB.genus` of `W` and `n` is the number of circles of `N`.

The class of `W` in the bordism category is a handled spider with relabelled legs or a closed
surface (`BordismB.Hom.mk_eq_hspider_or_closedSurface`), the weights `exp (κ * (χ(W) - χ(N) / 2))`
of these classes are known (`BordismB.eulerWeight_hspider`, `BordismB.eulerWeight_closedSurface`),
and the real exponential is injective.

## Main results

* `BordismB.ClosedOrientedManifold.eulerCharacteristic_eq_zero`: a closed one-manifold has Euler
  characteristic `0`.
* `BordismB.eulerCharacteristic_eq_and_eq_zero_of_connectedSpace`: `χ(W) = 2 - 2 g - n`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory AlgebraicTopology

noncomputable section

namespace FurtherProofs.RationalSurgery.BordismB

open _root_.BordismB
open ClosedOrientedManifold

/-- The disjoint union of `n` circles has Euler characteristic `0`. -/
theorem eulerCharacteristic_tensorPow_circle (n : ℕ) :
    eulerCharacteristic (BraidRep.tensorPow circle n).carrier = 0 := by
  induction n with
  | zero => exact ClosedOrientedManifold.eulerCharacteristic_empty 1
  | succ n ih =>
    have e : eulerCharacteristic (circle.sum (BraidRep.tensorPow circle n)).carrier =
        eulerCharacteristic circle.carrier +
          eulerCharacteristic (BraidRep.tensorPow circle n).carrier :=
      ClosedOrientedManifold.eulerCharacteristic_sum circle (BraidRep.tensorPow circle n)
    rw [eulerCharacteristic_circle, ih, add_zero] at e
    exact e

/-- The equation `exp (x) = exp (y)` between complex exponentials of real numbers, read in the
real numbers. -/
theorem eq_of_exp_ofReal_eq {x y : ℝ} (h : Complex.exp (x : ℂ) = Complex.exp (y : ℂ)) : x = y :=
  Real.exp_injective (Complex.ofReal_injective (by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, h]))

variable {N : ClosedOrientedManifold 1}

/-- **The Euler characteristic of a connected surface.**  A connected two-dimensional oriented
bordism of genus `γ` from the empty manifold to a one-manifold with `n` circles has Euler
characteristic `2 - 2 γ - n`, and the one-manifold has Euler characteristic `0`. -/
theorem eulerCharacteristic_eq_and_eq_zero_of_connectedSpace
    (W : BordismB (ClosedOrientedManifold.empty 1) N) [ConnectedSpace W.carrier] {γ : ℕ}
    (hγ : ∀ c, genus W c = γ) :
    eulerCharacteristic W.carrier =
        2 - 2 * (γ : ℤ) - (Fintype.card (ConnectedComponents N.carrier) : ℤ) ∧
      eulerCharacteristic N.carrier = 0 := by
  have hW : ∀ κ : ℂ, Hom.eulerWeight κ (1 / 2)
      (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ N) =
      Complex.exp (κ * (eulerCharacteristic W.carrier -
        1 / 2 * eulerCharacteristic (ClosedOrientedManifold.empty 1).carrier -
        (1 - 1 / 2) * eulerCharacteristic N.carrier)) := fun κ => rfl
  rcases Hom.mk_eq_hspider_or_closedSurface W hγ with ⟨k, φ, hφ, e⟩ | ⟨ψ, hψ, e⟩
  · have hcard := hφ.card_circles_eq
    rw [card_circles_tensorPow_circle] at hcard
    obtain ⟨d, hd, rfl⟩ := hφ
    have hN : eulerCharacteristic N.carrier = 0 := by
      rw [← ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph d,
        eulerCharacteristic_tensorPow_circle]
    refine ⟨?_, hN⟩
    have h1 := congrArg (Hom.eulerWeight 1 (1 / 2)) e
    rw [hW, Hom.eulerWeight_categoryComp, eulerWeight_hspider, isoOfDiffeo_hom,
      Hom.eulerWeight_ofDiffeo, hN, ClosedOrientedManifold.eulerCharacteristic_empty] at h1
    simp only [one_mul, mul_one, Int.cast_zero, mul_zero, sub_zero] at h1
    have h2 : ((eulerCharacteristic W.carrier : ℝ)) = 2 - 2 * (γ : ℝ) - ((k : ℝ) + 1) :=
      eq_of_exp_ofReal_eq (by push_cast; exact h1)
    rw [← hcard]
    exact_mod_cast h2
  · have hcard := hψ.card_circles_eq
    rw [card_circles_unit] at hcard
    obtain ⟨d, hd, rfl⟩ := hψ
    have hN : eulerCharacteristic N.carrier = 0 := by
      rw [← ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph d]
      exact ClosedOrientedManifold.eulerCharacteristic_empty 1
    refine ⟨?_, hN⟩
    have h1 := congrArg (Hom.eulerWeight 1 (1 / 2)) e
    rw [hW, Hom.eulerWeight_categoryComp, eulerWeight_closedSurface, isoOfDiffeo_hom,
      Hom.eulerWeight_ofDiffeo, hN, ClosedOrientedManifold.eulerCharacteristic_empty] at h1
    simp only [one_mul, mul_one, Int.cast_zero, mul_zero, sub_zero] at h1
    have h2 : ((eulerCharacteristic W.carrier : ℝ)) = 2 - 2 * (γ : ℝ) :=
      eq_of_exp_ofReal_eq (by push_cast; exact h1)
    rw [← hcard]
    have h3 : eulerCharacteristic W.carrier = 2 - 2 * (γ : ℤ) := by exact_mod_cast h2
    rw [h3]
    simp

end FurtherProofs.RationalSurgery.BordismB

/-
The slopes next to a filling, seen from its core.
-/
import Canon.Lemmas.FloerTheory.SlopeFillings.Coefficients
import Canon.Lemmas.Manifold3.SurgeryCoreTube

/-!
# The slopes at distance one from a filling

Let `N` be the filling of a tube along the slope `v = (p, q)` and let `g` be a slope with
`p g₂ - q g₁ = 1`.  The core of `N` has a tube on which an integral coefficient `c + k` gives the
filling of the first tube along `g + k v`, for one integer `c` and every `k`.  So `N` and the
fillings along `g` and `g + v` are the three manifolds of an integral surgery triangle.

## Main results

* `FloerTheory.SlopeFillings.exists_coreTube_adjacent`
* `FloerTheory.SlopeFillings.isOrientedDehnSurgery_neg_iff`: a slope and its negative fill alike.
-/

open scoped Manifold ContDiff
open Manifold3

noncomputable section

namespace FloerTheory.SlopeFillings

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}

/-- A slope and its negative fill alike. -/
theorem isOrientedDehnSurgery_neg_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (p q : ℤ) :
    IsOrientedDehnSurgery oY T (fun _ => -p) (fun _ => -q) oM ↔
      IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM :=
  ⟨fun h => isOrientedDehnSurgery_of_neg h (fun _ => (neg_neg p).symm) fun _ => (neg_neg q).symm,
    fun h => isOrientedDehnSurgery_of_neg h (fun _ => rfl) fun _ => rfl⟩

/-- **The slopes at distance one from a filling.** -/
theorem exists_coreTube_adjacent {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {p q : ℤ}
    (hM : IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM) {g₁ g₂ : ℤ}
    (hg : p * g₂ - q * g₁ = 1) :
    ∃ (K : Knot.Link (𝓡 3) M 1) (U : Knot.Tube K) (c : ℤ), U.PreservesOrientation oM ∧
      ∀ (k : ℤ) {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N),
        IsOrientedDehnSurgery oM U (fun _ => c + k) (fun _ => 1) oN ↔
          IsOrientedDehnSurgery oY T (fun _ => k * p + g₁) (fun _ => k * q + g₂) oN := by
  obtain ⟨K, U, r, s, -, hdet, hU, -, hiff⟩ := hM.exists_coreTube
  refine ⟨K, U, s 0 * (g₁ - r 0) - r 0 * (g₂ - s 0), hU, fun k N _ _ _ oN => ?_⟩
  have h0 := hdet 0
  rw [hiff]
  convert Iff.rfl using 2 <;> funext i <;> obtain rfl := Subsingleton.elim i 0
  · linear_combination r 0 * hg - g₁ * h0
  · linear_combination s 0 * hg - g₂ * h0

end FloerTheory.SlopeFillings

end

/-
Closed surfaces with a line of odd degree and with circles on their handles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SimpleZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleShift

/-!
# Twisted surfaces

The bundle over the product of a closed surface and a torus is given by a line over the surface and
by translations of the torus.  If the line has a section with one simple zero and the translations
turn once along a handle, then the bundle is odd on the surface and on a torus over the handle.

## Main definitions

* `FurtherProofs.InstantonKnot.IsCircleSystem I θ β φ`: the circles on which a map to the circle
  has the value `1 / 2`.
* `FurtherProofs.InstantonKnot.IsTwistedSurface I Q f g`: the surfaces.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

/-- The map `θ` to the circle has the regular value `1 / 2` on the circles `β k`.  Each of them
crosses the fibre of `φ k` over `-1`, which is a circle, in one point and none of the others. -/
structure IsCircleSystem {ι : Type*} (θ : B → FlatTorus 1) (β : ι → Circle → B)
    (φ : ι → B → Circle) : Prop where
  contMDiff : ContMDiff I (𝓡 1) ∞ θ
  contMDiff_circle (k : ι) : ContMDiff (𝓡 1) I ∞ (β k)
  contMDiff_turn (k : ι) : ContMDiff I (𝓡 1) ∞ (φ k)
  turn_circle (k : ι) (ζ : Circle) : φ k (β k ζ) = ζ
  turn_circle_of_ne {k l : ι} : k ≠ l → ∀ ζ, φ k (β l ζ) = 1
  disjoint_range : Pairwise fun k l => Disjoint (range (β k)) (range (β l))
  eq_half_iff (x : B) : θ x = FlatTorus.proj (.single 0 (1 / 2)) ↔ ∃ k, x ∈ range (β k)
  surjective_mfderiv (k : ι) (ζ : Circle) : Surjective (mfderiv I (𝓡 1) θ (β k ζ))
  isConnected (k : ι) : IsConnected {x | φ k x = -1}
  mfderiv_ne_zero {k : ι} {x : B} :
    φ k x = -1 → mfderiv I 𝓘(ℝ, ℂ) (fun x => (φ k x : ℂ)) x ≠ 0

/-- The closed surface `B` has the genus `g`.  The line `Q` over it has a section with one simple
zero, and the translations `f` of the torus turn along some handles. -/
structure IsTwistedSurface (Q : B → Matrix (Fin 2) (Fin 2) ℂ) (f : B → FlatTorus 2) (g : ℕ) :
    Prop where
  isOfType : Surface.IsOfType B g 0 0
  exists_circles : ∃ (s : B → Fin 2 → ℂ) (x₀ : B) (θ : B → FlatTorus 1) (n : ℕ)
    (β : Fin (n + 1) → Circle → B) (φ : Fin (n + 1) → B → Circle), IsSimpleZero I Q s x₀ ∧
      IsCircleSystem I θ β φ ∧ (∀ x, f x = secondCircle (θ x)) ∧ θ x₀ = 0 ∧ ∀ k, φ k x₀ = 1

end FurtherProofs.InstantonKnot

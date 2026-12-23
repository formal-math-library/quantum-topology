/-
Closed three-manifolds cut along a surface, with sutures round annuli of the two copies of it.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context

/-!
# Flipped annuli

The complement of a surface in a closed three-manifold has two copies of the surface as its edge,
one of either sign.  If some annuli of both copies change their sign, it has sutures.  The same
signs on the product of the surface and an interval give a side of another closed manifold, outside
of which a map to the circle turns.

## Main definitions

* `FurtherProofs.PropertyP.IsFlip`
* `FurtherProofs.PropertyP.IsCutPiece`
* `FurtherProofs.PropertyP.IsProductContext`
-/

noncomputable section

open Set Topology AlgebraicTopology Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S N : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The function `q` on a surface changes its sign along circles, and the part where it is not
positive has the Euler characteristic of annuli. -/
structure IsFlip (q : S → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ q
  mfderiv_ne_zero : ∀ s, q s = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0
  exists_eq_zero : ∃ s, q s = 0
  eulerCharacteristic_eq_zero : eulerCharacteristic {s | q s ≤ 0} = 0

/-- The piece is the complement of the collar `|arg E| < r` of the fibre of `E` over `1`, with the
sign `q` on the end where `E` comes to `1` and `-q'` on the end where it goes on from `1`. -/
structure IsCutPiece (P : Piece N) (E : N → ℂ) (J : S × ℝ → N) (r : ℝ) (q q' : S → ℝ) : Prop where
  height_eq : ∀ y, P.height y = Real.cos r - (E y).re
  sign_left : ∀ s, (0 < P.sign (J (s, -r)) ↔ 0 < q s) ∧ (P.sign (J (s, -r)) = 0 ↔ q s = 0)
  sign_right : ∀ s, (0 < P.sign (J (s, r)) ↔ q' s < 0) ∧ (P.sign (J (s, r)) = 0 ↔ q' s = 0)

/-- A context whose side is the product of a surface and an interval, with the sign `q` at the upper
end and `-q'` at the lower one. -/
structure IsProductContext (u : S × ℝ → N) (q q' : S → ℝ) (h : N → ℝ) (a b E : N → ℂ) : Prop
    extends IsContext h a b E where
  isOpenEmbedding : IsOpenEmbedding u
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u
  nonneg_iff : ∀ y, 0 ≤ h y ↔ ∃ s, ∃ t ∈ Icc (-1 : ℝ) 1, u (s, t) = y
  apply_eq : ∀ s t, |t| ≤ 1 / 2 → h (u (s, t)) = 1 ∧ E (u (s, t)) = -1
  sign_right : ∀ s, (0 < q s ↔ (E (u (s, 1))).im < 0) ∧ (q s = 0 ↔ (E (u (s, 1))).im = 0)
  sign_left : ∀ s, (0 < q' s ↔ 0 < (E (u (s, -1))).im) ∧ (q' s = 0 ↔ (E (u (s, -1))).im = 0)

end FurtherProofs.PropertyP

end

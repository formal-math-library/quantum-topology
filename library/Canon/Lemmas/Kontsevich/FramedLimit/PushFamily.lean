/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamily
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots

/-!
# The family of push-offs of a framed Morse knot

Let the framing of a Morse knot `K` be horizontal to first order at the critical points of the
height: at each of them the height component of the framing and its derivative vanish.  Then
the copies `K_u` of `K` moved by the distance `u` along the framing have, for small `u`, the same
critical parameters and the same critical levels as `K`.  So their edges are numbered in the same
way, and the chords between `K` and `K_u` are the pairs of two such numbers.

## Main definitions

* `Kontsevich.FramedLimit.IsPushFamily`: the knots `G u` are the copies `K_u`, with common critical
  parameters and levels, and a family of pictures presents them.
* `Kontsevich.FramedLimit.pushPicture`: the picture of `K_u`.
* `Kontsevich.FramedLimit.pushChords`: the chords between the edges of `K` and those of `K_u`.
-/

open Set

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {c : ℕ}

/-- The picture at the time `u` of the family `G` of knots with the critical parameters `s`, the
directions `up` and the inverses `ξ` of the height on the arcs. -/
abbrev pushPicture (G : ℝ → Knot3) (s : Fin (c + 1) → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) (u : ℝ) : Picture :=
  (arcFamily G (fun j _ => s j) up ξ).pic u

/-- The chords between the edges of the knot at the time `0` and the edges of the knot at the time
`u` of the family `G`. -/
def pushChords (G : ℝ → Knot3) (s : Fin (c + 1) → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) (u : ℝ) : ChordFamily (Fin c × Fin c) :=
  mixedChords (G 0) (G u) (pushPicture G s up ξ 0) (pushPicture G s up ξ u) s s

/-- The family `G` of knots consists, at the times `u` with `|u| < δ`, of the copies of the framed
knot `K` moved by `u` along the framing; all these copies have the critical parameters `s` and the
same critical levels, and the arcs between these parameters, with the directions `up` and the
inverses `ξ` of the height, present them. -/
structure IsPushFamily (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (G : ℝ → Knot3)
    (s : Fin (c + 1) → ℝ) (up : Fin c → Bool) (ξ : Fin c → ℝ → ℝ → ℝ) (δ : ℝ) : Prop where
  /-- There are times other than `0`. -/
  pos : 0 < δ
  /-- At the time `0` the knot is `K`. -/
  zero : G 0 = K.toLink
  /-- At the time `u` the knot is the copy of `K` at the distance `u`. -/
  apply_eq : ∀ u ∈ Ioo (-δ) δ, ∀ x, G u 0 x = K.shiftPoint u x
  /-- The copies do not meet the knot. -/
  disjoint : ∀ u ∈ Ioo (-δ) δ, u ≠ 0 → ∀ x y, G 0 0 x ≠ G u 0 y
  /-- The arcs between the parameters `s` are the edges of all the knots. -/
  isArcData : IsArcData G (fun j _ => s j) up ξ (Ioo (-δ) δ)
  /-- The family of pictures is that of a smooth family of Morse knots. -/
  isMorseLikeOn : (arcFamily G (fun j _ => s j) up ξ).IsMorseLikeOn (Ioo (-δ) δ)
  /-- The critical levels do not move. -/
  height_eq : ∀ u ∈ Ioo (-δ) δ, ∀ j, (G u).height 0 (s j) = K.toLink.height 0 (s j)
  /-- The framing is horizontal at the critical points. -/
  framing_eq_zero : ∀ j, K.framing 0 (s j) 2 = 0
  /-- The height component of the framing is critical at the critical points. -/
  deriv_framing_eq_zero : ∀ j, deriv (fun x => K.framing 0 x 2) (s j) = 0

end Kontsevich.FramedLimit

end

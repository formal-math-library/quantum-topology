import Canon.Lemmas.Manifold.TwistedIBundle

/-!
# The involution beneath the twisted interval bundle

The proofs use the involution `(ξ, t) ↦ (τ ξ, 1 - t)` of the product `S' × [0, 1]`, where `S'` is
the orientation double cover of the manifold `S` and `τ` exchanges its sheets.  The official notion
is the twisted interval bundle `Manifold.TwistedIBundle` with its quotient map from `S' × [0, 1]`.
Each determines the other: the involution exchanges the two points of every fibre of this map.

## Main results

* `Published2.Links.OrientationCover.eq_flip_iff`: the involution from the quotient map.
* `Published2.Links.OrientationCover.mk_eq_mk_iff_flip`: the quotient map from the involution.
-/

open Manifold Topology

namespace Published2.Links.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- **The involution from the twisted bundle.** The image of a pair under the involution is the
other pair with the same class in the twisted interval bundle. -/
theorem eq_flip_iff {a b : TwistedIBundle.Cover I S × unitInterval} :
    b = TwistedIBundle.flip a ↔ b ≠ a ∧ TwistedIBundle.mk a = TwistedIBundle.mk b := by
  rw [TwistedIBundle.mk_eq_mk_iff]
  refine ⟨fun h => ⟨?_, .inr h⟩, fun h => h.2.resolve_left h.1⟩
  rw [h]
  exact fun h' => TwistedIBundle.Cover.deck_ne a.1 (congrArg Prod.fst h')

/-- **The twisted bundle from the involution.** The twisted interval bundle is the space of orbits
of the involution. -/
theorem mk_eq_mk_iff_flip :
    IsQuotientMap (TwistedIBundle.mk : TwistedIBundle.Cover I S × unitInterval → _) ∧
      ∀ a b : TwistedIBundle.Cover I S × unitInterval,
        TwistedIBundle.mk a = TwistedIBundle.mk b ↔ b = a ∨ b = TwistedIBundle.flip a :=
  ⟨TwistedIBundle.isQuotientMap_mk, fun _ _ => TwistedIBundle.mk_eq_mk_iff⟩

end Published2.Links.OrientationCover

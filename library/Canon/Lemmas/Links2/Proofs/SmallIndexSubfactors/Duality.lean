/-
Duality of the vertices of the principal graphs.
-/
import Canon.Lemmas.Links2.LambdaLattice.Duality
import Canon.Lemmas.SmallIndexSubfactors.Duality.Matching

/-!
# Duality of the vertices of the principal graphs

The proofs obtain the duality of the vertices of the two principal graphs of a λ-lattice from the
rotation by half a turn. It is the official duality of projections.

## Main results

* `Published2.Links.SmallIndexSubfactors.evenDual_eq_iff`: duality at even depths.
* `Published2.Links.SmallIndexSubfactors.oddDual_eq_iff`: duality at odd depths.
* `Published2.Links.SmallIndexSubfactors.depthMatching_left_eq_iff`,
  `Published2.Links.SmallIndexSubfactors.depthMatching_across_eq_iff`: the matching of all depths.
-/

open LambdaLattice SmallIndexSubfactors

namespace Published2.Links.SmallIndexSubfactors

open Published2.LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **Duality at even depths.** A vertex of even depth is the dual of another exactly when their
projections are dual. -/
theorem evenDual_eq_iff (hL : L.IsStandard) {k : ℕ} (hk : Even k)
    (v w : {v : L.PrincipalVertex // v.1 = k}) (p : L.alg 0 k) (q : L.alg (k % 2) (k % 2 + k))
    (hp : (p : 𝔄) = v.1.2.out.1) (hq : (q : 𝔄) = w.1.2.out.1) :
    evenDual L hL hk v = w ↔ AreDualProjections L hL p q := by
  have hv := L.isMinimalProjection_out v.1 v.2
  have hw := L.isMinimalProjection_out w.1 w.2
  rw [areDualProjections_iff, hp, hq, and_iff_right hv.1.2.1, Nat.even_iff.1 hk, Nat.zero_add]
  exact ⟨fun h => h ▸ projectionEquiv_evenDual hL hk v, fun h => vertexClass_eq h⟩

/-- **Duality at odd depths.** A vertex of odd depth of the dual graph is the dual of one of the
principal graph exactly when their projections are dual. -/
theorem oddDual_eq_iff (hL : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.PrincipalVertex // v.1 = k}) (w : {w : L.dual.PrincipalVertex // w.1 = k})
    (p : L.alg 0 k) (q : L.alg (k % 2) (k % 2 + k))
    (hp : (p : 𝔄) = v.1.2.out.1) (hq : (q : 𝔄) = (w.1.2.out.1 : L.dualCarrier)) :
    oddDual L hL hk v = w ↔ AreDualProjections L hL p q := by
  have hv := L.isMinimalProjection_out v.1 v.2
  rw [areDualProjections_iff, hp, hq, and_iff_right hv.1.2.1, Nat.odd_iff.1 hk, Nat.add_comm 1 k,
    show rotation L k v.1.2.out.1 = (oddRotation L hk v.1.2.out.1 : L.dualCarrier) from rfl,
    projectionEquiv_coe_iff]
  exact ⟨fun h => h ▸ projectionEquiv_oddDualMap hL hk v,
    fun h => (vertexClass_eq h : oddDualMap L hL hk v = w)⟩

/-- **The matching of the depths.** At an even depth the matching of the proofs takes the dual. The
involutions of the dual graph are those of the dual lattice. -/
theorem depthMatching_left_eq_iff (hL : L.IsStandard) {k : ℕ} (hk : Even k)
    (v w : {v : L.PrincipalVertex // v.1 = k}) (p : L.alg 0 k) (q : L.alg (k % 2) (k % 2 + k))
    (hp : (p : 𝔄) = v.1.2.out.1) (hq : (q : 𝔄) = w.1.2.out.1) :
    (depthMatching L hL).left k v = w ↔ AreDualProjections L hL p q := by
  rw [← evenDual_eq_iff hL hk v w p q hp hq, ← depthDual_of_even hL hk]
  rfl

/-- **The matching of the odd depths.** At an odd depth the matching of the proofs pairs a vertex
with the one of the dual graph whose projection is dual. -/
theorem depthMatching_across_eq_iff (hL : L.IsStandard) {k : ℕ} (hk : Odd k)
    (v : {v : L.PrincipalVertex // v.1 = k}) (w : {w : L.dual.PrincipalVertex // w.1 = k})
    (p : L.alg 0 k) (q : L.alg (k % 2) (k % 2 + k))
    (hp : (p : 𝔄) = v.1.2.out.1) (hq : (q : 𝔄) = (w.1.2.out.1 : L.dualCarrier)) :
    (depthMatching L hL).across k hk v = w ↔ AreDualProjections L hL p q :=
  oddDual_eq_iff hL hk v w p q hp hq

end Published2.Links.SmallIndexSubfactors

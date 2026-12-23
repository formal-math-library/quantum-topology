/-
Uniqueness of the HOMFLY-PT polynomial on planar codes.
-/
import Canon.LinkPoly.Homfly
import Canon.Lemmas.LinkPoly.SkeinVanishing
import Canon.Lemmas.LinkPoly.HomflyMove

/-!
# Uniqueness of the HOMFLY-PT polynomial

The relations of the HOMFLY-PT polynomial (`LinkPoly.IsHomflyPT`) determine a function on the
oriented planar codes other than the empty one, as soon as the parameter `z` is regular: two
functions that satisfy them for the same parameters agree on every such code.  Their difference
is invariant, satisfies the skein relation and vanishes on the round circle, so it vanishes by
`LinkPoly.eq_zero_of_isPlanar_of_skein`.

## Main results

* `LinkPoly.IsHomflyPT.eq_of_isPlanar`: uniqueness on the planar codes other than the empty one.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- **Uniqueness of the HOMFLY-PT polynomial.**  Two functions on oriented diagrams with the
properties of the HOMFLY-PT polynomial, for the same parameters `a` and `z` with `z` regular,
take the same value on every planar diagram other than the empty one. -/
theorem IsHomflyPT.eq_of_isPlanar {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {P P' : (Σ D : PD, D.Orientation) → R} (h : IsHomflyPT a z P) (h' : IsHomflyPT a z P')
    (D : PD) (o : D.Orientation) (hD : D.IsPlanar) (hne : 0 < D.numCrossings + D.loops) :
    P ⟨D, o⟩ = P' ⟨D, o⟩ := by
  refine sub_eq_zero.mp (eq_zero_of_isPlanar_of_skein hz (a := a) (Q := fun X => P X - P' X)
    (fun X Y _ _ hm => ?_) (fun X h0 hl => ?_) (fun Dp Dm D0 _ ht => ?_) D o hD hne)
  · rw [h.eq_of_step hm, h'.eq_of_step hm]
  · rw [h.unknot X h0 hl, h'.unknot X h0 hl, sub_self]
  · linear_combination h.skein Dp Dm D0 Fact.out ht - h'.skein Dp Dm D0 Fact.out ht

end LinkPoly

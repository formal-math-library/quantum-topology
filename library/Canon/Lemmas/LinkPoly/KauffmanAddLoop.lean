/-
Kauffman's invariant of regular isotopy, with its value on a diagram with one more circle.
-/
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.Diagram.MoveForms

/-!
# Kauffman's invariant of regular isotopy and added circles

The invariant of regular isotopy constructed in `LinkPoly.exists_isKauffmanLambda` is the function
`LinkPoly.KauffmanDescent.value (-1) a z δ`.  This file records, together with its defining
properties, that it is multiplied by `δ` when a circle without crossings is added to a planar
diagram that is not empty.

## Main statements

* `Skein.KauffmanSphere.isKauffmanLambda_value`: the computed values form an invariant of regular
  isotopy of Kauffman's type.
* `Skein.KauffmanSphere.exists_isKauffmanLambda_addLoop`: such an invariant exists which is
  multiplied by `δ` when a circle is added to a nonempty planar diagram.
-/

open Diagram LinkPoly LinkPoly.KauffmanDescent

namespace Skein

namespace KauffmanSphere

/-- For a unit `a` and elements `z`, `δ` of a commutative ring with `z (δ + 1) = a + a⁻¹`, the
values `LinkPoly.KauffmanDescent.value (-1) a z δ` of the planar codes form Kauffman's invariant
of regular isotopy. -/
theorem isKauffmanLambda_value {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R)) :
    IsKauffmanLambda a z (value (-1) a z δ) := by
  have hκ : (-1 : R) * (-1) = 1 := by ring
  have hz : z * (δ - (-1)) = (a : R) - (-1) * ((a⁻¹ : Rˣ) : R) := by
    linear_combination h
  have hG := fun n => good hκ hz (a := a) n
  refine IsKauffmanLambda.of_planarForm ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro D D' hD hD' (hiso | h2 | ht | ht)
    · exact (hG _).iso D D' hD le_rfl hiso
    · rcases h2.addsBigon with hb | hb
      · exact ((hG _).bigon D D' hD hD' le_rfl hb).symm
      · exact (hG _).bigon D' D hD' hD le_rfl hb
    · exact (hG _).triangle D D' hD le_rfl ht
    · exact ((hG _).triangle D' D hD' le_rfl ht).symm
  · intro D h0 h1
    rw [value_of_numCrossings_eq_zero _ a z δ h0,
      PD.numComponents_of_numCrossings_eq_zero D h0, h1, pow_zero]
  · intro D D' hD hD' hc
    exact (hG _).curl true D D' hD hD' le_rfl hc
  · intro D D' hD hD' hc
    exact (hG _).curl false D D' hD hD' le_rfl hc
  · rintro Dp Dm D0 Di hp - - - ⟨c, rfl, rfl, rfl⟩
    have e : value (-1) a z δ Dp = -1 * value (-1) a z δ (Dp.crossingChange c) +
        z * (value (-1) a z δ (Dp.resolve c false) - -1 * value (-1) a z δ (Dp.resolve c true)) :=
      (hG _).skein hκ exists_isStacking _ Dp hp rfl le_rfl c
    rw [e]
    ring

/-- A Kauffman invariant of regular isotopy which is multiplied by `δ` when a circle without
crossings is added to a planar diagram that is not empty: for a unit `a` and elements `z`, `δ` of
a commutative ring with `z (δ + 1) = a + a⁻¹`, the function
`LinkPoly.KauffmanDescent.value (-1) a z δ` is one. -/
theorem exists_isKauffmanLambda_addLoop {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R)) :
    ∃ Λ : PD → R, IsKauffmanLambda a z Λ ∧
      ∀ D : PD, D.IsPlanar → 0 < D.numCrossings + D.loops → Λ D.addLoop = δ * Λ D := by
  have hκ : (-1 : R) * (-1) = 1 := by ring
  have hz : z * (δ - (-1)) = (a : R) - (-1) * ((a⁻¹ : Rˣ) : R) := by
    linear_combination h
  refine ⟨value (-1) a z δ, isKauffmanLambda_value a z δ h, fun D hD hne => ?_⟩
  have hpos : 0 < D.numComponentsB := by
    rcases Nat.eq_zero_or_pos D.numComponentsB with h0 | h0
    · have h1 := (PD.numComponents_eq_zero_iff D).1 h0
      omega
    · exact h0
  exact (good hκ hz (a := a) D.numCrossings).loop D hD le_rfl hpos

end KauffmanSphere

end Skein

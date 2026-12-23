/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FockGoncharov.CanonicalA
import Canon.Lemmas.FockGoncharov.Lamination.Coordinates

/-!
# The integral tropical points of the `A`-space are laminations by weighted curves

Fock and Goncharov call the points of the `A`-space with values in the tropical integers
laminations. Such a point is given by an integer on every edge of a trivalent graph
(`FockGoncharov.ATropicalPoint`). Here it is shown that these points are the laminations by weighted
curves: the finite collections of disjoint simple closed curves with integral weights, up to the
equivalences of Definition 12.1, whose coordinates are integers. The coordinate of an edge is half
the total weight of the curves that cross the edge of the triangulation.

## Main definitions

* `FockGoncharov.ALamination.IsIntegral`: laminations with integral weights and coordinates.

## Main statements

* `FockGoncharov.ATropicalPoint.existsUnique_equiv_aLamination`: the integral tropical points are
  the laminations with integral weights and coordinates.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E}

variable (lam) in
/-- A lamination is *integral* for the ideal triangulation `lam` when it is given by curves with
integral weights and its coordinates at the edges are integers. -/
def ALamination.IsIntegral (ℓ : ALamination S) : Prop :=
  (∃ L : WeightedCurves S, .mk L = ℓ ∧ ∀ i, ∃ z : ℤ, L.weight i = z) ∧
    ∀ L : WeightedCurves S, L.IsTaut lam → .mk L = ℓ → ∀ e, ∃ z : ℤ, L.coord lam e = z

open ALamination in
/-- **The integral tropical points of the `A`-space are the laminations by weighted curves.** There
is exactly one bijection from these points to the integral laminations for which the coordinate of a
point at an edge is half the total weight of the curves that cross this edge, in any taut collection
of curves of the lamination. -/
theorem ATropicalPoint.existsUnique_equiv_aLamination [BoundarylessManifold (𝓡∂ 2) S]
    [ConnectedSpace S] {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) [Fintype E]
    [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    ∃! Φ : ATropicalPoint Γ ≃ {ℓ : ALamination S // ℓ.IsIntegral lam},
      ∀ (l : ATropicalPoint Γ) (L : WeightedCurves S), L.IsTaut lam → .mk L = (Φ l).1 →
        ∀ e, L.coord lam e = l.coord e := by
  -- the taut collection with given coordinates
  choose L₀ L h₀ hL ht hc using exists_coord_eq_int (S := S) h
  have hint (a : E → ℤ) : (ALamination.mk (L a)).IsIntegral lam :=
    ⟨⟨L₀ a, hL a, h₀ a⟩, fun L' ht' he e =>
      ⟨a e, (congrFun (coord_eq_of_mk_eq h ht' (ht a) he) e).trans (hc a e)⟩⟩
  let f (l : ATropicalPoint Γ) : {ℓ : ALamination S // ℓ.IsIntegral lam} :=
    ⟨.mk (L l.coord), hint _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro l l' hl
      have he := coord_eq_of_mk_eq h (ht _) (ht _) (congrArg Subtype.val hl)
      have hcc : l.coord = l'.coord := funext fun e => by
        exact_mod_cast (hc _ e).symm.trans ((congrFun he e).trans (hc _ e))
      obtain ⟨a, c, hac⟩ := l
      obtain ⟨a', c', hac'⟩ := l'
      obtain rfl : a = a' := hcc
      obtain rfl : c = c' := funext fun w => (hac w).trans (hac' w).symm
      rfl
    · rintro ⟨ℓ, hℓ⟩
      obtain ⟨M, rfl⟩ := Quot.exists_rep ℓ
      obtain ⟨M', ht', he⟩ := exists_isTaut h M
      choose a ha using hℓ.2 M' ht' he.symm
      refine ⟨.ofCoord a, Subtype.ext ((mk_eq_mk_of_coord_eq h (ht a) ht' ?_).trans he.symm)⟩
      exact funext fun e => (hc a e).trans (ha e).symm
  refine ⟨Equiv.ofBijective f hf, fun l L' ht' he e => ?_, fun Φ hΦ => Equiv.ext fun l => ?_⟩
  · exact (congrFun (coord_eq_of_mk_eq h ht' (ht _) he) e).trans (hc _ e)
  · obtain ⟨M, hM⟩ := Quot.exists_rep (Φ l).1
    obtain ⟨M', ht', he⟩ := exists_isTaut h M
    have he' : ALamination.mk M' = (Φ l).1 := he.symm.trans hM
    refine Subtype.ext (he'.symm.trans (mk_eq_mk_of_coord_eq h ht' (ht _) (funext fun e => ?_)))
    exact (hΦ l M' ht' he' e).trans (hc _ e).symm

end FockGoncharov

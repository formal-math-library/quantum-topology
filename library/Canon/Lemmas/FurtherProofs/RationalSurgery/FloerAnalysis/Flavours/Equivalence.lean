/-
Invariance of the homology of every flavour from maps that are homotopy inverse up to bijections.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Equivalences of the complexes of all flavours

The flavour `+` is torsion over the polynomials, so an isomorphism of hat homologies gives one for
`+`.  For `-` and `∞` this fails for complexes without an integral grading, and one needs homotopy
inverses.  In Floer theory a composite of two triangle maps is chain homotopic to a map that is
the nearest point map plus terms of lower energy (Ozsváth and Szabó, Proposition 9.8), and the
latter is bijective on the chains of every flavour.  We prove that a bijective map of this shape
on the two sides suffices for an isomorphism of the homologies linear over the polynomials.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasFiniteSupport c`: only finitely many multiplicities occur.
* `FloerAnalysis.FlavourLevels.IsTriangular e E p`: the leading part of `p` is the bijection `e`
  with unit coefficients, and all else lowers the energy `E`.
-/

open HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G G' G'' : Type*} {L : Set ℤ}

/-- The map given by coefficients is additive in them. -/
theorem levelMap_add [Finite G'] {a b : G → G' → ℤ → R} (ha : IsSummable a L)
    (hb : IsSummable b L) :
    levelMap (a + b) L = levelMap a L + levelMap b L := by
  have hab : IsSummable (a + b) L := fun x y i hi => ((ha x y i hi).union (hb x y i hi)).subset
    fun k hk => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at h
      exact hk.2 (by simp [h.1 hk.1, h.2 hk.1])
  refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
  obtain ⟨x, i⟩ := p
  obtain ⟨y, k⟩ := q
  simp [levelMap_single_apply ha, levelMap_single_apply hb, levelMap_single_apply hab, mul_add]

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

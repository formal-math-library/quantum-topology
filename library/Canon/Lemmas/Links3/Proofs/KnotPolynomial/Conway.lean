import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Diagram.SkeinTriple
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness

/-!
# The relations of the Conway and HOMFLY-PT polynomials

The proofs impose the relations of the Conway and of the HOMFLY-PT polynomial on functions of the
types of links with components; the official `LinkPoly.IsHomflyPT a z` imposes them on functions of
oriented diagrams.  A function of link types satisfies the former exactly when its values on the
diagrams of the links satisfy the latter, with `a = v⁻¹`; for the Conway polynomial `a = 1` and `z`
is the variable.

## Main results

* `Published3.Links.Conway.isConwayInvariant_iff`: the relations of the Conway polynomial agree.
* `Published3.Links.Conway.isHomflyInvariant_iff`: those of the HOMFLY-PT polynomial agree.
-/

open Diagram Diagram.PD

namespace Published3.Links.Conway

variable {R : Type*}

/-- The function `F` of oriented diagrams takes on each diagram of a link with components the value
of the function `P` of link types on the link. -/
def IsValueOnDiagrams (P : Canon.NonemptyLinkType → R) (F : (Σ D : PD, D.Orientation) → R) : Prop :=
  ∀ (X : Σ D : PD, D.Orientation) (L : Canon.Link) (h : L.numComponents ≠ 0),
    (X.1.toLinkDiagram X.2).Represents L → F X = P (.of L h)

/-- Every link has an official diagram. -/
theorem exists_represents (L : Canon.Link) :
    ∃ X : Σ D : PD, D.Orientation, (X.1.toLinkDiagram X.2).Represents L := by
  obtain ⟨D, hD⟩ := L.exists_represents
  obtain ⟨P, o, h⟩ := exists_toLinkDiagram_isIso_of_represents hD
  exact ⟨⟨P, o⟩, hD.of_isIso h.symm⟩

variable [CommRing R] {v : Rˣ} {z : R} {F : (Σ D : PD, D.Orientation) → R}

/-- A function with the official relations takes one value on all diagrams of a link. -/
theorem eq_of_represents {a : Rˣ} (hF : LinkPoly.IsHomflyPT a z F) {L : Canon.Link}
    {X Y : Σ D : PD, D.Orientation} (hX : (X.1.toLinkDiagram X.2).Represents L)
    (hY : (Y.1.toLinkDiagram Y.2).Represents L) : F X = F Y := by
  rw [← Knot.Link.toPeriodOne_ofPeriodOne L] at hX hY
  exact hF.eq_of_planarChain
    ((isDiagramOf_iff_represents.2 hX).planarChain (isDiagramOf_iff_represents.2 hY))

/-- A function with the official relations is the value on diagrams of a function of link types. -/
theorem exists_isValueOnDiagrams {a : Rˣ} (hF : LinkPoly.IsHomflyPT a z F) :
    ∃ P : Canon.NonemptyLinkType → R, IsValueOnDiagrams P F := by
  choose X hX using fun T : Canon.NonemptyLinkType => exists_represents T.1.out
  refine ⟨fun T => F (X T), fun Y L h hY => eq_of_represents hF hY ?_⟩
  exact (Canon.LinkDiagram.represents_iff_of_isIsotopic
    (Quotient.exact (Quotient.out_eq (Canon.NonemptyLinkType.of L h).1))).1 (hX _)

/-- If a function of link types has its values on diagrams from a function with the official
relations, it satisfies the relations of the HOMFLY-PT polynomial on links. -/
theorem isHomflyInvariant_of_isHomflyPT (hF : LinkPoly.IsHomflyPT v⁻¹ z F)
    {P : Canon.NonemptyLinkType → R} (hP : IsValueOnDiagrams P F) :
    Canon.IsHomflyInvariant v z P where
  unknot L h hL := by
    have hc := Canon.represents_circles_of_isUnknot hL
    obtain ⟨Q, o, hi⟩ := exists_toLinkDiagram_isIso_of_represents hc
    rw [← hP ⟨Q, o⟩ L h (hc.of_isIso hi.symm)]
    obtain ⟨hl, e, -⟩ := hi
    exact hF.unknot _ (Fin.equiv_iff_eq.1 ⟨e⟩) hl
  skein Lp Lm L₀ hp hm h₀ := by
    rintro ⟨Dp, Dm, D₀, ht, rp, rm, r₀⟩
    have hX := toLinkDiagram_ofUnoriented Dp rp.isPlanar
    rw [← hX] at ht rp
    obtain ⟨Y, Z, hXYZ, hY, hZ⟩ := (SkeinTriple.isSkeinTriple_toLinkDiagram_iff (X := ⟨_, _⟩)).1 ht
    have h := hF.skein _ _ _ Fact.out hXYZ
    rw [hP _ Lp hp rp, hP _ Lm hm (rm.of_isIso hY), hP _ L₀ h₀ (r₀.of_isIso hZ), inv_inv] at h
    exact h

/-- **The relations of the HOMFLY-PT polynomial agree.**  If `z` is not a zero divisor, a function
of link types satisfies them on links exactly when its values on diagrams are those of a function
with the official relations. -/
theorem isHomflyInvariant_iff (hz : IsLeftRegular z) (P : Canon.NonemptyLinkType → R) :
    Canon.IsHomflyInvariant v z P ↔
      ∃ F, LinkPoly.IsHomflyPT v⁻¹ z F ∧ IsValueOnDiagrams P F := by
  refine ⟨fun h => ?_, fun ⟨F, hF, hP⟩ => isHomflyInvariant_of_isHomflyPT hF hP⟩
  have h1 : (Canon.Link.unlink 1).numComponents ≠ 0 := one_ne_zero
  have h2 : (Canon.Link.unlink 2).numComponents ≠ 0 := two_ne_zero
  have hδ := h.skein _ _ _ h1 h1 h2 (Canon.Link.isSkeinTriple_unlink 0)
  rw [h.unknot _ h1 (Canon.Link.isIsotopicUnoriented_refl _), mul_one, mul_one] at hδ
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT v⁻¹ z _ (hδ.symm.trans (by rw [inv_inv]))
  obtain ⟨P', hP'⟩ := exists_isValueOnDiagrams hF
  obtain rfl := h.unique hz (isHomflyInvariant_of_isHomflyPT hF hP')
  exact ⟨F, hF, hP'⟩

/-- **The relations of the Conway polynomial agree.**  A function of link types with values in
`ℤ[z]` satisfies them on links exactly when its values on diagrams are those of a function with the
official relations for `a = 1` and the variable `z`. -/
theorem isConwayInvariant_iff (C : Canon.NonemptyLinkType → Polynomial ℤ) :
    Canon.IsConwayInvariant C ↔
      ∃ F, LinkPoly.IsHomflyPT 1 Polynomial.X F ∧ IsValueOnDiagrams C F := by
  have h : Canon.IsConwayInvariant C ↔ Canon.IsHomflyInvariant 1 Polynomial.X C :=
    ⟨fun h => ⟨h.unknot, fun _ _ _ hp hm h₀ ht => by simpa using h.skein _ _ _ hp hm h₀ ht⟩,
      fun h => ⟨h.unknot, fun _ _ _ hp hm h₀ ht => by simpa using h.skein _ _ _ hp hm h₀ ht⟩⟩
  rw [h, isHomflyInvariant_iff (IsRegular.of_ne_zero Polynomial.X_ne_zero).left, inv_one]

end Published3.Links.Conway

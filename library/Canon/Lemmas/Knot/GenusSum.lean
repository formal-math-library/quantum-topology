/-
The genus of a connected sum of knots of Euclidean three-space.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertTwoSided
import Canon.Lemmas.Knot.SpanSum.Basic
import Canon.Lemmas.Knot.SpanSplit
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Surface.TypeGenus

/-!
# The genus of a connected sum of knots of `ℝ³`

The genus of a knot of `ℝ³` is half the least rank of the group of classes of maps to the circle
of a two-sided spanning surface: a Seifert surface of least genus `g` is two-sided
(`Knot.IsSeifertSurface.exists_isOrientedSpan`) of rank `2 g`, and every two-sided spanning
surface is a Seifert surface whose rank is twice its genus
(`Knot.IsOrientedSpan.exists_isOfType`).  With this, the two inequalities between the genus of a
connected sum and the sum of the genera are statements about ranks of spanning surfaces:

* spanning surfaces of the summands are glued along an arc to a spanning surface of a sum, and
  the ranks add up (`Knot.exists_isSumPosition_isOrientedSpan`);
* a spanning surface of a sum is cut, after compressions, by a plane that separates the
  summands into spanning surfaces of the summands, and the rank does not go up
  (`Knot.IsSumPosition.exists_isSpanning_split`).

## Main statements

* `Knot.exists_isOrientedSpan_finrank_eq`: a two-sided spanning surface of rank twice the genus.
* `Knot.genus_le_add_of_isConnectedSum`, `Knot.add_genus_le_of_isConnectedSum`: the two
  inequalities.
* `Knot.genus_eq_add_of_isConnectedSum`: the genus of a connected sum of two knots of `ℝ³` is
  the sum of their genera.
-/

open scoped Manifold ContDiff
open Set Module

namespace Knot

variable {K K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- Every knot of `ℝ³` has a two-sided spanning surface whose group of classes of maps to the
circle has rank twice the genus of the knot. -/
theorem exists_isOrientedSpan_finrank_eq (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F ν, IsOrientedSpan K F ν ∧ finrank ℤ (Bruschlinsky.H1 F) = 2 * genus K := by
  obtain ⟨F₀, hF₀⟩ := exists_isSeifertSurface K
  obtain ⟨F, hF, tF⟩ := exists_isSeifertSurface_genus hF₀
  obtain ⟨ν, hν⟩ := hF.exists_isOrientedSpan
  obtain ⟨g, hg, -, hr⟩ := hν.exists_isOfType
  have : genus K = g := tF.genus_unique hg
  exact ⟨F, ν, hν, by rw [hr, this]⟩

/-- The genus of a connected sum of two knots of `ℝ³` is at most the sum of their genera. -/
theorem genus_le_add_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) :
    genus K ≤ genus K₁ + genus K₂ := by
  obtain ⟨F₁, ν₁, h₁, r₁⟩ := exists_isOrientedSpan_finrank_eq K₁
  obtain ⟨F₂, ν₂, h₂, r₂⟩ := exists_isOrientedSpan_finrank_eq K₂
  obtain ⟨k₁, k₂, k, F, ν, i₁, i₂, hs, hF, hr⟩ := exists_isSumPosition_isOrientedSpan h₁ h₂
  have hk : IsConnectedSum K₁ K₂ k := ⟨k₁, k₂, k, i₁, i₂, Link.IsotopicB.refl k, hs⟩
  have hiso : K.IsotopicB k := h.isotopic hk
  have h2 := hF.two_mul_genus_le
  rw [genus_eq_of_isotopic hiso]
  omega

/-- A two-sided spanning surface of a knot in sum position splits into two-sided spanning
surfaces of the two summands whose ranks add up to at most its rank. -/
theorem IsSumPosition.exists_isOrientedSpan_split
    {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (hF : IsOrientedSpan k F ν) :
    ∃ (F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν₁ ν₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOrientedSpan k₁ F₁ ν₁ ∧ IsOrientedSpan k₂ F₂ ν₂ ∧
        finrank ℤ (Bruschlinsky.H1 F₁) + finrank ℤ (Bruschlinsky.H1 F₂) ≤
          finrank ℤ (Bruschlinsky.H1 F) := by
  have := hF.finite_H1
  obtain ⟨F₁, F₂, h₁, h₂, -, -, hr⟩ := h.exists_isSpanning_split hF.isSpanning
  obtain ⟨ν₁, hν₁⟩ := h₁.twoSided
  obtain ⟨ν₂, hν₂⟩ := h₂.twoSided
  exact ⟨F₁, F₂, ν₁, ν₂, h₁.isOrientedSpan hν₁, h₂.isOrientedSpan hν₂, hr⟩

/-- The sum of the genera of two knots of `ℝ³` is at most the genus of a connected sum of
them. -/
theorem add_genus_le_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) :
    genus K₁ + genus K₂ ≤ genus K := by
  obtain ⟨k₁, k₂, k, i₁, i₂, i, hs⟩ := h
  obtain ⟨F, ν, hF, r⟩ := exists_isOrientedSpan_finrank_eq k
  obtain ⟨F₁, F₂, ν₁, ν₂, h₁, h₂, hr⟩ := hs.exists_isOrientedSpan_split hF
  have a₁ := h₁.two_mul_genus_le
  have a₂ := h₂.two_mul_genus_le
  rw [← genus_eq_of_isotopic i₁, ← genus_eq_of_isotopic i₂, ← genus_eq_of_isotopic i]
  omega

/-- **Additivity of the genus in `ℝ³`.**  The genus of a connected sum of two knots of `ℝ³` is
the sum of their genera. -/
theorem genus_eq_add_of_isConnectedSum (h : IsConnectedSum K₁ K₂ K) :
    genus K = genus K₁ + genus K₂ :=
  le_antisymm (genus_le_add_of_isConnectedSum h) (add_genus_le_of_isConnectedSum h)

end Knot

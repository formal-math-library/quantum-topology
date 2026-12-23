/-
Instanton knot homology and fibred knots from the laws of instanton homology.
-/
import Canon.Knot.Fibred
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rows.Genus

/-!
# Fibred knots from the laws of instanton homology

The highest summand of instanton knot homology that is not zero lies in the degree of the genus.  So
a knot is fibred if and only if the highest summand is a line as soon as this holds for the summand
in the degree of the genus, on one closure.

## Main results

* `InstantonKnot.isFibred_iff_of_laws`
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The highest summand that is not zero is a line if and only if some summand is a line with no
higher summands. -/
theorem finrank_eq_one_iff_exists {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : ℤ → Submodule ℂ V} {g : ℤ} (h : S g ≠ ⊥) (h' : ∀ i, g < i → S i = ⊥) :
    finrank ℂ ↥(S g) = 1 ↔ ∃ d : ℤ, finrank ℂ ↥(S d) = 1 ∧ ∀ i : ℤ, d < i → S i = ⊥ := by
  refine ⟨fun hg => ⟨g, hg, h'⟩, fun ⟨d, hd, hd'⟩ => ?_⟩
  rcases lt_trichotomy d g with hdg | rfl | hdg
  · exact absurd (hd' _ hdg) h
  · exact hd
  · rw [h' d hdg, finrank_bot] at hd
    exact absurd hd zero_ne_one

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Fibred knots** are those whose highest summand of instanton knot homology is a line, if the
closures of the knot have the same summands, the summands span, and on one closure the bundle is odd
on a capped Seifert surface of least genus and the summand in the degree of the genus is not zero
and detects fibred knots. -/
theorem isFibred_iff_of_laws (L : Laws)
    (hI : ∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    (hspan : ∀ D : KnotData K,
      D.knotHomology ≤ ⨆ i, D.khi i)
    {D₀ : KnotData K}
    (h₀ : IsOddSurface D₀.curve D₀.geometry.cappedDual (Knot.genus K + 1))
    (hne : D₀.khi (Knot.genus K) ≠ ⊥)
    (hfib : Knot.IsFibred K ↔ finrank ℂ ↥(D₀.khi (Knot.genus K)) = 1) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧
          (⨆ i, D.khi i) = D.knotHomology ∧
          iSupIndep D.khi ∧ (Knot.IsFibred K ↔
            ∃ d : ℤ, finrank ℂ ↥(D.khi d) = 1 ∧ ∀ i : ℤ, d < i → D.khi i = ⊥) := by
  have h := khi_genus_of_laws L hI hspan h₀ hne
  exact ⟨h.1, hI, fun D => ⟨(h.2 D).1, (h.2 D).2.1, (h.2 D).2.2.1,
    hfib.trans ((Eq.congr_left (hI D D₀ _).some.finrank_eq).symm.trans
      (finrank_eq_one_iff_exists (h.2 D).2.2.2.1 fun i hi => (h.2 D).2.2.2.2 i (.inl hi)))⟩⟩

end FurtherProofs.InstantonKnot

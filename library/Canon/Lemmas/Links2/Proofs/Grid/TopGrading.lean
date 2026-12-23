/-
The top total Alexander grading of grid homology, in the proofs and officially.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TopGrading
import Canon.Published2.GridHomology.TopGrading

/-!
# The top total Alexander grading

The proofs call an integer `g` the top of grid homology when the homology is zero in all total
Alexander gradings above `g` and not zero in some bidegree of total grading `g`.  Officially `g` is
the greatest total grading in which the homology is not zero.

## Main results

* `Published2.Links.GridTopGrading.isTopTotalGrading_iff`: the two notions agree.
-/

namespace Published2.Links.GridTopGrading

/-- An integer is the top total Alexander grading of grid homology in the sense of the proofs
exactly when it is the official top total Alexander grading, for every diagram, ring of
coefficients, system of signs and set of variables that are set to zero. -/
theorem isTopTotalGrading_iff {n : ℕ} (G : Grid.Diagram n) (k : Type*) [CommRing k]
    (S : Grid.EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (g : ℤ) :
    G.IsTopTotalGrading k S Z g ↔ GridHomology.IsTopTotalGrading G k S Z g := by
  constructor
  · rintro ⟨h, d, s, hs, hn⟩
    refine ⟨⟨d, s, hs, hn⟩, ?_⟩
    rintro _ ⟨d', s', rfl, hn'⟩
    exact not_lt.1 fun hlt => not_subsingleton_iff_nontrivial.2 hn' (h d' s' hlt)
  · rintro ⟨⟨d, s, hs, hn⟩, h⟩
    refine ⟨fun d' s' hlt => not_nontrivial_iff_subsingleton.1 fun hn' => ?_, d, s, hs, hn⟩
    exact hlt.not_ge (h ⟨d', s', rfl, hn'⟩)

end Published2.Links.GridTopGrading

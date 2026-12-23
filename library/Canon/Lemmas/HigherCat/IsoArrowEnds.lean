import Canon.HigherCat.DualizableObject
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Ends of isomorphic arrows

The unit and the counit of a duality are given up to isomorphism of arrows
(`HigherCat.IsTwoDualizableObject.IsIsoArrow`), so their ends are given up to invertible arrows.

## Main statements

* `HigherCat.IsTwoDualizableObject.IsIsoArrow.exists_isIso_ends`: isomorphic arrows have
  isomorphic sources and isomorphic targets.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Isomorphic arrows have isomorphic sources and isomorphic targets. -/
theorem IsTwoDualizableObject.IsIsoArrow.exists_isIso_ends {X : SimplicialObject SSet.{u}}
    {a b : HoArrow X} (h : IsTwoDualizableObject.IsIsoArrow a b) :
    (∃ p : HoArrow X, p.IsIso ∧ p.src = a.src ∧ p.tgt = b.src) ∧
      ∃ q : HoArrow X, q.IsIso ∧ q.src = a.tgt ∧ q.tgt = b.tgt := by
  obtain ⟨p, q, c, hp, hq, h1, h2⟩ := h
  obtain ⟨e1, e2, e3⟩ := h1.endpoints
  obtain ⟨f1, f2, f3⟩ := h2.endpoints
  exact ⟨⟨p, hp, f2.symm.trans e2, f1⟩, q, hq, e1.symm, e3.symm.trans f3⟩

end HigherCat

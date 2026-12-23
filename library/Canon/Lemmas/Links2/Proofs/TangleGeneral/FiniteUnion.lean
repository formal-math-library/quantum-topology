/-
The union of finitely many framed tangles, as the official disjoint union.
-/
import Canon.Lemmas.TangleGeneral.FiniteUnion
import Canon.Published2.HigherTangle.DisjointUnion

/-!
# Finite unions of framed tangles

The lemmas on framed tangles form the union of finitely many families of framed tangles with the
same intervals and pairwise disjoint manifolds. It is the only family with these intervals that is
officially the disjoint union of the given ones. The intervals have to be named because there may be
no given family at all.

## Main results

* `Published2.Links.TangleGeneral.eq_finUnion_iff`: the unions agree.
-/

open HigherBord HigherTangle Set TangleGeneral

namespace Published2.Links.TangleGeneral

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ} {ι : Type*} {I : ∀ i, IntSimplex (k i) l}
  {s : Finset ι} {f : ι → TangSimplex r e n k l}

/-- **The unions agree**: a family of framed tangles is the union of finitely many given families
with the intervals `I` and pairwise disjoint manifolds exactly when it has the intervals `I` and is
officially their disjoint union. -/
theorem eq_finUnion_iff (hI : ∀ i ∈ s, (f i).I = I)
    (hd : (s : Set ι).PairwiseDisjoint fun i => (f i).M) (ρ : TangSimplex r e n k l) :
    ρ = finUnion hI hd ↔
      ρ.I = I ∧ Published2.HigherTangle.IsDisjointUnion (fun i : s => f i) ρ := by
  have e : (⋃ i ∈ s, (f i).M) = ⋃ i : s, (f i).M :=
    (iUnion_subtype (· ∈ s) fun i => (f i).M).symm
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := isTangUnion_finUnion hI hd
    exact ⟨h1, fun i => (hI i i.2).trans h1.symm, fun i j hij =>
      hd i.2 j.2 fun h => hij (Subtype.ext h), h2.trans e,
      fun i => h3 i i.2⟩
  · rintro ⟨h, -, -, h2, h3⟩
    exact IsTangUnion.eq ⟨h, h2.trans e.symm, fun i hi => h3 ⟨i, hi⟩⟩
      (isTangUnion_finUnion hI hd)

end Published2.Links.TangleGeneral

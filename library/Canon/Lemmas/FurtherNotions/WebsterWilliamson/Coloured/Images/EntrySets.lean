import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs

/-!
# Unions of sets of entries

A set of entries of the matrices of a web has an open part of the quotient stack, where the entries
have no common zero. We describe this open part for a union of two sets, and its inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.isUnion_nonzeroPart`: it is the union of two open parts.
* `FurtherNotions.WebsterWilliamson.mem_nonzeroPart_iff`: inverse images for maps of webs.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} {V : Web N} {k : Type} [Field k] {E E' E'' : V.Vertex → Set (Fin N × Fin N)}

/-- The open part where the entries in a union have no common zero. -/
theorem isUnion_nonzeroPart (hE : V.IsBlockUnion E) (hE' : V.IsBlockUnion E')
    (hE'' : V.IsBlockUnion E'') (h : ∀ a, E' a ∪ E'' a = E a) :
    IsUnion (nonzeroPart hE k) (nonzeroPart hE' k) (nonzeroPart hE'' k) := by
  have key (R : Type) [CommRing R] [Algebra k R] (x : (V.stack k).Points R) :
      entryIdeal E x = entryIdeal E' x ⊔ entryIdeal E'' x := by
    rw [entryIdeal, entryIdeal, entryIdeal, ← Ideal.span_union]
    congr 1
    ext c
    simp only [← h, Set.mem_union, or_and_right, exists_or, Set.mem_ofPred_eq]
  refine ⟨fun R _ _ x hx ↦ (key R x).trans (top_le_iff.1 (hx.ge.trans le_sup_left)),
    fun R _ _ x hx ↦ (key R x).trans (top_le_iff.1 (hx.ge.trans le_sup_right)),
    fun L _ _ x hx ↦ ?_⟩
  obtain h' | h' := Ideal.eq_bot_or_top (entryIdeal E' x)
  · exact .inr ((bot_sup_eq _).symm.trans ((congrArg (· ⊔ _) h'.symm).trans
      ((key L x).symm.trans hx)))
  · exact .inl h'

/-- The inverse image of the open part where some entries have no common zero. -/
theorem mem_nonzeroPart_iff {U : Web N} (f : U.Hom V) (hE : V.IsBlockUnion E)
    {E₀ : U.Vertex → Set (Fin N × Fin N)} (hE₀ : U.IsBlockUnion E₀)
    (h : ∀ b p, p ∈ E₀ b ↔ ∃ a, f.vertex a = b ∧ p ∈ E a) (R : Type) [CommRing R] [Algebra k R]
    (x : (U.stack k).Points R) :
    x ∈ (nonzeroPart hE₀ k).1 R ↔ (f.map k).onPoints x ∈ (nonzeroPart hE k).1 R := by
  have key : entryIdeal E₀ x = entryIdeal E ((f.map k).onPoints x) := by
    refine congrArg Ideal.span (Set.ext fun c ↦ ⟨?_, ?_⟩)
    · rintro ⟨b, p, hp, rfl⟩
      obtain ⟨a, rfl, ha⟩ := (h b p).1 hp
      exact ⟨a, p, ha, rfl⟩
    · rintro ⟨a, p, hp, rfl⟩
      exact ⟨_, p, (h _ p).2 ⟨a, rfl, hp⟩, rfl⟩
  exact .of_eq (congrArg (· = ⊤) key)

end FurtherNotions.WebsterWilliamson

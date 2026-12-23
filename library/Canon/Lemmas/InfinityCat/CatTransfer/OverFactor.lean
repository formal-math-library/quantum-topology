import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Factoring maps through an equivalence over a base

Let `e` be an equivalence over a base between coCartesian fibrations.  A map over the base into its
target factors through it up to natural equivalence over the base, by a map that preserves
coCartesian edges if the given one does, and only one factor exists up to such equivalence.  So
maps defined through zigzags of equivalences are natural as soon as the zigzags are.

## Main results

* `InfinityCat.CatTransfer.exists_factor`: the factor.
* `InfinityCat.CatTransfer.areNaturallyEquivalentOver_of_comp`: its uniqueness.
* `InfinityCat.CatTransfer.areNaturallyEquivalentOver_factor_square`: its naturality.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.CatTransfer

variable {X Y S C : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {e : X ⟶ Y}

/-- A map over the base factors through an equivalence over it, preserving coCartesian edges if it
does. -/
theorem exists_factor (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (he : IsEquivalenceOver p q e) {r : C ⟶ S} (A : C ⟶ Y) (hA : A ≫ q = r)
    (hAc : ∀ a, IsCoCartesianEdge r a → IsCoCartesianEdge q (A.app _ a)) :
    ∃ G : C ⟶ X, G ≫ p = r ∧ (∀ a, IsCoCartesianEdge r a → IsCoCartesianEdge p (G.app _ a)) ∧
      AreNaturallyEquivalentOver q (G ≫ e) A := by
  obtain ⟨-, -, g, hg, hgc, -, hY⟩ := exists_inverse_preserving hp hq he
  refine ⟨A ≫ g, by rw [Category.assoc, hg, hA], fun a ha => hgc _ (hAc a ha), ?_⟩
  have h := areNaturallyEquivalentOver_comp_left A hY
  rwa [Category.comp_id, ← Category.assoc] at h

/-- Maps over the base with naturally equivalent composites with an equivalence over it are
naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_comp (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) (he : IsEquivalenceOver p q e) {F G : C ⟶ X}
    (h : AreNaturallyEquivalentOver q (F ≫ e) (G ≫ e)) : AreNaturallyEquivalentOver p F G := by
  obtain ⟨-, -, g, hg, -, hX, -⟩ := exists_inverse_preserving hp hq he
  have := hp.1
  have hF := areNaturallyEquivalentOver_comp_left F hX
  have hG := areNaturallyEquivalentOver_comp_left G hX
  have hg' := areNaturallyEquivalentOver_comp_right g hg h
  simp only [Category.comp_id, Category.assoc] at hF hG hg'
  exact areNaturallyEquivalentOver_trans hp hF (areNaturallyEquivalentOver_trans hp hg'
    (areNaturallyEquivalentOver_symm hp hG))

/-- **Factors are natural.**  For a strictly commutative square from `e'` to `e` and maps
`A'`, `A` commuting with it up to natural equivalence over the base, the factors of `A'` through
`e'` and of `A` through `e` commute with it up to such equivalence. -/
theorem areNaturallyEquivalentOver_factor_square {X' Y' C' : SSet.{u}}
    {q' : Y' ⟶ S} {e' : X' ⟶ Y'} (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (he : IsEquivalenceOver p q e) {ρ : C' ⟶ C} {α : X' ⟶ X} {β : Y' ⟶ Y} (hβ : β ≫ q = q')
    (hw : e' ≫ β = α ≫ e) {A' : C' ⟶ Y'} {A : C ⟶ Y}
    (hA : AreNaturallyEquivalentOver q (ρ ≫ A) (A' ≫ β)) {G' : C' ⟶ X'} {G : C ⟶ X}
    (hG' : AreNaturallyEquivalentOver q' (G' ≫ e') A')
    (hG : AreNaturallyEquivalentOver q (G ≫ e) A) :
    AreNaturallyEquivalentOver p (ρ ≫ G) (G' ≫ α) := by
  have := hq.1
  refine areNaturallyEquivalentOver_of_comp hp hq he ?_
  have h₁ := areNaturallyEquivalentOver_comp_left ρ hG
  have h₂ := areNaturallyEquivalentOver_symm hq (areNaturallyEquivalentOver_comp_right β hβ hG')
  rw [Category.assoc G' e' β, hw] at h₂
  rw [Category.assoc, Category.assoc]
  exact areNaturallyEquivalentOver_trans hq h₁ (areNaturallyEquivalentOver_trans hq hA h₂)

end InfinityCat.CatTransfer

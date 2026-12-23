import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.Diagram
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelHomology
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Diagram
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationComplex

/-!
# The sheaf of a coloured diagram as a complex with given pieces

On the quotient stack of the web of a closed braid, let complexes for all levels of the letters be
given that satisfy the conditions on the strata. Then they are the graded pieces of the extension of
the constant sheaf from the open cells of the letters.

## Main results

* `FurtherNotions.WebsterWilliamson.wellFounded_openPart_web`: the ascending chain condition.
* `FurtherNotions.WebsterWilliamson.exists_isGradedComplex_webCell`: the filtration.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The open substacks of the stack of a web satisfy the ascending chain condition. -/
theorem wellFounded_openPart_web {N : ℕ} (W : Web N) [Finite W.Vertex] (k : Type) [Field k] :
    WellFounded fun U V : OpenPart (W.stack k) ↦ V.1 < U.1 :=
  have := Fintype.ofFinite W.Vertex
  have := Algebra.FiniteType.isNoetherianRing k (blockSubgroup.CoordinateRing W.vertex k)
  wellFounded_openPart fun _ _ _ y ↦ (W.existsUnique_mapPoint y).exists

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {X : Levels (levelLabels i 0) w →
    Plus (Charts.WeilSheaf ((colouredWeb (levelLabels i 0) w).stack k) F (IntegerRing E))}
  {L : Levels (levelLabels i 0) w → (Adic.constructibleComplex
    ((colouredWeb (levelLabels i 0) w).stack k) F E).FullSubcategory}
  (e : ∀ I, (toSystem _ F _).mapDerivedPlus.obj (X I) ≅ (adicι _ F E).mapDerivedPlus.obj (L I).obj)
  {f : Fin w.length → ∀ I J, X I ⟶ X J}

/-- **The sheaf of a coloured diagram as a complex with given pieces** for all levels of its
letters. -/
theorem exists_isGradedComplex_webCell
    (hf : IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ)) f)
    (hs : IsExactOnStrata (fun t ↦ _root_.WebsterWilliamson.letterCell (levelLabels i 0) w t k)
      (fun t ↦ (w.get t).2) f)
    (hX : ∀ I ≠ 0, ∀ n, IsZero ((Charts.restriction F _ (webCell i k .univ)).obj
      ((Plus.homologyFunctor _ n).obj (X I))))
    (hL : Nonempty ((L 0).obj ≅ (Plus.singleFunctor _ 0).obj (Adic.constantSheaf _ F E))) :
    ∃ (h : Adic.constructibleComplex _ F E (Adic.openExtension F E
        (webCell i k {c | (w.get c).2}) (webCell i k {c | ¬ (w.get c).2})))
      (g : Fin w.length → ∀ I J, L I ⟶ L J)
      (hg : IsLetterFamily (letterSign w) (fun I t ↦ ((I t : ℕ) : ℤ)) g),
      (∀ t I J, (adicι _ F E).mapDerivedPlus.map (g t I J).hom =
        (e I).inv ≫ (toSystem _ F _).mapDerivedPlus.map (f t I J) ≫ (e J).hom) ∧
      IsGradedComplex (C := (Adic.constructibleComplex _ F E).FullSubcategory) ⟨_, h⟩
        (totalComplex hg.letterSum_eq_zero hg.sum_letterSum_comp) := by
  obtain ⟨g, hg, A, hg', hA, ⟨i'⟩⟩ := exists_isGradedComplex_openExtension e
    (wellFounded_openPart_web _ k) (fun I J h ↦ funext fun t ↦ Fin.ext (by
      simpa using congrFun h t)) hf hs (U := webCell i k {c | (w.get c).2})
    (V := webCell i k {c | ¬ (w.get c).2}) (W := webCell i k .univ)
    (fun A _ _ x ↦ by simp [mem_webCell]) (fun A _ _ x ↦ by simp [mem_webCell])
    (fun A _ _ x ↦ by simp [mem_webCell]) (I := 0) (by ext; simp) hX hL
  have h := (Adic.constructibleComplex _ F E).prop_of_iso i' A.property
  exact ⟨h, g, hg, hg', hA.of_iso ((Adic.constructibleComplex _ F E).isoMk i')⟩

end FurtherNotions.WebsterWilliamson
